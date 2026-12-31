#!/usr/bin/env python3
"""Standard-library integration tests. Run with --binary pointing at the compiled blackboard_sat binary."""
import argparse
import itertools
import json
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

import eval_collection as runner

BINARY = runner.DEFAULT_BINARY


class CollectionTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.small = self.root / "small.cnf"
        self.small.write_text("p cnf 3 1\n1 2 3 0\n")

    def batch(self, *args, code=0):
        proc = subprocess.run([sys.executable, "-B", runner.__file__, "--binary", BINARY, *args],
                              text=True, capture_output=True, timeout=60)
        self.assertEqual(proc.returncode, code, proc.stderr or proc.stdout)
        return json.loads(proc.stdout)

    def trace(self):
        path = self.root / "tree.cnf"
        trace = self.root / "tree.jsonl"
        body = "".join(" ".join(str(i * s) for i, s in enumerate(signs, 1)) + " 0\n"
                       for signs in itertools.product([-1, 1], repeat=5))
        path.write_text("p cnf 5 32\n" + body)
        proc = subprocess.run([BINARY, path, "--ladder", "none", "--leaf-limit", "0",
                               "--split", "vanilla-ms", "--observe", trace],
                              text=True, capture_output=True, timeout=30)
        self.assertIn(proc.returncode, (0, 20), proc.stderr)
        return path, trace

    def test_leaf_accounting_and_native_root_switch(self):
        from bench_leaf import bench
        report = bench(BINARY.resolve(), self.small, 1)
        root = report["modes"]["root"]
        self.assertEqual(root["leaf"]["calls"], 1)
        self.assertEqual(root["leaf"]["tiers"], [1, 0, 0])
        self.assertEqual(root["leaf"]["solver_cost"], root["leaf"]["work"]["ticks"])
        self.assertGreater(root["cost"], root["leaf"]["solver_cost"])
        self.assertEqual(report["modes"]["native"]["leaf"]["calls"], 0)

    def test_adaptive_thresholds_and_shared_leaf_work(self):
        from bench_leaf import bench
        for copies in (1, 4):
            path = self.root / f"density{copies}.cnf"
            clauses = [f"{i} {i % 16 + 1} {(i+1) % 16 + 1} 0" for i in range(1,17)] * copies
            path.write_text(f"p cnf 16 {len(clauses)}\n" + "\n".join(clauses) + "\n")
            modes = bench(BINARY.resolve(), path, 1)["modes"]
            expected = "fixed14" if copies == 1 else "fixed22"
            self.assertEqual(modes["adaptive"]["cost"], modes[expected]["cost"])
            self.assertEqual(modes["adaptive"]["leaf"], modes[expected]["leaf"])
            self.assertNotEqual(modes["fixed14"]["cost"], modes["fixed22"]["cost"])

    def test_fuel_v2_journal_validation(self):
        import analyze_observatory as obs
        path = self.root / "versioned.jsonl"
        w = {"ticks": 24}
        events = [dict(type="run_header", step=0, accounting_version="fuel-v2"),
                  dict(type="run_footer", step=1, work_delta=w, total_work=dict(w))]
        path.write_text("\n".join(map(json.dumps, events)))
        self.assertEqual(obs.load_trace(path)["footer"]["total_work"]["ticks"], 24)
        bad_events = [dict(type="run_header", step=0, accounting_version="fuel-v2"),
                      dict(type="run_footer", step=1, work_delta={"ticks": 24, "cl_v": 1}, total_work=dict(w))]
        path.write_text("\n".join(map(json.dumps, bad_events)))
        with self.assertRaises(SystemExit):
            obs.load_trace(path)

    def test_native_root_trace_uses_new_work_once(self):
        import analyze_observatory
        path = self.root / "leaf.jsonl"
        proc = subprocess.run([BINARY, self.small, "--root-leaf", "--verify",
                               "--observe", path], capture_output=True, text=True)
        self.assertIn(proc.returncode, (0, 10), proc.stderr)
        trace = analyze_observatory.load_trace(path)
        self.assertEqual(trace["header"]["accounting_version"], "fuel-v2")
        self.assertEqual(trace["header"]["solver_version"], "v48")
        self.assertTrue(trace["header"]["config"]["root_leaf"])
        leaves = [e for e in trace["events"] if e["type"] == "leaf_solve"]
        gate_work = [e for e in trace["events"] if e["type"] == "work" and e["op"] == "active_vars"]
        self.assertEqual(len(leaves), 1)
        self.assertEqual(len(gate_work), 1)
        combined = {
            "ticks": gate_work[0]["work_delta"]["ticks"] + leaves[0]["work_delta"]["ticks"]
        }
        self.assertEqual(combined, trace["footer"]["total_work"])

    def test_work_v5_journal_rejects_bad_totals_and_steps(self):
        import analyze_observatory as analyzer
        _, path = self.trace()
        trace = analyzer.load_trace(path)
        self.assertEqual(trace["header"]["accounting_version"], "fuel-v2")
        self.assertEqual(analyzer.extract_clock_series(trace)[-1][0],
                         trace["footer"]["total_work"]["ticks"])
        records = [json.loads(line) for line in path.read_text().splitlines()]
        for key, message in (("ticks", "Work mismatch"), ("step", "Nonconsecutive")):
            with self.subTest(key=key):
                footer = records[-1]
                self.assertEqual(footer["type"], "run_footer")
                field = footer if key == "step" else footer["total_work"]
                field[key] += 1
                path.write_text("".join(json.dumps(r) + "\n" for r in records))
                with self.assertRaisesRegex(SystemExit, message):
                    analyzer.load_trace(path)
                field[key] -= 1

    def test_named_conditional_cannot_hide_a_restriction(self):
        report = self.batch("--macro", "pick = if n > 2 then assume @top-var",
                            "--policy", "repeat 2 do pick", self.small)
        row = report["rows"][0]
        self.assertEqual(row["status"], "exploratory")
        self.assertIsNone(row["ratio"])
        self.assertEqual(row["policy"]["expanded"], ["assume 1"])

    def test_named_branch_counts_as_an_exact_partition(self):
        report = self.batch("--macro", "choose = eval-var @top-var",
                            "--policy", "choose", self.small)
        self.assertEqual(report["summary"]["compared"], 1)
        move = report["rows"][0]["policy"]
        self.assertEqual(move["branches"][0]["label"], "[+1]")
        self.assertEqual(move["expanded"], ["eval-var 1"])

    def test_macro_definition_cannot_inject_a_command(self):
        proc = subprocess.run([sys.executable, "-B", runner.__file__, "--binary", BINARY,
                               "--macro", "foo = pass t0\nquit", "--policy", "foo", self.small],
                              text=True, capture_output=True, timeout=60)
        self.assertEqual(proc.returncode, 2)
        self.assertIn("single nonempty line", proc.stderr)

    def test_recursive_strategy_uses_no_native_handoff(self):
        path, _ = self.trace()
        policy = "walk = if n <= 2 then solve-leaf else split @top-var recurse walk"
        report = self.batch("--macro", policy, "--policy", "walk", path, self.small)
        self.assertEqual(report["summary"]["compared"], 2)
        unsat, sat = [r["policy"] for r in report["rows"]]
        self.assertEqual(unsat["verdict"], "UNSAT")
        self.assertEqual(unsat["policy_splits"], 7)
        self.assertEqual(unsat["leaf_calls"], 8)
        self.assertEqual(sat["verdict"], "SAT")
        for result in (sat, unsat):
            self.assertEqual(result["native_calls"], 0)
            self.assertEqual(result["move_cost"] + result["downstream_cost"],
                             result["solver_cost"])

    def test_recursive_collection_and_symbolic_policy(self):
        sub = self.root / "inner dir"
        sub.mkdir()
        (sub / "second.cnf").write_text("p cnf 4 2\n1 2 3 0\n1 2 4 0\n")
        report = self.batch("--policy", "def-or1 @top-er ; pass t0", self.root)
        self.assertEqual(report["summary"]["compared"], 2)
        for row in report["rows"]:
            self.assertTrue(row["policy"]["steps"][0].startswith("def-or1:"))
            self.assertIn("selector_ns", row["policy"])
            self.assertEqual(row["policy"]["solver_cost"],
                             row["policy"]["move_cost"] + row["policy"]["downstream_cost"])
            self.assertEqual(row["ratio"], row["policy"]["total_cost"] / row["baseline"]["solver_cost"])

    def test_cutoff_leaves_reference_complete_and_excludes_ratios(self):
        report = self.batch("--policy", "pass t0", "--cutoff", "0", self.small)
        row = report["rows"][0]
        self.assertEqual(row["baseline"]["verdict"], "SAT")
        self.assertEqual(row["policy"]["solver_cost"], 0)
        self.assertEqual(row["status"], "cutoff")
        self.assertIsNone(row["ratio"])
        self.assertIsNone(report["summary"]["geomean_ratio"])
        self.assertIsNone(report["summary"]["win_rate"])

    def test_missing_candidate_does_not_drop_later_cases(self):
        no_pair = self.root / "unit.cnf"
        no_pair.write_text("p cnf 1 1\n1 0\n")
        result = self.batch("--policy", "def-or1 @top-er", no_pair, self.small, code=1)
        self.assertEqual(result["summary"]["counts"], {"error": 1, "compared": 1})
        self.assertIn("no candidate", result["rows"][0]["error"])

    def test_exploratory_moves_are_not_solver_wins(self):
        for policy in ("assume 1", "subst 1 2", "add-clause 1", "del-clause 0"):
            row = self.batch("--policy", policy, self.small)["rows"][0]
            self.assertEqual(row["status"], "exploratory")
            self.assertIsNone(row["ratio"])

    def test_replay_depth_and_evidence(self):
        cnf, trace = self.trace()
        expected = [r["node_path"] for r in map(json.loads, trace.read_text().splitlines())
                    if r["type"] == "node_enter" and r["depth"] == 1]
        self.assertGreater(len(expected), 1)
        result = self.batch("--policy", "pass t0", "--depth", "1", "--replay", cnf, trace)
        self.assertEqual([r["node"] for r in result["rows"]], expected)
        # The last MS child has opposite units. v6 charges each inspected
        # input unit and publication, including the one that conflicts.
        self.assertEqual(result["summary"]["counts"], {"compared": len(expected)})
        self.assertGreater(result["rows"][-1]["policy"]["solver_cost"], 0)
        self.assertIsNotNone(result["rows"][-1]["ratio"])
        # A different source CNF must fail before a score can enter the statistics.
        bad = self.batch("--policy", "pass t0", "--replay", self.small, trace, code=1)
        self.assertEqual(bad["summary"]["counts"], {"error": len(expected)})
        self.assertIsNone(bad["summary"]["win_rate"])

    def test_accounting_versions_cannot_be_mixed(self):
        import compare_policies
        current = {"accounting_version": "fuel-v2"}
        for old in ({}, {"accounting_version": "fuel-v1"}):
            with self.assertRaisesRegex(ValueError, "accounting"):
                runner.summarize([dict(status="compared", baseline=old, policy=current)])
            with self.assertRaisesRegex(ValueError, "fuel-v2"):
                compare_policies.summarize([{"rows": [{"audit": current}, {"audit": old}]}],
                                           ["base", "other"], None)

    def test_summary_excludes_incomplete_and_orders_regressions(self):
        rows = [dict(cnf=str(i), ratio=r, status="compared",
                     baseline={"accounting_version": "fuel-v2"},
                     policy={"accounting_version": "fuel-v2", "selector_ns": 3, "selector_cost": 7})
                for i, r in enumerate((0.25, 1, 2, 4))]
        summary = runner.summarize(rows + [{"status": "cutoff", "ratio": None}])
        self.assertAlmostEqual(summary["geomean_ratio"], 2 ** 0.25)
        self.assertEqual(summary["win_rate"], 0.25)
        self.assertEqual(summary["ties"], 1)
        self.assertEqual(summary["compared_selector_ns"], 12)
        self.assertEqual(summary["compared_selector_cost"], 28)
        self.assertEqual([r["ratio"] for r in summary["worst_regressions"]], [4, 2])

    def test_policy_cannot_send_another_interactive_command(self):
        bad = subprocess.run([sys.executable, "-B", runner.__file__, "--binary", BINARY,
                              "--policy", "pass t0\nquit", self.small], capture_output=True)
        self.assertEqual(bad.returncode, 2)



class PilotDiagnosticsTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.cnf = Path(temp.name) / "input.cnf"
        self.cnf.write_text("p cnf 8 7\n" + "".join(f"{i} {i+1} 0\n" for i in range(1, 8)))

    def fly(self, commands):
        proc = subprocess.run([BINARY, "--pilot-solo", "--json", self.cnf],
                              text=True, input=commands + "\nquit\n", capture_output=True,
                              check=True, timeout=15)
        events = {}
        for line in proc.stdout.splitlines():
            row = json.loads(line)
            self.assertNotEqual(row["event"], "error", row)
            events.setdefault(row["event"], []).append(row)
        return events

    def pilot_errors(self, commands):
        output = subprocess.check_output([BINARY, "--pilot-solo", "--json", self.cnf],
                                         text=True, input=commands + "\nquit\n", timeout=15)
        return [row["message"] for row in map(json.loads, output.splitlines())
                if row["event"] == "error"]

    def test_restart_cannot_certify_a_restricted_root(self):
        self.cnf.write_text("p cnf 2 2\n1 2 0\n1 -2 0\n")
        self.assertEqual(self.fly("eval-seq solve-leaf")["eval_seq"][0]["verdict"], "SAT")
        for finish in ("solve-leaf", "solve-2sat", "pass t0"):
            errors = self.pilot_errors(
                "macro fly = if get(search.r) == 0 then { set search.r = 1 ; restart } "
                "else { assume -1 ; " + finish + " }\neval-seq fly")
            self.assertEqual(len(errors), 1)
            self.assertIn("problem-preserving", errors[0])

    def test_component_witness_does_not_satisfy_parent(self):
        # The second component refutes both root branches after a partial witness.
        self.cnf.write_text("p cnf 6 7\n1 2 0\n1 -2 0\n3 4 0\n-3 4 0\n"
                            "3 -4 0\n-3 -4 0\n5 6 0\n")
        policy = ("macro leaf = solve-leaf\nmacro fact = factor recurse leaf\n"
                  "macro note = set search.c = get(search.c) + last_child_conflict\n"
                  "eval-seq split 5 recurse fact after note\n")
        log = self.fly(policy + "registers\naudit-work")
        self.assertEqual(log["eval_seq"][0]["verdict"], "UNSAT")
        self.assertEqual(log["registers"][0]["registers"]["search"]["c"], 2)
        self.assertTrue(log["registers"][0]["last_child"]["conflict"])
        self.assertTrue(log["audit_work"][0]["consistent"])
        cp = self.cnf.with_suffix(".pilotcp")
        cut_limit = log["eval_seq"][0]["total_cost"] // 2
        self.fly(f"cutoff-cost {cut_limit}\n" + policy + f"checkpoint c\nsave-checkpoint c {cp}")
        resumed = self.fly(f"load-checkpoint c {cp}\nresume c 10000")["resume"][0]
        self.assertEqual(resumed["policy_profile"], log["eval_seq"][0]["policy_profile"])
        self.assertEqual(resumed["total_cost"], log["eval_seq"][0]["total_cost"])

    def test_portfolio_checkpoint_inherits_both_banks(self):
        self.cnf.write_text("p cnf 2 2\n1 2 0\n1 -2 0\n")
        policy = ("macro seed = set search.flag = 1 ; set table.warm[1] = 7 ; solve-leaf\n"
                  "macro leaf = solve-leaf\nmacro fly = if get(search.flag) == 1 and "
                  "table.warm[1] == 7 then split 1 recurse leaf else noop\n")
        full = self.fly(policy + "portfolio --keep-tables seed:20 fly:10000")
        attempt = full["portfolio"][0]["attempts"][1]
        cp = self.cnf.with_suffix(".pilotcp")
        for limit in (5, max(1, attempt["total_cost"] - 1)):
            ram = self.fly(policy + f"portfolio --keep-tables --keep=2:c seed:20 fly:{limit}\n"
                           f"save-checkpoint c {cp}\nresume c 10000\naudit-work")
            disk = self.fly(f"load-checkpoint c {cp}\nresume c 10000\naudit-work")
            for log in (ram, disk):
                row = log["resume"][0]
                self.assertEqual(row["verdict"], "SAT")
                self.assertEqual(row["total_cost"], attempt["total_cost"])
                self.assertEqual(row["policy_profile"]["registers"], attempt["profile"]["registers"])
                self.assertTrue(log["audit_work"][0]["consistent"])

    def test_probe_history_is_private_but_work_is_billed(self):
        self.hook_problem()
        log = self.fly("macro norm = fixpoint compact ; scc\n"
                       "eval-seq probe { normalize track fixpoint norm } ; "
                       "set search.calls = recent_scc_calls ; set search.p = probe_status ; "
                       "solve-leaf\nregisters\naudit-work")
        self.assertEqual(log["registers"][0]["registers"]["search"], {"calls": 0, "p": 0})
        costs = log["eval_seq"][0]["policy_profile"]["costs"]
        for op in ("scc", "scc-history", "probe", "probe:metrics"):
            self.assertGreater(costs[op]["cost"], 0)
        self.assertTrue(log["audit_work"][0]["consistent"])

    def test_factor_prices_one_decomposition_and_two_merges(self):
        self.cnf.write_text("p cnf 4 2\n-1 2 0\n-3 4 0\n")
        log = self.fly("macro leaf = solve-leaf\neval-seq factor recurse leaf\nverify-model\naudit-work")
        row = log["eval_seq"][0]
        work = row["policy_profile"]["policy_work"]
        self.assertGreater(work["ticks"], 0)
        self.assertEqual(row["policy_profile"]["costs"]["factor:merge"]["calls"], 2)
        self.assertGreater(row["move_cost"], 0)
        self.assertTrue(log["audit_work"][0]["consistent"])

    def test_model_span_rejects_overflow_without_panicking(self):
        for source in ("scratch", "table candidate"):
            errors = self.pilot_errors("eval-seq int x = -9223372036854775807 - 1 ; "
                                       f"try-model {source} x..9223372036854775807")
            self.assertEqual(len(errors), 1)
            self.assertIn("range exceeds", errors[0])

    def test_raw_metering(self):
        self.cnf.write_text("p cnf 4 2\n-1 2 0\n-3 4 0\n")
        ops = ["probe { noop }", "try-model scratch 0..3", "int y = hash(1)",
               "cubesplit 1 | -1 recurse leaf", "solve-2sat", "solve-horn"]
        log = self.fly("macro leaf = solve-leaf\n" +
                       "\n".join(f"eval-seq {op}\naudit-work" for op in ops))
        rows = log["eval_seq"]
        for r in rows[:4]:
            self.assertGreater(r["policy_profile"]["policy_work"]["ticks"], 0)
        for r in rows[4:]:
            self.assertGreater(r["solver_cost"], 0)
        self.assertTrue(all(a["consistent"] for a in log["audit_work"]))

    def test_native_cover_and_disk_resume(self):
        cp = self.cnf.with_suffix(".pilotcp")
        for n in (64, 65, 80):
            # Only the final literal can satisfy this wide clause.
            self.cnf.write_text(f"p cnf {n} {n}\n" + " ".join(map(str, range(1, n+1))) +
                                " 0\n" + "".join(f"-{i} 0\n" for i in range(1, n)))
            for rule in ("sp-cube4 sp-tau4 beam2-tau4 up-big big-ms polar-heavy "
                         "asymm-ms sym-ms vanilla-ms").split():
                with self.subTest(n=n, rule=rule):
                    policy = f"macro child = pass t0\neval-seq cubesplit @split:{rule} recurse child"
                    log = self.fly(policy + "\nverify-model\naudit-work")
                    self.assertEqual(log["eval_seq"][0]["verdict"], "SAT")
                    self.assertEqual(log["verify_model"][0]["message"], "verified")
                    self.assertTrue(log["audit_work"][0]["consistent"])
            self.fly(f"cutoff-cost 5000\n{policy}\ncheckpoint c\nsave-checkpoint c {cp}")
            resumed = self.fly(f"load-checkpoint c {cp}\nresume c 1000000\nverify-model\naudit-work")
            for key in ("verdict", "total_cost", "policy_profile"):
                self.assertEqual(resumed["resume"][0][key], log["eval_seq"][0][key])
            self.assertTrue(resumed["audit_work"][0]["consistent"])

    def test_full_decision_and_after(self):
        self.hook_problem()
        log = self.fly("macro kid = if path_cube_len(0) == 2 then { set search.p = path_cube_lit(0,1) ; "
                       "set search.kind = path_kind(0) } ; solve-leaf\n"
                       "macro h = if last_child_cube_len == 2 then { set search.l = last_child_cube_lit(1) ; "
                       "set search.k = last_child_kind }\n"
                       "eval-seq cubesplit 1 2 | 1 -2 | -1 recurse kid after h\nregisters\naudit-work")
        self.assertEqual(log["eval_seq"][0]["verdict"], "UNSAT")
        row = log["registers"][0]
        self.assertEqual(row["registers"]["search"], dict(p=-2, kind=2, l=-2, k=2))
        self.assertEqual(row["last_child"]["cube"], [-1])
        self.assertTrue(log["audit_work"][0]["consistent"])

    def test_compact_factor_lift(self):
        self.cnf.write_text("p cnf 10 4\n1 3 0\n-1 3 0\n5 -7 0\n7 10 0\n")
        policy = ("macro kid = set search.n = num_vars ; set search.orig = original_var(3) ; "
                  "set search.local = local_var(7) ; set search.absent = local_var(1) ; solve-leaf\n"
                  "eval-seq set search.k = component_count ; set search.max = largest_component_n ; "
                  "set search.lits = largest_component_lits ; factor compact recurse kid")
        log = self.fly(policy + "\nregisters\nverify-model\naudit-work")
        self.assertEqual(log["registers"][0]["registers"]["search"],
                         dict(n=3, orig=10, local=2, absent=0, k=2, max=3, lits=4))
        self.assertEqual(log["verify_model"][0]["message"], "verified")
        self.assertTrue(log["audit_work"][0]["consistent"])
        cp = self.cnf.with_suffix(".pilotcp")
        limit = log["eval_seq"][0]["total_cost"] * 2 // 3
        self.fly(f"cutoff-cost {limit}\n{policy}\ncheckpoint c\nsave-checkpoint c {cp}")
        restored = self.fly(f"load-checkpoint c {cp}\nresume c 100000\nverify-model")
        self.assertEqual(restored["resume"][0]["total_cost"], log["eval_seq"][0]["total_cost"])

    def test_fuel_limits(self):
        cp = self.cnf.with_suffix(".pilotcp")
        for limits, reason, code in [
                ("1 1000", "control_fuel", "if n > 0 then { if n > 1 then solve-leaf }"),
                ("5 3", "compute_fuel", "for i = 1..8 do set search.x = i ; solve-leaf")]:
            log = self.fly(f"set-fuel {limits}\neval-seq {code}\ncheckpoint c\nsave-checkpoint c {cp}")
            self.assertEqual(log["eval_seq"][0]["stop_reason"], reason)
            log = self.fly(f"load-checkpoint c {cp}\nset-fuel default\nresume c 100000\naudit-work")
            self.assertEqual(log["resume"][0]["verdict"], "SAT")
            self.assertTrue(log["audit_work"][0]["consistent"])
        self.assertTrue(self.pilot_errors("set-fuel 0 2"))
        row = self.fly("set-fuel 42 53\neval-seq set search.c = remaining_control_fuel ; "
                       "set search.f = remaining_compute_fuel ; solve-leaf\nregisters")
        values = row["registers"][0]["registers"]["search"]
        self.assertEqual(values["c"], 42)
        self.assertTrue(0 < values["f"] < 53)

    def test_active_aggregates(self):
        self.cnf.write_text("p cnf 10 2\n1 3 0\n10 0\n")
        log = self.fly("eval-seq for v = active do set table.a[v] = 0 - v ; decay table.a 1/2 ; "
                       "set search.h = argmax_active(a) ; set search.l = argmin_active(a) ; "
                       "set search.s = sum(a,1,10) ; solve-leaf\nregisters\naudit-work")
        self.assertEqual(log["registers"][0]["registers"]["search"], dict(h=1, l=10, s=-6))
        self.assertTrue(log["audit_work"][0]["consistent"])
        self.assertTrue(self.pilot_errors("eval-seq set table.a[1] = 1 ; decay table.a 1/0"))

    def test_candidate_against_full_scan(self):
        clauses = [[1], [-2, 3], [-1, 2], [1, 1, -3], [2, -2], [-1, 3]]
        self.cnf.write_text("p cnf 3 6\n" + "".join(" ".join(map(str, c)) + " 0\n" for c in clauses))
        def bad(model):
            return {i for i, c in enumerate(clauses)
                    if not any((abs(x) in model) == (x > 0) for x in c)}
        model = set()
        prefix = "candidate-init scratch 1..num_vars"
        for flip in (1, 2, 1, 3, 1, 2, 1, 3):
            before = bad(model)
            after = bad(model ^ {flip})
            log = self.fly(f"eval-seq {prefix} ; set search.u = candidate_unsat ; "
                           f"set search.m = candidate_make({flip}) ; set search.b = candidate_break({flip}) ; "
                           f"candidate-flip {flip} ; set search.v = candidate_value({flip}) ; "
                           "set search.a = candidate_unsat ; try candidate-verify else solve-leaf\n"
                           "registers\nverify-model\naudit-work")
            model ^= {flip}
            self.assertEqual(log["registers"][0]["registers"]["search"],
                             dict(u=len(before), m=len(before-after), b=len(after-before),
                                  v=int(flip in model), a=len(after)))
            self.assertTrue(log["audit_work"][0]["consistent"])
            prefix += f" ; candidate-flip {flip}"
        self.assertTrue(self.pilot_errors("eval-seq candidate-init scratch 1..num_vars ; "
                                          "assume 1 ; candidate-flip 2"))

    def test_manual_walk_and_units(self):
        self.cnf.write_text("p cnf 2 2\n1 0\n-2 0\n")
        log = self.fly("eval-seq set table.a[2] = 0 ; candidate-init table a 1..2 ; "
                       "set search.cid = candidate_unsat_clause(0) ; candidate-flip 1 ; "
                       "candidate-verify\nregisters\nverify-model")
        self.assertEqual(log["registers"][0]["registers"]["search"]["cid"], -1)
        manual = (Path(__file__).resolve().parents[1] / "PILOT_MANUAL.md").read_text()
        macro = next(line for line in manual.splitlines() if line.startswith("macro walksat ="))
        log = self.fly(macro + "\neval-seq walksat\nverify-model\naudit-work")
        self.assertEqual(log["verify_model"][0]["message"], "verified")
        self.assertTrue(log["audit_work"][0]["consistent"])

    def test_single_literal_hook_decay(self):
        self.hook_problem()
        log = self.fly("macro kid = set search.x = path_cube_lit(0,0) ; solve-leaf\n"
                       "macro h = decay table.a 1/2 ; set search.y = last_child_cube_lit(0) ; "
                       "set search.z = get(table.a,1)\n"
                       "eval-seq set table.a[1] = 16 ; split 1 recurse kid after h\nregisters\naudit-work")
        row = log["registers"][0]
        self.assertEqual(row["registers"]["search"], dict(x=-1, y=-1, z=4))
        self.assertEqual(row["last_child"]["cube"], [-1])
        self.assertTrue(log["audit_work"][0]["consistent"])

    def test_probe_has_private_candidate(self):
        log = self.fly("eval-seq candidate-init scratch 1..num_vars ; candidate-flip 1 ; "
                       "probe { candidate-init scratch 1..num_vars ; candidate-flip 3 } ; "
                       "set search.x = candidate_value(1) ; set search.y = candidate_value(3) ; "
                       "solve-leaf\nregisters\naudit-work")
        self.assertEqual(log["registers"][0]["registers"]["search"], dict(x=1, y=0))
        self.assertTrue(log["audit_work"][0]["consistent"])

    def test_interrupt_discovery(self):
        import random
        import work_guard
        rng = random.Random(41)
        er_clauses = sorted({tuple(sorted(rng.sample(range(1, 65), 3))) for _ in range(400)})
        for op, cs in [('er', er_clauses),
                       ('eq', [[1, i] for i in range(2, 62)])]:
            cmd = f'eval-seq if has @top-{op} then noop'
            full = work_guard.run(BINARY, cs, cmd)
            c = full['total_cost']
            for limit in (1, c//2, c-1, c):
                e = work_guard.run(BINARY, cs, f'cutoff-cost {limit}\n{cmd}')
                self.assertEqual(e['verdict'] == 'CUTOFF', limit < c)
                if limit < c:
                    self.assertEqual(e['verdict'], 'CUTOFF')

    def test_child_work(self):
        log = self.fly('macro child = solve-leaf\n'
                       'macro hook = set search.ticks = last_child_ticks ; set search.work = last_child_work\n'
                       'eval-seq split 1 recurse child after hook\nregisters\naudit-work')
        reg = log['registers'][0]
        raw = reg['last_child']['work']
        self.assertGreater(raw['ticks'], 0)
        self.assertEqual(reg['registers']['search'], dict(ticks=raw['ticks'], work=raw['ticks']))
        self.assertTrue(log['audit_work'][0]['consistent'])

    def test_rejects_prior_checkpoint(self):
        path = self.cnf.with_suffix(".checkpoint")
        self.fly(f"cutoff-cost 1\neval-seq solve-leaf\ncheckpoint c\nsave-checkpoint c {path}")
        data = path.read_bytes()
        self.assertTrue(data.startswith(b"Pilot-v48-fuel-v2\n"))
        import hashlib
        prior = b"Pilot-v42-work-v12-a\n"
        path.write_bytes(prior + hashlib.sha256(prior).digest())
        self.assertIn("Unsupported checkpoint version", " ".join(self.pilot_errors(f"load-checkpoint c {path}")))

    def test_replay(self):
        cmd = 'eval-seq int a = sum(t,0,1023) ; solve-leaf'
        log = self.fly(f'{cmd}\ncutoff-cost 50\n{cmd}\ncheckpoint c\nresume c 100000')
        full, cut = log['eval_seq']
        resumed = log['resume'][0]
        self.assertEqual(full['replay_cost'], 0)
        self.assertEqual(resumed['logical_cost'], full['total_cost'])
        self.assertEqual(resumed['replay_cost'], cut['total_cost'])
        self.assertEqual(resumed['physical_total_cost'], full['total_cost'] + cut['total_cost'])

    def test_replay_disk_lineage(self):
        path = self.cnf.with_suffix('.checkpoint')
        cmd = 'eval-seq int a = sum(t,0,1023) ; solve-leaf'
        log = self.fly(f'{cmd}\ncutoff-cost 50\n{cmd}\nresume-latest 100\n'
                       f'checkpoint x\nsave-checkpoint x {path}')
        full, first = log['eval_seq']
        second = log['resume'][0]
        final = self.fly(f'load-checkpoint y {path}\nresume y 100000')['resume'][0]
        self.assertEqual(final['total_work'], full['total_work'])
        self.assertEqual(final['replay_cost'], first['total_cost'] + second['total_cost'])
        self.assertEqual(final['physical_total_cost'], second['physical_total_cost'] + full['total_cost'])

    def test_cutoff_and_projection(self):
        import work_guard
        for name, clauses, cmd in work_guard.cases():
            with self.subTest(op=name):
                full = work_guard.run(BINARY, clauses, cmd)
                c = full["total_cost"]
                self.assertTrue(full["complete"])
                self.assertEqual(c, full["total_work"]["ticks"])
                self.assertEqual(full["accounting_version"], "fuel-v2")
                if name == "factor":
                    self.assertEqual([r["verdict"] for r in full["branches"]], ["SAT", "SAT"])
                for cap in (1, 5, 10, 50, c-1, c, c+1):
                    if cap < 0:
                        continue
                    row = work_guard.run(BINARY, clauses, f"cutoff-cost {cap}\n{cmd}")
                    self.assertEqual(row["complete"], cap >= c)
                    self.assertEqual(row["total_cost"], row["total_work"]["ticks"])
                    if cap < c:
                        self.assertEqual(row["verdict"], "CUTOFF")
                        self.assertFalse(row["model_available"])
                        self.assertEqual(row["cutoff_info"]["overshoot"], row["total_cost"]-cap)
                    else:
                        self.assertEqual(row["verdict"], full["verdict"])

    def test_array_fuel_interrupts_and_replays(self):
        for op in ("int x = sum(a,0,9999)", "set table.a[9999] = 4 ; decay table.a 1/2"):
            cmd = f"eval-seq {op} ; solve-leaf"
            log = self.fly(f"{cmd}\nset-fuel 100 5\n{cmd}\ncheckpoint c\n"
                           "set-fuel default\nresume c 1000000\naudit-work")
            full, cut = log["eval_seq"]
            self.assertEqual(cut["stop_reason"], "compute_fuel")
            self.assertLess(cut["total_cost"], full["total_cost"])
            resumed = log["resume"][0]
            self.assertEqual(resumed["total_work"], full["total_work"])
            self.assertTrue(log["audit_work"][0]["consistent"])

    def test_validation_cache_and_failed_rewrites(self):
        self.cnf.write_text("p cnf 9 3\n1 2 0\n2 3 0\n3 4 0\n")
        rows = self.fly("macro child = solve-leaf\n"
                        "eval-seq if n > 0 then noop\n"
                        "eval-seq if n > 0 and n > 1 then noop\n"
                        "eval-seq try split 9 recurse child else noop\n"
                        "eval-seq try bva 1 2 else solve-leaf\n"
                        "eval-seq measure-cut 2\n"
                        "eval-seq repeat 20 do noop\n"
                        "eval-seq noop")["eval_seq"]
        for row in rows[:3]:
            self.assertGreater(row["total_work"]["ticks"], 0)
        self.assertGreater(rows[3]["policy_profile"]["costs"]["bva"]["cost"], 0)
        self.assertGreater(rows[4]["total_work"]["ticks"], 0)
        self.assertEqual(rows[5]["total_work"], rows[6]["total_work"])

    def test_candidate_verification_and_model_bounds(self):
        self.cnf.write_text("p cnf 3 500\n" + "1 2 3 0\n"*500)
        rows = self.fly("eval-seq candidate-init scratch 1..3 ; try candidate-verify else noop\n"
                        "eval-seq set scratch[1] = 1 ; candidate-init scratch 1..3 ; candidate-verify\n"
                        "verify-model")["eval_seq"]
        early, full = (r["policy_profile"]["costs"]["candidate-verify"]["cost"] for r in rows)
        self.assertLess(early*100, full)
        for end in (2, 4):
            self.assertTrue(self.pilot_errors(f"eval-seq try-model scratch 1..{end}"))

    def test_unified_cutoff_aliases(self):
        cmd = "eval-seq set search.a = 2 ; solve-leaf"
        row = self.fly(cmd)["eval_seq"][0]
        cap = max(row["solver_cost"], row["selector_cost"])
        for key in ("cutoff", "cutoff-cost"):
            cut = self.fly(f"{key} {cap}\n{cmd}")["eval_seq"][0]
            self.assertEqual(cut["verdict"], "CUTOFF")
            self.assertEqual(cut["cutoff_info"]["kind"], "total")

    def hook_problem(self):
        # All eight signed triples force UNSAT without root unit propagation.
        self.cnf.write_text("p cnf 6 8\n" + "".join(
            f"{a} {2*b} {3*c} 0\n" for a, b, c in itertools.product((1, -1), repeat=3)))
        return ("macro record = set search.hits = get(search.hits) + 1 ; "
                "if last_child_conflict == 1 then set search.clashes = get(search.clashes) + 1 ; "
                "set search.cost = get(search.cost) + last_child_cost\n"
                "macro child = set path.x = get(path.x) + 1 ; "
                "set search.visits = get(search.visits) + 1 ; "
                "if get(path.x) == 2 then solve-leaf else split @top-var recurse child after record\n"
                "macro main = set path.x = 0 ; split 1 recurse child after record\n")

    def learning_problem(self):
        self.hook_problem()
        return ("macro learn = if last_child_conflict == 1 and last_child_cost > 0 then "
                "set search[get(path.arm)] = clamp(get(search,get(path.arm)) + last_child_cost,0,999999) "
                "else set search.bad = 1\n"
                "macro main = set path.arm = depth % 2 ; set search.size = n ; "
                "if depth >= 2 then solve-leaf else split @top-var recurse main after learn\n")

    def test_set_policy_metrics_and_scan_cost(self):
        self.hook_problem()
        log = self.fly("eval-seq set search.size = n ; set search.l = lits + m\n"
                       "registers\naudit-work\neval-seq set search.size = 3 ; set search.l = 32")
        self.assertEqual(log["registers"][0]["registers"]["search"], {"size": 3, "l": 32})
        measured, constant = [r["policy_profile"]["policy_work"] for r in log["eval_seq"]]
        self.assertGreater(measured["ticks"], constant["ticks"])
        self.assertTrue(log["audit_work"][0]["consistent"])

    def test_scc_child_and_history(self):
        self.cnf.write_text("p cnf 7 7\n1 4 5 0\n-1 -4 -5 0\n2 -7 0\n7 -3 0\n"
                            "-2 3 0\n2 4 6 0\n-3 -4 -6 0\n")
        log = self.fly("macro norm = fixpoint compact ; scc\n"
                       "macro child = normalize track fixpoint norm ; set search.yield = last_scc_equivs ; "
                       "set search.e = recent_scc_equivs(2) ; set search.cost = recent_scc_cost ; solve-leaf\n"
                       "macro note = set search.eq = last_child_equivs ; set search.cost2 = last_child_scc_cost\n"
                       "eval-seq split 1 recurse child after note\nregisters\naudit-work")
        bank = log["registers"][0]["registers"]["search"]
        self.assertEqual((bank["yield"], bank["e"], bank["eq"]), (0, 2, 2))
        self.assertEqual(bank["cost"], bank["cost2"])
        self.assertGreater(bank["cost2"], 0)
        self.assertTrue(log["audit_work"][0]["consistent"])

    def test_subtree_feedback_and_indexed_checkpoint(self):
        policy = self.learning_problem().replace("else set search.bad = 1",
            "else set search.bad = 1 ; set search.parts = last_child_solver_cost + last_child_selector_cost ; "
            "set search.s = last_child_splits ; set search.calls = last_child_leaf_calls ; "
            "set search.leaf = last_child_leaf_cost")
        full = self.fly(policy + "eval-seq main")["eval_seq"][0]
        profile = full["policy_profile"]
        bank = profile["registers"]["search"]
        child = profile["last_child"]
        self.assertEqual(bank["parts"], child["cost"])
        self.assertEqual((bank["s"], bank["calls"]), (1, 2))
        self.assertGreater(bank["leaf"], 0)
        self.assertLessEqual(bank["leaf"], child["solver_cost"])
        path = self.cnf.with_suffix(".pilotcp")
        self.fly(policy + f"cutoff-cost {full['total_cost']//2}\neval-seq main\n"
                 f"checkpoint c\nsave-checkpoint c {path}")
        resumed = self.fly(f"load-checkpoint c {path}\nresume c 100000")["resume"][0]
        self.assertEqual(resumed["policy_profile"], profile)
        self.assertEqual(resumed["total_cost"], full["total_cost"])

    def test_hook_short_circuit_else_bounds(self):
        self.hook_problem()
        log = self.fly("macro pick = if last_child_conflict == 0 and 1 / 0 > 0 then set search.x = 0 "
                       "else set search.x = clamp(max(10,min(-1,2)),0,8)\n"
                       "macro child = solve-leaf\neval-seq split 1 recurse child after pick\nregisters")
        self.assertEqual(log["registers"][0]["registers"]["search"], {"x": 8})

    def test_indexed_banks_guard_and_cost(self):
        log = self.fly("eval-seq set path[15] = 3 ; set search[get(path,15)] = 42 ; "
                       "if get(search,get(path,15)) == 42 then solve-leaf\nregisters\naudit-work\n"
                       "eval-seq set search[0] = 1\neval-seq set search._0 = 1")
        self.assertEqual(log["eval_seq"][0]["verdict"], "SAT")
        self.assertEqual(log["registers"][0]["registers"], {"path":{"_15":3}, "search":{"_3":42}})
        self.assertTrue(log["audit_work"][0]["consistent"])
        self.assertGreater(log["eval_seq"][1]["selector_cost"],log["eval_seq"][2]["selector_cost"])

    def test_learning_errors(self):
        self.cnf.write_text("p cnf 3 2\n1 2 0\n-1 2 3 0\n")
        for body, error in [
            ("set search.x = avg_len", "exact safe integer"),
            ("set search.x = residual_n", "unavailable"),
            ("set path[-1] = 0", "non-negative"),
            ("set search.x = get(path,-2)", "non-negative"),
            ("set search.x = clamp(5,9,1)", "bounds"),
            ("set search.x = max(0,9223372036854775807 + 1)", "overflow"),
        ]:
            out = subprocess.check_output([BINARY, "--pilot-solo", "--json", self.cnf],
                input="macro child = solve-leaf\nmacro bad = if 1 == 1 then set search.x = 0 "
                      "else set path[1] = 1\neval-seq " + body + "\n", text=True)
            errors = [e["message"] for e in map(json.loads,out.splitlines()) if e["event"] == "error"]
            self.assertEqual(len(errors),1,body)
            self.assertIn(error,errors[0])
        log = self.fly("macro child = solve-leaf\n"
                       "macro safe = if 1 == 1 then set search.x = 0 else set path[1] = 1\n"
                       "eval-seq split 1 recurse child after safe")
        self.assertTrue(log["eval_seq"][0]["complete"])
        out = subprocess.check_output([BINARY, "--pilot-solo", "--json", self.cnf],
            input="macro child = solve-leaf\nmacro bad = set path[1] = 1\n"
                  "eval-seq split 1 recurse child after bad\n", text=True)
        errors = [e["message"] for e in map(json.loads, out.splitlines()) if e["event"] == "error"]
        self.assertEqual(len(errors), 1)
        self.assertIn("only update search", errors[0])

    def test_inspect_learning_cost_neutral_and_filtered(self):
        log = self.fly(self.learning_problem() + "eval-seq main\n"
                       "inspect-learning main register=search._1 tail=2\n"
                       "trace-policy main only=register\nregisters")
        report = log["inspect_learning"][0]
        self.assertEqual(report["total_cost"], log["eval_seq"][0]["total_cost"])
        self.assertTrue(report["audit"]["consistent"])
        self.assertEqual(report["transitions"], 1)
        self.assertTrue(report["truncated"])
        self.assertEqual(len(report["trajectory"]), 2)
        self.assertTrue(all(e["hook"] and e["register"] == "search._1" for e in report["trajectory"]))
        self.assertEqual(report["registers"]["search._1"]["writes"], 4)
        self.assertEqual(report["hook_cost"], report["hook_overhead"] +
                         sum(r["hook_cost"] for r in report["registers"].values()))
        arms = report["strategies"]
        self.assertEqual((arms["0"]["decisions"], arms["1"]["children"]), (1,4))
        self.assertEqual(arms["0"]["mean_reward"],16)
        self.assertEqual(arms["0"]["total_cost"],sum(s["direct_cost"] for s in arms.values()))
        bank = log["registers"][0]["registers"]["search"]
        self.assertNotIn("bad",bank)
        for arm in ("0","1"):
            self.assertEqual(arms[arm]["total_cost"],bank["_"+arm])
        self.assertEqual(sum("after search." in e["detail"] for e in log["trace_policy"][0]["trace"]),6)

    def test_register_scopes_hooks_and_return_order(self):
        log = self.fly(self.hook_problem() + "eval-seq main\nregisters\naudit-work\n"
                       "trace-policy main only=after\ntrace-policy main only=register\n"
                       "compare-policy main main\nregisters\neval-seq noop\nregisters")
        row = log["eval_seq"][0]
        self.assertEqual((row["verdict"], row["policy_nodes"]), ("UNSAT", 7))
        first, again, clean = log["registers"]
        self.assertEqual(first, again)
        self.assertEqual(clean["registers"], {"path": {}, "search": {}})
        banks = first["registers"]
        self.assertEqual(banks["path"], {"x": 0})
        for name in ("visits", "hits", "clashes"):
            self.assertEqual(banks["search"][name], 6)
        self.assertGreater(banks["search"]["cost"], 0)
        self.assertEqual(first["last_child"]["nodes"], 3)
        self.assertEqual(first["last_child"]["removed"], 16)
        self.assertTrue(first["last_child"]["conflict"])
        self.assertTrue(log["audit_work"][0]["consistent"])
        after, writes = log["trace_policy"]
        self.assertEqual([e["depth"] for e in after["trace"]], [2, 2, 1, 2, 2, 1])
        self.assertEqual(sum("path.x 0 -> 1" in e["detail"] for e in writes["trace"]), 2)
        self.assertEqual(after["total_cost"], row["total_cost"])
        for policy in log["compare_policy"][0]["rows"]:
            self.assertEqual(policy["profile"]["registers"], banks)
            self.assertEqual(policy["total_cost"], row["total_cost"])
            self.assertEqual(policy["profile"]["costs"]["after"]["calls"], 6)
            self.assertTrue(policy["audit"]["consistent"])

    def test_hook_checkpoint_exact_once(self):
        policy = self.hook_problem()
        full = self.fly(policy + "eval-seq main")["eval_seq"][0]
        path = self.cnf.with_suffix(".pilotcp")
        for limit in (50, full["total_cost"] // 3, full["total_cost"] // 2):
            cut = self.fly(policy + f"cutoff-cost {limit}\neval-seq main\ncheckpoint c\n"
                           f"save-checkpoint c {path}")
            self.assertEqual(cut["eval_seq"][0]["verdict"], "CUTOFF")
            log = self.fly(f"load-checkpoint x {path}\nresume x 100000\naudit-work")
            for key in ("verdict", "total_cost", "policy_profile", "leaf_calls"):
                self.assertEqual(log["resume"][0][key], full[key])
            self.assertTrue(log["audit_work"][0]["consistent"])

    def test_feedback_can_control_the_next_sibling(self):
        self.hook_problem()
        log = self.fly("macro note = set search.done = get(search.done) + 1\n"
                       "macro child = if get(search.done) == 0 or ( last_child_nodes == 1 "
                       "and last_child_depth == 1 and last_child_conflict == 1 and "
                       "last_child_removed == 16 and last_split_imbalance == 0 and "
                       "last_child_cost > 0 ) then solve-leaf\n"
                       "eval-seq split 1 recurse child after note\nregisters\naudit-work")
        self.assertEqual(log["eval_seq"][0]["verdict"], "UNSAT")
        self.assertEqual(log["registers"][0]["registers"]["search"]["done"], 2)
        self.assertTrue(log["audit_work"][0]["consistent"])

    def test_register_checked_arithmetic_and_hook_restrictions(self):
        for body, message in [
            ("set search.n = 9223372036854775807 ; set search.n = get(search.n) + 1", "overflow"),
            ("set search.n = 4 / 0", "division by zero"),
            ("set search.x = 9007199254740993 ; if get(search.x) > 1 then noop", "exact guard"),
            ("split 1 recurse child after bad", "unavailable in Hook"),
            ("split 1 recurse child after leak", "only update search"),
        ]:
            out = subprocess.check_output([BINARY, "--pilot-solo", "--json", self.cnf],
                                          input="macro child = solve-leaf\nmacro bad = assume 1\n"
                                          "macro leak = set path.x = 1\neval-seq " + body + "\n",
                                          text=True)
            errors = [e["message"] for e in map(json.loads, out.splitlines()) if e["event"] == "error"]
            self.assertEqual(len(errors), 1, body)
            self.assertIn(message, errors[0])
        log = self.fly("macro g = fixpoint compact ; if get(path.limit) == 2 then scc solve\n"
                       "eval-seq int x = 4 ; set search.y = x - 2 ; set path.limit = get(search.y) ; "
                       "normalize fixpoint g\naudit-work")
        self.assertEqual(log["eval_seq"][0]["verdict"], "SAT")
        self.assertTrue(log["audit_work"][0]["consistent"])

    def test_work_v7_same_residual_same_scan(self):
        self.cnf.write_text("p cnf 100 4\n1 2 0\n1 3 0\n2 3 0\n1 4 0\n")
        log = self.fly("macro g = fixpoint compact ; if n > 16 then scc\n"
                       "eval-seq normalize fixpoint compact ; if n > 16 then noop\n"
                       "eval-seq normalize fixpoint g\n"
                       "eval-seq normalize fixpoint compact ; if active-at-most 16 then noop\n"
                       "eval-seq normalize fixpoint compact\n"
                       "eval-seq normalize cached=active fixpoint compact\naudit-work")
        outer, inner, bounded, plain, cached = log["eval_seq"]
        def raw(row):
            return row["policy_profile"]["policy_work"]
        self.assertEqual(raw(outer), raw(inner))
        self.assertGreater(raw(outer)["ticks"], 0)
        self.assertGreater(raw(bounded)["ticks"], 0)
        self.assertLess(raw(bounded)["ticks"], raw(outer)["ticks"])
        self.assertGreater(cached["solver_cost"], plain["solver_cost"])
        self.assertTrue(log["audit_work"][0]["consistent"])

    def test_diff_alignment_and_cost_attribution(self):
        log = self.fly(self.hook_problem() +
                       "macro a = set path.tag = 1 ; split 1 recurse leaf\n"
                       "macro b = set path.tag = 2 ; split -1 recurse leaf\n"
                       "macro leaf = solve-leaf\ndiff-policy a b align=path\n"
                       "diff-policy a b align=residual\ndiff-policy a b align=path count=2\n"
                       "diff-policy main main align=path")
        path, residual, short, identical = log["diff_policy"]
        self.assertEqual((path["paired_nodes"], path["common_nodes"]), (3, 2))
        self.assertEqual(residual["paired_nodes"], 3)
        self.assertEqual(path["first_state"]["left"]["registers"]["path"]["tag"], 1)
        self.assertEqual(path["first_state"]["right"]["registers"]["path"]["tag"], 2)
        self.assertEqual(short["paired_nodes"], 1)
        self.assertTrue(short["truncated"])
        self.assertEqual(identical["common_nodes"], 7)
        self.assertIsNone(identical["first_state"])
        self.assertEqual(identical["selector_delta"], 0)
        self.assertTrue(all(n == 0 for n in identical["operation_deltas"].values()))
        for case in (path, residual, short, identical):
            for side in ("left", "right"):
                r = case[side]
                self.assertEqual(r["total_cost"], r["common_node_cost"] +
                                 r["other_node_cost"] + r["outside_node_cost"])
                self.assertEqual(sum(r["leaf_sizes"].values()), r["leaf_calls"])
                self.assertTrue(r["audit"]["consistent"])
        self.assertEqual(identical["left"]["common_node_cost"], identical["left"]["total_cost"])

    def test_normalization_scope_metrics_reset(self):
        self.cnf.write_text("p cnf 6 5\n-1 2 0\n-2 3 0\n-3 1 0\n1 4 5 0\n-1 -4 6 0\n")
        log = self.fly("macro round = fixpoint compact ; scc\n"
                       "eval-seq normalize fixpoint round ; if scc_equivs == 2 and "
                       "scc_calls == 2 and compact_rounds == 2 and compact_removed == 6 "
                       "and scc_cost > 0 then solve-leaf\n"
                       "audit-work\neval-seq normalize fixpoint round ; normalize fixpoint compact ; "
                       "if scc_calls == 0 and compact_rounds == 1 then solve-leaf")
        self.assertEqual([e["leaf_calls"] for e in log["eval_seq"]], [1, 1])
        self.assertTrue(log["audit_work"][0]["consistent"])

    def test_post_compact_guard_and_cutoff(self):
        self.cnf.write_text("p cnf 4 3\n-1 0\n1 2 3 0\n1 3 4 0\n")
        policy = "macro g = fixpoint compact ; if m2 == m then scc else compact plain\n"
        log = self.fly(policy + "eval-seq normalize fixpoint g\naudit-work\n"
                       "cutoff-cost 1\neval-seq normalize fixpoint g\naudit-work")
        solved, cut = log["eval_seq"]
        self.assertEqual(solved["verdict"], "SAT")
        self.assertIn("scc", solved["policy_profile"]["costs"])
        self.assertNotIn("scc", cut["policy_profile"]["costs"])
        self.assertEqual(cut["verdict"], "CUTOFF")
        self.assertTrue(all(a["consistent"] for a in log["audit_work"]))

    def test_binary_viability_one_sided_certificate(self):
        policy = ("macro g = fixpoint compact ; if big_acyclic == 0 then scc\n"
                  "eval-seq normalize fixpoint g ; if big_dual == 0 then solve-leaf\naudit-work")
        log = self.fly(policy)
        self.assertNotIn("scc", log["eval_seq"][0]["policy_profile"]["costs"])
        self.assertGreater(log["eval_seq"][0]["selector_cost"], 0)
        self.cnf.write_text("p cnf 3 3\n-1 2 0\n-2 3 0\n-3 1 0\n")
        log = self.fly(policy)
        self.assertIn("scc", log["eval_seq"][0]["policy_profile"]["costs"])
        self.assertTrue(log["audit_work"][0]["consistent"])

    def test_rolling_scc_window_and_reset(self):
        self.cnf.write_text("p cnf 4 2\n1 2 0\n2 3 4 0\n")
        log = self.fly("macro g = fixpoint compact ; scc\n"
                       "eval-seq for i = 1..35 do normalize track g ; if recent_scc_calls == 32 "
                       "and recent_scc_equivs == 0 and recent_scc_cost > 0 then solve-leaf\n"
                       "audit-work\neval-seq if recent_scc_calls == 0 then solve-leaf")
        a, b = log["eval_seq"]
        self.assertEqual(a["policy_profile"]["costs"]["scc-history"]["calls"], 35)
        self.assertEqual((a["leaf_calls"], b["leaf_calls"]), (1, 1))
        self.assertTrue(log["audit_work"][0]["consistent"])

    def test_compare_normalize_preserves_score(self):
        log = self.fly("eval-seq noop\naudit-work\ncompare-normalize plain compact full\naudit-work")
        rows = log["compare_normalize"][0]["rows"]
        self.assertEqual([r["name"] for r in rows], ["plain", "compact", "full"])
        self.assertEqual(rows[0]["residual"], rows[1]["residual"])
        self.assertEqual(rows[2]["verdict"], "SAT")
        self.assertIsNone(rows[2]["residual"])
        self.assertEqual(rows[2]["metrics"]["scc_calls"], 1)
        self.assertEqual(log["audit_work"][0], log["audit_work"][1])

    def test_scc_history_controls_child_after_disk_resume(self):
        self.cnf.write_text("p cnf 6 5\n-1 2 0\n-2 3 0\n-3 1 0\n1 4 5 0\n-1 -4 6 0\n")
        path = self.cnf.with_suffix(".pilotcp")
        policy = ("macro round = fixpoint compact ; scc\n"
                  "macro child = if recent_scc_equivs == 2 and recent_scc_graphs == 1 and nodes_since_scc == 1 and cost_since_scc > 0 then solve-leaf else noop\n"
                  "macro rootstep = normalize track fixpoint round ; split 4 recurse child\n")
        full = self.fly(policy + "eval-seq rootstep")["eval_seq"][0]
        self.assertGreater(full["leaf_calls"], 0)
        limit = full["move_cost"] + full["selector_cost"] - 1
        cut = self.fly(policy + f"cutoff-cost {limit}\neval-seq rootstep\ncheckpoint c\nsave-checkpoint c {path}")
        self.assertEqual(cut["eval_seq"][0]["verdict"], "CUTOFF")
        restored = self.fly(f"load-checkpoint d {path}\nresume d 100000\naudit-work")
        for k in ("total_cost", "logical_verdict", "policy_profile", "leaf_calls"):
            self.assertEqual(full[k], restored["resume"][0][k])
        self.assertTrue(restored["audit_work"][0]["consistent"])

    def test_last_step_is_not_scope_total(self):
        self.cnf.write_text("p cnf 6 5\n-1 2 0\n-2 3 0\n-3 1 0\n1 4 5 0\n-1 -4 6 0\n")
        log = self.fly("macro once = fixpoint compact ; if scc_calls == 0 or "
                       "last_scc_equivs >= 8 then scc\n"
                       "macro allsteps = fixpoint compact ; scc\n"
                       "eval-seq normalize fixpoint once ; if last_scc_equivs == 2 and "
                       "last_scc_cost == scc_cost and last_scc_productive == 1 and last_scc_units == 0 "
                       "and last_compact_cost > 0 and last_compact_removed == 6 then solve-leaf\n"
                       "eval-seq normalize fixpoint allsteps ; if scc_equivs == 2 and "
                       "last_scc_equivs == 0 and last_scc_cost < scc_cost and "
                       "last_scc_productive == 0 then solve-leaf\n"
                       "eval-seq normalize fixpoint once ; normalize fixpoint compact ; "
                       "if last_scc_cost == 0 then solve-leaf\naudit-work")
        self.assertEqual([r["leaf_calls"] for r in log["eval_seq"]], [1, 1, 1])
        self.assertTrue(log["audit_work"][0]["consistent"])

    def test_active_at_most_charged_shortcut(self):
        log = self.fly("macro small = if active-at-most 2 then noop else solve-leaf\n"
                       "trace-policy 1 small\neval-seq small\naudit-work\n"
                       "macro g = fixpoint compact ; if active-at-most 8 then scc solve\n"
                       "eval-seq normalize fixpoint g\ncutoff-cost 1\neval-seq small")
        trace = log["trace_policy"][0]
        self.assertIn("ticks=", trace["trace"][0]["detail"])
        leaf, solved, cut = log["eval_seq"]
        self.assertEqual(leaf["leaf_calls"], 1)
        self.assertEqual(leaf["total_cost"], trace["total_cost"])
        self.assertGreater(leaf["policy_profile"]["costs"]["active-at-most"]["cost"], 0)
        self.assertTrue(log["audit_work"][0]["consistent"])
        self.assertEqual(solved["verdict"], "SAT")
        self.assertEqual((cut["verdict"], cut["leaf_calls"]), ("CUTOFF", 0))

    def test_scc_suffix_attempt_order_and_limits(self):
        self.cnf.write_text("p cnf 4 2\n1 2 0\n2 3 4 0\n")
        log = self.fly("macro g = fixpoint compact ; scc equiv\n"
                       "macro h = fixpoint compact ; if recent_scc_idle(1) == 1 then scc solve\n"
                       "eval-seq for i = 1..34 do normalize track g ; normalize track h ; "
                       "if recent_scc_attempts(1) == 1 and recent_scc_graphs(1) == 0 and "
                       "recent_scc_idle(4) == 3 and recent_scc_skipped(2) == 1 and "
                       "recent_scc_cost(32) == recent_scc_cost then solve-leaf\naudit-work")
        self.assertEqual(log["eval_seq"][0]["leaf_calls"], 1)
        self.assertTrue(log["audit_work"][0]["consistent"])
        for k in (0, 33, -1):
            error = subprocess.check_output([BINARY, "--pilot-solo", "--json", self.cnf],
                                            text=True, input=f"eval-seq if recent_scc_calls({k}) == 0 then noop\n")
            self.assertIn("1..32", error)

    def test_trace_ranges_filters_tail_and_native(self):
        self.cnf.write_text("p cnf 6 5\n-1 2 0\n-2 3 0\n-3 1 0\n1 4 5 0\n-1 -4 6 0\n")
        log = self.fly("macro a = pass t0 ; solve-leaf\neval-seq a\ntrace-policy 1 a\n"
                       "trace-policy a only=productive\ntrace-policy a tail=2\n"
                       "macro child = if active-at-most 6 then solve-leaf\n"
                       "macro rootstep = split 4 recurse child\n"
                       "trace-policy rootstep from=1 count=1 only=guard")
        all_rows, prod, tail, child = log["trace_policy"]
        self.assertEqual([e["detail"] for e in prod["trace"]], ["productive"])
        self.assertEqual(tail["trace"], all_rows["trace"][-2:])
        self.assertTrue(tail["truncated"])
        self.assertEqual({e["node"] for e in child["trace"]}, {1})
        for row in (all_rows, prod, tail):
            self.assertTrue(row["audit"]["consistent"])
            self.assertEqual(row["total_cost"], log["eval_seq"][0]["total_cost"])

    def test_diff_policy_separates_normalization_residual_and_branch(self):
        self.cnf.write_text("p cnf 6 5\n-1 2 0\n-2 3 0\n-3 1 0\n1 4 5 0\n-1 -4 6 0\n")
        log = self.fly("macro a = pass t0 ; solve-leaf\n"
                       "macro g = fixpoint compact ; if scc_calls == 0 then scc\n"
                       "macro b = normalize fixpoint g ; solve-leaf\n"
                       "macro c = normalize fixpoint compact ; solve-leaf\n"
                       "macro left = split 4 recurse a\nmacro right = split -4 recurse a\n"
                       "macro alt = split 4 recurse c\neval-seq a\naudit-work\n"
                       "diff-policy a a\ndiff-policy a b\ndiff-policy a c\n"
                       "diff-policy left right\ndiff-policy left alt count=1\n"
                       "diff-policy left alt\naudit-work\ncompare-policy a b")
        same, steps, residual, branch, short, deep = log["diff_policy"]
        self.assertEqual(*log["audit_work"])
        self.assertIsNone(same["first_normalization"])
        self.assertTrue(steps["same_decisions"])
        self.assertEqual(steps["first_normalization"]["node"], 0)
        self.assertIsNone(steps["first_residual"])
        self.assertEqual(residual["first_residual"]["node"], 0)
        self.assertEqual(branch["first_branch"]["node"], 0)
        self.assertFalse(branch["same_decisions"])
        self.assertTrue(short["truncated"])
        self.assertIsNone(short["same_decisions"])
        self.assertEqual(deep["first_normalization"]["node"], 1)
        for key, row in zip(("left", "right"), log["compare_policy"][0]["rows"]):
            self.assertTrue(steps[key]["audit"]["consistent"])
            self.assertEqual(steps[key]["total_cost"], row["total_cost"])
            self.assertGreater(deep[key]["before_cost"], 0)
            self.assertEqual(deep[key]["before_cost"] + deep[key]["from_divergence_cost"],
                             deep[key]["total_cost"])

    def test_missing_residual_is_not_zero(self):
        for cmd in ("normalize fixpoint compact ; if residual_n == 0 then solve-leaf",
                    "normalize cached=binary fixpoint compact ; if residual_m2 > 0 then noop",
                    "normalize cached fixpoint compact ; normalize fixpoint compact ; "
                    "if 0 == residual_n + 0 then noop",
                    "normalize cached=active fixpoint bad"):
            proc = subprocess.run([BINARY, "--pilot-solo", "--json", self.cnf],
                                  input="macro bad = fixpoint compact ; if residual_m3 == 0 then scc\n"
                                  "eval-seq " + cmd + "\nquit\n", capture_output=True, check=True,
                                  text=True, timeout=15)
            errors = [e["message"] for e in map(json.loads, proc.stdout.splitlines())
                      if e["event"] == "error"]
            self.assertEqual(len(errors), 1)
            self.assertIn("unavailable", errors[0])
        log = self.fly("eval-seq if n > 0 or residual_n == 0 then solve-leaf")
        self.assertEqual(log["eval_seq"][0]["verdict"], "SAT")

    def test_resample_after_idle_and_skip(self):
        log = self.fly("macro g = fixpoint compact ; scc equiv\n"
                       "macro h = fixpoint compact ; if nodes_since_scc >= 1 and "
                       "cost_since_scc > 0 then scc solve\n"
                       "macro child = normalize track fixpoint h\n"
                       "macro p = normalize track fixpoint g ; split 4 recurse child\n"
                       "trace-policy 1 p\neval-seq p\naudit-work")
        self.assertTrue(log["trace_policy"][0]["truncated"])
        self.assertEqual({e["node"] for e in log["trace_policy"][0]["trace"]}, {0})
        row = log["eval_seq"][0]
        self.assertEqual(row["policy_profile"]["probing"]["scc_models"], 1)
        self.assertEqual(row["total_cost"], log["trace_policy"][0]["total_cost"])
        self.assertTrue(log["audit_work"][0]["consistent"])
        self.cnf.write_text("p cnf 4 2\n1 2 0\n2 3 4 0\n")
        log = self.fly("macro skip = fixpoint compact ; scc solve\n"
                       "macro sample = fixpoint compact ; if recent_scc_graphs == 0 then scc equiv\n"
                       "eval-seq normalize track fixpoint skip ; normalize track fixpoint sample ; "
                       "if recent_scc_graphs == 1 and recent_scc_attempts == 2 and "
                       "recent_scc_graph_cost < recent_scc_cost and recent_scc_graph_cost > 0 "
                       "then solve-leaf")
        self.assertEqual(log["eval_seq"][0]["leaf_calls"], 1)

    def test_selective_cache_cost_and_fields(self):
        modes = ["", " cached=binary", " cached=lengths", " cached=active",
                 " cached=active,lengths", " cached"]
        log = self.fly("\n".join("eval-seq normalize" + mode + " fixpoint compact"
                                 for mode in modes))
        plain, binary, lengths, active, combined, full = [
            r["solver_cost"] for r in log["eval_seq"]]
        self.assertEqual(full, combined)
        for partial in (binary, lengths, active):
            self.assertGreater(partial, plain)
            self.assertLess(partial, full)
        self.cnf.write_text("p cnf 8 3\n1 2 0\n1 3 4 0\n1 2 3 5 0\n")
        for mode, guard in [("binary", "residual_all_binary == 0"),
                            ("active", "residual_n == 5"),
                            ("lengths", "residual_m2 == 1 and residual_m3 == 1 and "
                             "residual_long == 1 and residual_all_binary == 0")]:
            log = self.fly(f"eval-seq normalize cached={mode} fixpoint compact ; "
                           f"if {guard} then solve-leaf\naudit-work")
            self.assertEqual(log["eval_seq"][0]["leaf_calls"], 1)
            self.assertTrue(log["audit_work"][0]["consistent"])

    def test_trace_is_bounded_and_cost_neutral(self):
        log = self.fly("macro g = fixpoint compact ; if residual_all_binary == 1 or "
                       "1 / 0 > 0 then scc solve\nmacro fly = normalize track cached=binary fixpoint g\n"
                       "eval-seq fly\naudit-work\ntrace-policy 1 fly\naudit-work\ncompare-policy fly fly")
        trace = log["trace_policy"][0]
        self.assertEqual(*log["audit_work"])
        self.assertTrue(trace["audit"]["consistent"])
        self.assertFalse(trace["truncated"])
        self.assertEqual(sum(e["cost"] for e in trace["trace"]), trace["total_cost"])
        self.assertTrue({"guard", "short_circuit", "branch", "primitive", "history", "outcome"}
                        <= {e["kind"] for e in trace["trace"]})
        for row in log["compare_policy"][0]["rows"]:
            for field in ("solver_cost", "selector_cost", "total_cost", "verdict"):
                self.assertEqual(trace[field], row[field])

    def test_collection_completion_and_penalty(self):
        probe = self.fly("eval-seq solve-leaf\neval-seq normalize fixpoint compact ; solve-leaf")["eval_seq"]
        cap = probe[0]["total_cost"]
        self.assertLess(cap, probe[1]["total_cost"])
        output = subprocess.check_output([
            sys.executable, Path(__file__).with_name("compare_policies.py"),
            "--binary", BINARY, "--macro", "a = solve-leaf", "--macro", "b = solve-leaf",
            "--macro", "c = normalize fixpoint compact ; solve-leaf", "--policies", "a b c",
            "--cutoff-cost", str(cap), "--penalty", "3", self.cnf], text=True)
        report = json.loads(output)
        case = report["cases"][0]
        self.assertTrue(case["agreement"])
        self.assertFalse(case["complete_agreement"])
        self.assertFalse(report["complete_agreement"])
        self.assertEqual(case["completed"], 2)
        b, c = (report["summary"][x] for x in ("b", "c"))
        self.assertEqual((b["sat"], b["ties"], b["pairs"], b["common_pairs"]), (1, 1, 1, 0))
        self.assertEqual(b["geomean_node_ratio"], 1)
        self.assertIsNone(c["geomean_ratio"])
        self.assertEqual((c["cutoff"], c["penalized_mean_cost"]), (1, cap * 3))

    def test_cached_residual_counts_and_cost(self):
        self.cnf.write_text("p cnf 9 3\n1 2 0\n2 3 4 0\n1 2 3 5 0\n")
        log = self.fly("eval-seq normalize fixpoint compact\n"
                       "eval-seq normalize cached fixpoint compact\n"
                       "eval-seq normalize cached fixpoint compact ; if residual_n == 5 and "
                       "residual_m2 == 1 and residual_m3 == 1 and residual_long == 1 "
                       "and residual_all_binary == 0 then solve-leaf\naudit-work")
        plain, cached, guarded = log["eval_seq"]
        self.assertGreater(cached["solver_cost"], plain["solver_cost"])
        self.assertEqual(guarded["leaf_calls"], 1)
        self.assertTrue(log["audit_work"][0]["consistent"])

    def test_scc_modes(self):
        cmds = ("macro g = fixpoint compact ; scc solve\n"
                "macro h = fixpoint compact ; scc equiv\n"
                "eval-seq normalize cached fixpoint g\neval-seq normalize cached fixpoint h")
        solve, equiv = self.fly(cmds)["eval_seq"]
        self.assertEqual(solve["verdict"], "SAT")
        self.assertEqual(solve["policy_profile"]["probing"]["scc_models"], 1)
        self.assertEqual(equiv["policy_profile"]["probing"]["scc_idle"], 1)
        self.assertNotEqual(equiv["verdict"], "SAT")
        self.cnf.write_text("p cnf 4 2\n1 2 0\n2 3 4 0\n")
        solve = self.fly(cmds)["eval_seq"][0]
        self.assertEqual(solve["policy_profile"]["probing"]["scc_skipped"], 1)
        self.assertNotEqual(solve["verdict"], "SAT")

    def test_normal_guard_short_circuit(self):
        log = self.fly("macro g = fixpoint compact ; if residual_all_binary == 1 or "
                       "1 / 0 > 0 then scc solve\nmacro h = fixpoint compact ; "
                       "if residual_n == 0 and 1 / 0 > 0 then compact else scc solve\n"
                       "eval-seq normalize cached fixpoint g\neval-seq normalize cached fixpoint h")
        for row in log["eval_seq"]:
            self.assertEqual(row["verdict"], "SAT")
            self.assertEqual(row["selector_cost"], 1)

    def test_scc_arithmetic_history(self):
        self.cnf.write_text("p cnf 6 5\n-1 2 0\n-2 3 0\n-3 1 0\n1 4 5 0\n-1 -4 6 0\n")
        log = self.fly("macro g = fixpoint compact ; scc equiv\n"
                       "eval-seq normalize track cached fixpoint g ; if recent_scc_productive == 1 "
                       "and recent_scc_equivs * 10000 > recent_scc_cost "
                       "and recent_scc_skipped == 1 then solve-leaf\naudit-work")
        self.assertEqual(log["eval_seq"][0]["leaf_calls"], 1)
        self.assertTrue(log["audit_work"][0]["consistent"])

    def test_policy_comparison_and_collection(self):
        log = self.fly("macro a = pass t0\nmacro b = solve-leaf\neval-seq noop\naudit-work\n"
                       "compare-policy a b\naudit-work")
        self.assertEqual(*log["audit_work"])
        result = log["compare_policy"][0]
        self.assertTrue(result["agreement"])
        a, b = result["rows"]
        for row in (a, b):
            self.assertTrue(row["verified"])
            self.assertTrue(row["audit"]["consistent"])
        self.assertAlmostEqual(b["ratio"], b["total_cost"] / a["total_cost"])
        other = self.cnf.with_name("other.cnf")
        other.write_text("p cnf 1 2\n1 0\n-1 0\n")
        output = subprocess.check_output([
            sys.executable, Path(__file__).with_name("compare_policies.py"),
            "--binary", BINARY, "--macro", "a = pass t0", "--macro", "b = solve-leaf",
            "--policies", "a b", self.cnf.parent], text=True)
        collection = json.loads(output)
        self.assertEqual(collection["summary"]["b"]["pairs"], 2)
        self.assertEqual({c["rows"][0]["verdict"] for c in collection["cases"]}, {"SAT", "UNSAT"})

    def test_normalization_recipe_lift_and_recursive_replay(self):
        self.cnf.write_text("p cnf 6 5\n-1 2 0\n-2 3 0\n-3 1 0\n1 4 5 0\n-1 -4 6 0\n")
        path = self.cnf.with_suffix(".pilotcp")
        policy = ("macro round = fixpoint compact ; scc\n"
                  "macro norm = normalize fixpoint round\n"
                  "macro fly = norm ; if n <= 3 then solve-leaf else split @top-var recurse fly\n"
                  "macro direct = pass t0 ; if n <= 3 then solve-leaf else split @top-var recurse direct\n")
        rows = self.fly(policy + "eval-seq --model direct\naudit-work\neval-seq --model fly\naudit-work\n"
                        "cutoff-cost 30\neval-seq --model fly\naudit-work\ncheckpoint a\n"
                        f"save-checkpoint a {path}")
        native, recipe, cut = rows["eval_seq"]
        for key in ("total_cost", "solver_cost", "selector_cost", "logical_verdict", "model", "splits"):
            self.assertEqual(native[key], recipe[key])
        self.assertEqual(recipe["native_calls"], 0)
        self.assertGreater(recipe["splits"], 0)
        model = set(recipe["model"])
        for clause in [(-1, 2), (-2, 3), (-3, 1), (1, 4, 5), (-1, -4, 6)]:
            self.assertTrue(model.intersection(clause))
        self.assertTrue(all(a["consistent"] for a in rows["audit_work"]))
        self.assertEqual(cut["verdict"], "CUTOFF")
        self.assertIn("compact", cut["policy_profile"]["costs"])
        self.assertNotIn("scc", cut["policy_profile"]["costs"])
        restored = self.fly(f"load-checkpoint b {path}\nresume b 100000\naudit-work")
        for key in ("total_cost", "logical_verdict", "policy_profile", "by_depth"):
            self.assertEqual(recipe[key], restored["resume"][0][key])
        self.assertTrue(restored["audit_work"][0]["consistent"])

    def test_normalization_primitives_share_work_and_respect_cache_carry(self):
        self.cnf.write_text("p cnf 4 3\n1 2 0\n2 3 0\n3 4 0\n")
        rows = self.fly("macro round = fixpoint compact ; scc\n"
                        "eval-seq let round = 1 ; if active round then pass t0\naudit-work\n"
                        "eval-seq let round = 1 ; if active round then normalize fixpoint round\naudit-work")
        native, macro = rows["eval_seq"]
        self.assertEqual(native["total_cost"], macro["total_cost"])
        self.assertGreater(macro["solver_cost"], 0)
        costs = macro["policy_profile"]["costs"]
        self.assertEqual(sum(costs[k]["cost"] for k in ("normalize:init", "compact", "scc")), macro["solver_cost"])
        self.assertNotIn("pass:t0", costs)
        self.assertTrue(all(a["consistent"] for a in rows["audit_work"]))

    def test_integer_loop_targets_and_metering(self):
        rows = self.fly("macro add(v) = set scratch[0] = scratch[0] + v * 2\n"
                        "eval-seq for i = 1..2 do add({i}) ; int sum = scratch[0] ; "
                        "if {sum} == 6 then def-or {sum-1} {sum} ; solve-leaf\naudit-work")
        e = rows["eval_seq"][0]
        self.assertIn("def-or 5 6", e["expanded"])
        self.assertTrue(rows["audit_work"][0]["consistent"])
        costs = e["policy_profile"]["costs"]
        self.assertNotIn("interpolate", costs)
        self.assertEqual(costs["int"]["cost"], 0)
        self.assertGreater(costs["set"]["cost"], 0)
        for key in ("for", "integer"):
            self.assertGreater(costs[key]["cost"], 0)
        self.assertEqual(costs["int"]["calls"], 1)
        self.assertEqual(costs["set"]["calls"], 2)
        cut = self.fly("cutoff-cost 12\neval-seq for i = 1..256 do noop ; solve-leaf\naudit-work")
        self.assertEqual(cut["eval_seq"][0]["verdict"], "CUTOFF")
        self.assertTrue(cut["audit_work"][0]["consistent"])

    def test_php_compact_chain_matches_explicit_steps(self):
        from itertools import combinations
        k = 10
        rows = [[i*k+j+1 for j in range(k)] for i in range(k+1)]
        clauses = list(rows)
        for group in rows + list(zip(*rows)):
            clauses.extend([-a, -b] for a, b in combinations(group, 2))
        self.cnf.write_text(f"p cnf {k*(k+1)} {len(clauses)}\n" +
                            "".join(" ".join(map(str, c))+" 0\n" for c in clauses))
        chain = "sym-chain mode=compact blocks=11x10 " + ":".join(map(str, rows[0]))
        log = self.fly(f"eval-seq {chain} ; solve-leaf\naudit-work")
        e = log["eval_seq"][0]
        self.assertEqual((e["logical_verdict"], e["splits"], e["leaf_calls"]), ("UNSAT", 0, 1))
        self.assertEqual(e["steps"].count("sym-break"), 8)
        self.assertGreater(e["policy_profile"]["costs"]["sym-chain"]["cost"], 0)
        self.assertTrue(log["audit_work"][0]["consistent"])
        explicit = self.fly("eval-seq " + " ; ".join(e["expanded"]))["eval_seq"][0]
        self.assertEqual(e["solver_cost"], explicit["solver_cost"])
        self.assertGreater(e["selector_cost"], explicit["selector_cost"])
        cut = self.fly(f"cutoff-cost 500\neval-seq {chain} ; solve-leaf\naudit-work")
        self.assertEqual(cut["eval_seq"][0]["verdict"], "CUTOFF")
        self.assertTrue(cut["audit_work"][0]["consistent"])

    def test_fallback_breakdown_and_reset(self):
        rows = self.fly("macro leaf = solve-leaf\neval-seq let p = @top-xor3 ; "
                        "try split p recurse leaf else noop ; try sym-break 1:2 else noop ; "
                        "let q = 1 ; try choicesplit q recurse leaf else solve-leaf\n"
                        "fallbacks\naudit-work\neval-seq solve-leaf\nfallbacks")
        first, second = rows["fallbacks"]
        self.assertEqual(first["reasons"], {"missing_candidate": 1, "permutation": 1, "non_eo": 1})
        self.assertEqual(first["total"], 3)
        self.assertEqual(second["total"], 0)
        self.assertTrue(rows["audit_work"][0]["consistent"])

    def test_validation_cache_rebind_and_move(self):
        self.cnf.write_text("p cnf 4 5\n1 2 3 0\n-1 -2 0\n-1 -3 0\n-2 -3 0\n-1 4 0\n")
        rows = self.fly("macro leaf = solve-leaf\neval-seq let g = @smallest-eo ; "
                        "if active g then choicesplit g recurse leaf\naudit-work\n"
                        "eval-seq let p = 1 ; if active p then noop ; let p = 2 ; "
                        "if active p then def-or 1 2 ; if active p then solve-leaf\naudit-work")
        a, b = [e["policy_profile"]["costs"] for e in rows["eval_seq"]]
        self.assertEqual((a["active"]["calls"], a["active"]["cache_hits"]), (2, 1))
        self.assertEqual((b["active"]["calls"], b["active"]["cache_hits"]), (3, 0))
        self.assertEqual(b["invalidate"]["calls"], 2)
        self.assertTrue(all(r["consistent"] for r in rows["audit_work"]))

    def test_policy_counters_across_nodes_and_disk_resume(self):
        path = self.cnf.with_suffix(".pilotcp")
        policy = ("eval-all on\nmacro leaf = solve-leaf\n"
                  "macro child = if misses(@top-xor3) >= 1 and fallback_rate(go) == 50 "
                  "then solve-leaf else split 3 recurse leaf\n"
                  "macro go = let p = @top-xor3 ; try noop else noop ; "
                  "try split p recurse leaf else split 1 recurse child\n")
        rows = self.fly(policy + "eval-seq go\nfallbacks\naudit-work")
        full = rows["eval_seq"][0]
        self.assertEqual(full["splits"], 1)
        self.assertEqual(rows["fallbacks"][0]["total"], 1)
        self.assertTrue(rows["audit_work"][0]["consistent"])
        limit = full["total_cost"] // 2
        cut = self.fly(policy + f"cutoff-cost {limit}\neval-seq go\ncheckpoint c\nsave-checkpoint c {path}")
        self.assertEqual(cut["eval_seq"][0]["verdict"], "CUTOFF")
        disk = self.fly(f"load-checkpoint d {path}\nresume d 100000\nfallbacks\naudit-work")
        for key in ("total_cost", "policy_profile", "branches", "logical_verdict"):
            self.assertEqual(disk["resume"][0][key], full[key])
        self.assertEqual(rows["fallbacks"], disk["fallbacks"])
        self.assertTrue(disk["audit_work"][0]["consistent"])

    def test_wave_interrupt_is_billed_without_using_partial_rank(self):
        for sel in ("@top-wave", "@top-wave-var"):
            with self.subTest(selector=sel):
                call = f"eval-seq split {sel} recurse leaf"
                rows = self.fly(f"macro leaf = solve-leaf\n{call}\ncutoff-cost 80\n"
                                f"{call}\naudit-work\nresume-latest 100000\naudit-work")
                full, cut = rows["eval_seq"]
                self.assertEqual(cut["policy_splits"], 0)
                self.assertEqual(cut["verdict"], "CUTOFF")
                self.assertLess(cut["selector_cost"], full["selector_cost"])
                self.assertGreaterEqual(cut["selector_cost"], 80)
                self.assertEqual(cut["policy_profile"]["costs"][sel + "#1"]["no_candidate"], 0)
                for key in ("total_cost", "policy_profile", "verdict", "by_depth"):
                    self.assertEqual(full[key], rows["resume"][0][key])
                self.assertTrue(all(a["consistent"] for a in rows["audit_work"]))

    def test_bva_preview_interrupt_and_attribution(self):
        clauses = [f"{i} {j} 0\n" for i in range(1, 5) for j in range(5, 9)]
        self.cnf.write_text("p cnf 8 16\n" + "".join(clauses))
        body = "eval-seq if has @top-bva then solve-leaf else solve-leaf"
        rows = self.fly(f"{body}\ncutoff-cost 160\n{body}\naudit-work")
        full, cut = rows["eval_seq"]
        self.assertLess(cut["selector_cost"], full["selector_cost"])
        self.assertEqual(cut["leaf_calls"], 0)
        cost = cut["total_cost"]
        self.assertGreaterEqual(cost, 160)
        self.assertEqual(cut["cutoff_info"], dict(kind="total", budget=160, spent=cost,
                         overshoot=cost-160, depth=0, last_operation="@top-bva#1",
                         last_operation_cost=cost))
        self.assertTrue(rows["audit_work"][0]["consistent"])

    def test_portfolio_stats_preserve_attempt_costs(self):
        body = ("macro fly = fl-local cands hops=1 limit=2 @top-big-var ; solve-leaf\n"
                "portfolio fly:1 fly:1000000\nportfolio --stats fly:1 fly:1000000")
        plain, detail = self.fly(body)["portfolio"]
        self.assertEqual(plain["total_cost"], detail["total_cost"])
        a, b = detail["attempts"]
        self.assertEqual(a["cutoff_info"]["budget"], 1)
        self.assertNotIn("stats", plain["attempts"][0])
        stats = b["stats"]
        self.assertEqual(stats["leaf_calls"], 1)
        self.assertEqual(stats["max_depth"], 0)
        self.assertLessEqual(stats["min_residual_vars"], 8)
        self.assertTrue(stats["probe_results"])
        self.assertEqual(stats["selector_costs"]["@top-big-var#1"],
                         b["profile"]["costs"]["@top-big-var#1"]["cost"])

    def test_audit_work_independent_of_session_settings(self):
        rows = self.fly("eval-seq if n + 1 > 2 then solve-leaf\ncutoff 1\naudit-work\naudit-work")
        first, second = rows["audit_work"]
        self.assertEqual(first, second)
        self.assertEqual(first["accounting_version"], "fuel-v2")
        self.assertEqual(first["total_cost"], rows["eval_seq"][0]["total_cost"])
        for key in ("total", "operation", "macro", "policy", "depth"):
            self.assertEqual(first[key + "_delta"], 0)

    def test_open_residual_stats_exclude_empty_terminals(self):
        cmd = ("macro leaf = pass t0 ; solve-leaf\n"
               "macro go = split 1 recurse leaf\neval-all on\n"
               "portfolio --stats go:100000")
        self.cnf.write_text("p cnf 4 2\n1 2 0\n1 3 4 0\n")
        stats = self.fly(cmd)["portfolio"][0]["attempts"][0]["stats"]
        self.assertEqual(stats["min_residual_vars"], 0)
        self.assertEqual(stats["terminal_branches"], 2)
        self.assertGreater(stats["min_open_residual_vars"], 0)
        self.assertGreater(stats["min_open_residual_lits"], 0)
        self.assertLessEqual(stats["min_open_residual_vars"], stats["mean_open_residual_vars"])
        self.cnf.write_text("p cnf 1 1\n1 0\n")
        stats = self.fly("macro f = pass t0\nportfolio --stats f:5000")["portfolio"][0]["attempts"][0]["stats"]
        self.assertEqual(stats["open_observations"], 0)
        self.assertIsNone(stats["mean_open_residual_vars"])
        self.assertIsNone(stats["min_open_residual_lits"])
        self.assertEqual(stats["terminal_branches"], 1)

    def test_selected_portfolio_frontier_is_independent_of_later_attempts(self):
        path = self.cnf.with_suffix(".pilotcp")
        policy = ("eval-all on\nmacro leaf = solve-leaf\n"
                  "macro go(R) = split @top-var#R recurse leaf\n")
        rows = self.fly(policy + "portfolio --stats --keep=2:pick go R=1..2 budget=150,10000\n"
                        f"checkpoint-info pick\nsave-checkpoint pick {path}\neval-seq go(2)")
        attempts = rows["portfolio"][0]["attempts"]
        self.assertEqual(len(attempts), 3)
        self.assertEqual(attempts[1]["checkpoint"], "pick")
        self.assertNotIn("checkpoint", attempts[0])
        self.assertEqual(rows["checkpoint_info"][0]["frontier"], attempts[1]["frontier"])
        self.assertEqual(attempts[1]["stats"]["terminal_branches"],
                         attempts[1]["frontier"]["completed_subtrees"])
        restored = self.fly(f"load-checkpoint x {path}\nresume x 10000\naudit-work")
        self.assertTrue(restored["audit_work"][0]["consistent"])
        for field in ("total_cost", "by_depth", "branches", "verdict", "policy_profile"):
            self.assertEqual(restored["resume"][0][field], rows["eval_seq"][0][field])

    def test_portfolio_keep_rejects_collision_and_bad_indices(self):
        proc = subprocess.run([BINARY, "--pilot-solo", "--json", self.cnf],
                              input="macro f = if n > 0 then solve-leaf\nportfolio --keep=1:a f:1\n"
                                    "portfolio --keep=1:a f:1\nportfolio --keep=0:b f:1\n"
                                    "portfolio --keep=2:b f:1\ncheckpoint-info a\nquit\n",
                              capture_output=True, text=True, check=True, timeout=15)
        rows = list(map(json.loads, proc.stdout.splitlines()))
        self.assertEqual(sum(r["event"] == "error" for r in rows), 3)
        self.assertTrue(any(r["event"] == "checkpoint_info" for r in rows))

    def test_sampling_is_monotone_and_free(self):
        cmd = ("macro f = solve-leaf\neval-all on\nsample-total 1\n"
               "eval-seq split 1 recurse f\nsample-total off\neval-seq split 1 recurse f")
        sampled, plain = self.fly(cmd)["eval_seq"]
        self.assertNotIn("progress_samples", plain)
        for field in ("by_depth", "total_cost", "policy_profile", "branches"):
            self.assertEqual(sampled[field], plain[field])
        points = sampled["progress_samples"]
        self.assertGreaterEqual(len(points), 2)
        self.assertTrue(points[-1]["final"])
        self.assertEqual(points[-1]["tree_coverage"], 1)
        self.assertEqual(points[-1]["completed_subtrees"], 2)
        self.assertEqual(points[-1]["total_cost"], plain["total_cost"])
        self.assertEqual(points[-1]["pending_branches"], 0)
        for a, b in zip(points, points[1:]):
            self.assertLessEqual(a["total_cost"], b["total_cost"])
            self.assertLessEqual(a["tree_coverage"], b["tree_coverage"])
        for row in points:
            self.assertEqual(row["solver_cost"] + row["selector_cost"], row["total_cost"])

    def test_budget_metrics_use_live_caps_and_bill_subtraction(self):
        rows = self.fly("cutoff-cost 900\n"
                        "eval-seq if remaining_total_cost == 900 and remaining_total_cost == 898 "
                        "and remaining_total_cost == 896 then solve-leaf\naudit-work\n"
                        "cutoff off\n"
                        "eval-seq if remaining_total_cost > 1000000000 then solve-leaf")
        limited, unlimited = rows["eval_seq"]
        self.assertEqual(limited["policy_profile"]["costs"]["arithmetic"]["cost"], 6)
        self.assertEqual(limited["leaf_calls"], 1)
        self.assertEqual(unlimited["leaf_calls"], 1)
        self.assertEqual(unlimited["policy_profile"]["costs"]["arithmetic"]["cost"], 2)
        self.assertTrue(rows["audit_work"][0]["consistent"])

    def test_ancestor_budget_survives_second_disk_checkpoint(self):
        path = self.cnf.with_suffix(".pilotcp")
        cmd = ("eval-all on\nmacro leaf = solve-leaf\n"
               "macro middle = if remaining_total_cost < 140 then split 3 recurse leaf "
               "else split 4 recurse leaf\n"
               "macro go = if remaining_total_cost < 140 then split 1 recurse middle "
               "else split 2 recurse middle\nsample-total 1\ncutoff-cost 110\n"
               "eval-seq go\nresume-latest 120\ncheckpoint twice\n"
               f"save-checkpoint twice {path}\nresume twice 10000")
        rows = self.fly(cmd)
        cut, expected = rows["resume"]
        self.assertEqual(cut["verdict"], "CUTOFF")
        restored = self.fly(f"load-checkpoint again {path}\nresume again 10000\naudit-work")
        self.assertTrue(restored["audit_work"][0]["consistent"])
        for field in ("total_cost", "policy_profile", "branches", "progress_samples"):
            self.assertEqual(restored["resume"][0][field], expected[field])

    def test_symmetry_projects_models_and_preserves_unsat(self):
        self.cnf.write_text("p cnf 4 2\n1 2 3 4 0\n-1 -2 -3 -4 0\n")
        rows = self.fly("eval-seq --model sym-break 1:2 3:4 ; solve-leaf\naudit-work")
        result = rows["eval_seq"][0]
        self.assertEqual(result["verdict"], "SAT")
        self.assertEqual(result["native_calls"], 0)
        self.assertEqual(len(result["model"]), 4)
        self.assertTrue(any(x > 0 for x in result["model"]))
        self.assertTrue(any(x < 0 for x in result["model"]))
        self.assertGreater(result["policy_profile"]["costs"]["sym-break"]["cost"], 0)
        self.assertTrue(rows["audit_work"][0]["consistent"])
        self.cnf.write_text("p cnf 2 4\n1 2 0\n-1 2 0\n1 -2 0\n-1 -2 0\n")
        rows = self.fly("eval-seq sym-break 1:2 ; solve-leaf\naudit-work")
        self.assertEqual(rows["eval_seq"][0]["verdict"], "UNSAT")
        self.assertTrue(rows["audit_work"][0]["consistent"])

    def test_sample_storage_is_bounded_and_keeps_final_point(self):
        self.cnf.write_text("p cnf 22 11\n" + "".join(f"{i} {i+11} 0\n" for i in range(1, 12)))
        rows = self.fly("eval-all on\nsample-total 1\n"
                        "macro go = if depth < 10 then split @top-var recurse go else solve-leaf\n"
                        "eval-seq go\naudit-work")
        r = rows["eval_seq"][0]
        self.assertEqual(len(r["progress_samples"]), 1024)
        self.assertGreater(r["samples_dropped"], 0)
        self.assertTrue(r["progress_samples"][-1]["final"])
        self.assertEqual(r["progress_samples"][-1]["total_cost"], r["total_cost"])
        self.assertTrue(rows["audit_work"][0]["consistent"])

    def test_symmetric_opening_survives_disk_and_projects_witness(self):
        self.cnf.write_text("p cnf 4 2\n1 2 3 4 0\n-1 -2 -3 -4 0\n")
        path = self.cnf.with_suffix(".pilotcp")
        policy = ("eval-all on\nmacro leaf = solve-leaf\n"
                  "macro start = sym-break 1:2 3:4 ; split 1 recurse leaf\n")
        full = self.fly(policy + "eval-seq --model start")["eval_seq"][0]
        cap = full["by_depth"][0]["profile"]["costs"]["sym-break"]["cost"] + full["by_depth"][0]["profile"]["costs"]["active-vars"]["cost"] + 1
        rows = self.fly(policy + f"cutoff-cost {cap}\neval-seq start\ncheckpoint a\n"
                        f"save-checkpoint a {path}")
        self.assertEqual(rows["eval_seq"][0]["frontier"]["max_pending_depth"], 1)
        restored = self.fly(f"load-checkpoint a {path}\nresume a 50000\nmodel\nverify-model\naudit-work")
        self.assertEqual(restored["model"][0]["model"], full["model"])
        self.assertEqual(restored["resume"][0]["by_depth"], full["by_depth"])
        self.assertTrue(restored["audit_work"][0]["consistent"])

    def test_symmetry_failure_leaves_formula_unchanged(self):
        proc = subprocess.run([BINARY, "--pilot-solo", "--json", self.cnf],
                              input="eval-seq sym-break 1:2 ; solve-leaf\neval-seq --model solve-leaf\nquit\n",
                              text=True, capture_output=True, check=True, timeout=15)
        rows = list(map(json.loads, proc.stdout.splitlines()))
        errors = [r for r in rows if r["event"] == "error"]
        self.assertEqual(len(errors), 1)
        self.assertIn("verification work", errors[0]["message"])
        model = next(r["model"] for r in rows if r["event"] == "eval_seq")
        self.assertTrue(all(i in model or i+1 in model for i in range(1, 8)))

    def test_compact_symmetry_orders_only_verified_prefix(self):
        self.cnf.write_text("p cnf 6 6\n1 2 0\n3 4 0\n5 6 0\n-1 -2 0\n-3 -4 0\n-5 -6 0\n")
        rows = self.fly("eval-seq --model sym-break prefix=2 1:2 3:4 5:6 ; solve-leaf\naudit-work")
        result = rows["eval_seq"][0]
        self.assertEqual(result["verdict"], "SAT")
        self.assertIn(1, result["model"])
        self.assertIn(-2, result["model"])
        self.assertTrue(rows["audit_work"][0]["consistent"])

    def test_three_way_frontier_counts_only_closed_children(self):
        self.cnf.write_text("p cnf 5 6\n1 2 3 0\n-1 -2 0\n-2 -3 0\n-1 -3 0\n-1 4 0\n-4 5 0\n")
        full = self.fly("macro f = solve-leaf\neval-all on\n"
                        "eval-seq choicesplit @smallest-eo recurse f")["eval_seq"][0]
        cap = full["selector_cost"] + full["branches"][0]["solver_cost"] + 1
        rows = self.fly(f"macro f = solve-leaf\neval-all on\ncutoff-cost {cap}\n"
                        "eval-seq choicesplit @smallest-eo recurse f\naudit-work")
        cut = rows["eval_seq"][0]
        self.assertEqual(cut["frontier"]["pending_siblings"], 1)
        self.assertEqual(cut["frontier"]["completed_subtrees"], 1)
        self.assertAlmostEqual(cut["frontier"]["tree_coverage"], 1 / 3)
        self.assertTrue(rows["audit_work"][0]["consistent"])

    def test_probe_cutoff_names_probe_before_history_update(self):
        rows = self.fly("cutoff-cost 140\neval-seq fl-local cands hops=1 limit=2 @top-big-var ; "
                        "solve-leaf\naudit-work")
        cut = rows["eval_seq"][0]
        self.assertEqual(cut["cutoff_info"]["last_operation"], "fl-local:cands")
        self.assertEqual(cut["cutoff_info"]["last_operation_cost"], cut["solver_cost"])
        self.assertTrue(rows["audit_work"][0]["consistent"])

    def test_grid_stats_do_not_change_planning_work(self):
        rows = self.fly("macro place(R) = if has @top-var#R then solve-leaf\n"
                        "portfolio place R=1..2 budget=10,20000\n"
                        "portfolio --stats place R=1..2 budget=10,20000")
        a, b = rows["portfolio"]
        self.assertEqual(a["planning_work"], b["planning_work"])
        self.assertEqual(a["total_cost"], b["total_cost"])
        self.assertEqual(b["total_cost"], b["planning_work"]["ticks"] +
                         sum(attempt["total_cost"] for attempt in b["attempts"]))
        self.assertTrue(all("stats" in attempt for attempt in b["attempts"]))

    def test_frontier_survives_fresh_session(self):
        path = self.cnf.with_suffix(".pilotcp")
        cmd = "macro f = solve-leaf\neval-all on\neval-seq split 1 recurse f"
        full = self.fly(cmd)["eval_seq"][0]
        cap = full["total_cost"] // 2 + 1
        rows = self.fly(f"{cmd}\ncutoff-cost {cap}\neval-seq split 1 recurse f\ncheckpoint a\n"
                        f"checkpoint-info a\nsave-checkpoint a {path}")
        full, cut = rows["eval_seq"]
        self.assertEqual(cut["cutoff_info"]["kind"], "total")
        self.assertEqual(cut["cutoff_info"]["last_operation"], "solve-leaf")
        self.assertGreater(cut["cutoff_info"]["last_operation_cost"], 0)
        frontier = cut["frontier"]
        self.assertEqual(frontier, dict(completed_subtrees=1, pending_siblings=0,
                         max_pending_depth=1, min_pending_vars=7, max_pending_vars=7,
                         unknown_sizes=0, tree_coverage=0.5))
        self.assertEqual(rows["checkpoint_info"][0]["frontier"], frontier)
        loaded = self.fly(f"load-checkpoint b {path}\ncheckpoint-info b\nresume b 50000\naudit-work")
        self.assertEqual(loaded["checkpoint_info"][0]["frontier"], frontier)
        self.assertTrue(loaded["audit_work"][0]["consistent"])
        self.assertEqual(loaded["resume"][0]["by_depth"], full["by_depth"])


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--binary", type=Path, default=BINARY)
    options, remaining = parser.parse_known_args()
    BINARY = options.binary.resolve()
    unittest.main(argv=[sys.argv[0], *remaining])
