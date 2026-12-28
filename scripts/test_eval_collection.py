#!/usr/bin/env python3
"""Standard-library integration tests. Run with --binary pointing at the v37-i build."""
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
        self.assertEqual(root["ticks"], root["leaf"]["cache_ticks"])
        self.assertEqual(root["ticks"], root["leaf"]["work"]["ticks"])
        self.assertEqual(report["modes"]["native"]["leaf"]["calls"], 0)

    def test_adaptive_thresholds_and_shared_leaf_work(self):
        from bench_leaf import bench
        for copies in (1, 4):
            path = self.root / f"density{copies}.cnf"
            clauses = [f"{i} {i % 16 + 1} {(i+1) % 16 + 1} 0" for i in range(1,17)] * copies
            path.write_text(f"p cnf 16 {len(clauses)}\n" + "\n".join(clauses) + "\n")
            modes = bench(BINARY.resolve(), path, 1)["modes"]
            expected = "fixed14" if copies == 1 else "fixed22"
            self.assertEqual(modes["adaptive"]["ticks"], modes[expected]["ticks"])
            self.assertEqual(modes["adaptive"]["leaf"], modes[expected]["leaf"])
            self.assertNotEqual(modes["fixed14"]["ticks"], modes["fixed22"]["ticks"])

    def test_native_root_trace_uses_new_work_once(self):
        import analyze_observatory
        path = self.root / "leaf.jsonl"
        proc = subprocess.run([BINARY, self.small, "--root-leaf", "--verify",
                               "--observe", path], capture_output=True, text=True)
        self.assertIn(proc.returncode, (0, 10), proc.stderr)
        trace = analyze_observatory.load_trace(path)
        self.assertEqual(trace["header"]["accounting_version"], "work-v5")
        self.assertEqual(trace["header"]["solver_version"], "v37-i")
        self.assertTrue(trace["header"]["config"]["root_leaf"])
        leaves = [e for e in trace["events"] if e["type"] == "leaf_solve"]
        self.assertEqual(len(leaves), 1)
        self.assertEqual(leaves[0]["work_delta"], trace["footer"]["total_work"])

    def test_work_v5_journal_rejects_bad_totals_and_steps(self):
        import analyze_observatory as analyzer
        _, path = self.trace()
        trace = analyzer.load_trace(path)
        self.assertEqual(trace["header"]["accounting_version"], "work-v5")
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
                            "--policy", "repeat 2 pick", self.small)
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
            self.assertEqual(result["move_ticks"] + result["downstream_ticks"],
                             result["cache_ticks"])

    def test_recursive_collection_and_symbolic_policy(self):
        sub = self.root / "inner dir"
        sub.mkdir()
        (sub / "second.cnf").write_text("p cnf 4 2\n1 2 3 0\n1 2 4 0\n")
        report = self.batch("--policy", "def-or1 @top-er ; pass t0", self.root)
        self.assertEqual(report["summary"]["compared"], 2)
        for row in report["rows"]:
            self.assertTrue(row["policy"]["steps"][0].startswith("def-or1:"))
            self.assertIn("selector_ns", row["policy"])
            self.assertEqual(row["policy"]["cache_ticks"],
                             row["policy"]["move_ticks"] + row["policy"]["downstream_ticks"])
            self.assertEqual(row["ratio"], row["policy"]["cache_ticks"] / row["baseline"]["cache_ticks"])

    def test_cutoff_leaves_reference_complete_and_excludes_ratios(self):
        report = self.batch("--policy", "pass t0", "--cutoff", "0", self.small)
        row = report["rows"][0]
        self.assertEqual(row["baseline"]["verdict"], "SAT")
        self.assertEqual(row["policy"]["cache_ticks"], 0)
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
        # The last MS child contains opposite units. Its T0 preflight
        # terminates at zero modeled ticks and cannot enter a log mean.
        self.assertEqual(result["summary"]["counts"],
                         {"compared": len(expected) - 1, "zero_cost": 1})
        self.assertEqual(result["rows"][-1]["policy"]["cache_ticks"], 0)
        self.assertIsNone(result["rows"][-1]["ratio"])
        # A different source CNF must fail before a score can enter the statistics.
        bad = self.batch("--policy", "pass t0", "--replay", self.small, trace, code=1)
        self.assertEqual(bad["summary"]["counts"], {"error": len(expected)})
        self.assertIsNone(bad["summary"]["win_rate"])

    def test_summary_excludes_incomplete_and_orders_regressions(self):
        rows = [dict(cnf=str(i), ratio=r, status="compared", policy={"selector_ns": 3, "selector_ticks": 7})
                for i, r in enumerate((0.25, 1, 2, 4))]
        summary = runner.summarize(rows + [{"status": "cutoff", "ratio": None}])
        self.assertAlmostEqual(summary["geomean_ratio"], 2 ** 0.25)
        self.assertEqual(summary["win_rate"], 0.25)
        self.assertEqual(summary["ties"], 1)
        self.assertEqual(summary["compared_selector_ns"], 12)
        self.assertEqual(summary["compared_selector_ticks"], 28)
        self.assertEqual([r["ratio"] for r in summary["worst_regressions"]], [4, 2])

    def test_policy_cannot_send_another_interactive_command(self):
        bad = subprocess.run([sys.executable, "-B", runner.__file__, "--binary", BINARY,
                              "--policy", "pass t0\nquit", self.small], capture_output=True)
        self.assertEqual(bad.returncode, 2)


if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--binary", type=Path, default=BINARY)
    options, remaining = parser.parse_known_args()
    BINARY = options.binary.resolve()
    unittest.main(argv=[sys.argv[0], *remaining])
