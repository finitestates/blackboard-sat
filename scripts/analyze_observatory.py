#!/usr/bin/env python3
"""
Blackboard-SAT Observatory Analyzer (`obs-v1` / `work-v2` through `work-v12-a`).
Zero-dependency Python 3 (stdlib only) offline analyzer for JSONL traces emitted by
`blackboard_sat --observe <trace.jsonl> [--obs-level nodes|passes]`.

Features:
  - Multi-machine cost model evaluation (`Uniform`, `MemCost`, `BusTraffic`) from raw `Work` vectors
  - Per-pass computational expenditure vs. mathematical yield & speculative retention rate
  - Mathematical-clock trajectory & percolation-cliff characterization with (2+p)-SAT densities (a_tot, a_2, p)
  - Effective (2+p)-SAT regime separation (split nodes vs. pre-collapse refuted nodes)
  - Side-by-side comparison of two traces (`--compare traceA.jsonl traceB.jsonl`)
"""

import argparse
import json
from typing import Any, Dict, List, Optional, Tuple


JOURNAL_VERSIONS = ("work-v2", "work-v3", "work-v4", "work-v5", "work-v6", "work-v7", "work-v8", "work-v9", "work-v10", "work-v11", "work-v11-a", "work-v11-b", "work-v12", "work-v12-a")
WORK_KEYS = (
    "lit_r",
    "lit_w",
    "bin_e",
    "watch_v",
    "cl_s", "cl_j", "map_p",
    "scc_v",
    "scc_e",
    "t_push",
    "t_pop",
    "wops",
    "bytes",
)


LEGACY_KEYS = tuple(k for k in WORK_KEYS if k not in ("cl_s", "cl_j", "map_p")) + ("cl_v",)


def zero_work(version="work-v12-a") -> Dict[str, int]:
    return dict.fromkeys(WORK_KEYS if version in ("work-v12", "work-v12-a") else LEGACY_KEYS, 0)


def add_work(acc: Dict[str, int], delta: Dict[str, Any]) -> None:
    for k in LEGACY_KEYS if "cl_v" in acc else WORK_KEYS:
        acc[k] += int(delta.get(k, 0))


def eval_cost(w: Dict[str, Any], model: str, version=None) -> int:
    lit_r = int(w.get("lit_r", 0))
    lit_w = int(w.get("lit_w", 0))
    bin_e = int(w.get("bin_e", 0))
    watch_v = int(w.get("watch_v", 0))
    modern = version in ("work-v12", "work-v12-a") if version else "cl_v" not in w
    cl_v = 0 if modern else int(w.get("cl_v", 0))
    scans, jumps, probes = (int(w.get(k, 0)) if modern else 0 for k in ("cl_s", "cl_j", "map_p"))
    scc_v = int(w.get("scc_v", 0))
    scc_e = int(w.get("scc_e", 0))
    t_push = int(w.get("t_push", 0))
    t_pop = int(w.get("t_pop", 0))
    wops = int(w.get("wops", 0))
    cp_bytes = int(w.get("bytes", 0))

    if model == "Uniform":
        return (
            lit_r
            + lit_w
            + bin_e
            + watch_v
            + cl_v + scans + jumps + probes
            + scc_v
            + scc_e
            + t_push
            + t_pop
            + wops
            + (cp_bytes // 64)
        )
    if model == "MemCost":
        return (
            cl_v * 8 + scans * 2 + jumps * 8 + probes * 4
            + watch_v * 4
            + lit_r
            + lit_w * 2
            + bin_e
            + scc_v * 2
            + scc_e * 2
            + t_push
            + t_pop
            + wops
            + (cp_bytes // 64)
        )
    if model == "BusTraffic":
        return (
            lit_r
            + lit_w * 2
            + bin_e * 2
            + watch_v * 2
            + cl_v * 2 + scans * 2 + jumps * 4 + probes * 2
            + scc_v * 2
            + scc_e * 2
            + t_push * 2
            + t_pop
            + wops
            + (cp_bytes // 8)
        )
    raise ValueError(f"Unknown cost model: {model}")


def density_metrics(vars_cnt: int, clauses_cnt: int, bins_cnt: int) -> Tuple[float, float, float]:
    """Returns `(alpha_tot, alpha_2, p_long)` where `p_long = (m - m_2) / m`."""
    if vars_cnt <= 0:
        return (0.0, 0.0, 0.0)
    a_tot = clauses_cnt / vars_cnt
    a_2 = bins_cnt / vars_cnt
    p_long = (max(0, clauses_cnt - bins_cnt) / clauses_cnt) if clauses_cnt > 0 else 0.0
    return (a_tot, a_2, p_long)


def load_trace(path: str) -> Dict[str, Any]:
    header: Optional[Dict[str, Any]] = None
    footer: Optional[Dict[str, Any]] = None
    events: List[Dict[str, Any]] = []
    with open(path, "r", encoding="utf-8") as fh:
        for lineno, raw in enumerate(fh, 1):
            line = raw.strip()
            if not line:
                continue
            try:
                rec = json.loads(line)
            except json.JSONDecodeError as exc:
                raise SystemExit(f"JSON parse error in {path}:{lineno}: {exc}")
            events.append(rec)
            etype = rec.get("type")
            if etype == "run_header":
                header = rec
            elif etype == "run_footer":
                footer = rec
    if header is None:
        raise SystemExit(f"Trace {path} is missing a run_header record.")
    if header.get("accounting_version") in JOURNAL_VERSIONS:
        # Include worker, reduction, restriction and rod work in append order.
        version = header["accounting_version"]
        excluded = {"cl_v"} if version in ("work-v12", "work-v12-a") else {"cl_s", "cl_j", "map_p"}
        running = zero_work(version)
        keys = running.keys()
        for index, event in enumerate(events):
            if event.get("step") != index:
                raise SystemExit(f"Nonconsecutive journal step in {path} at event {index}")
            if excluded.intersection(event.get("work_delta", {})):
                raise SystemExit(f"Mixed accounting versions at step {index}")
            add_work(running, event.get("work_delta", {}))
            for key in ("cum_work", "total_work"):
                if key in event:
                    vector = event[key]
                    if (excluded.intersection(vector) or any(vector.get(k) != running[k] for k in keys)
                            or vector.get("cost", vector.get("ticks") if not header["accounting_version"].startswith(("work-v11", "work-v12")) else None) != eval_cost(running, "MemCost", version)):
                        raise SystemExit(f"Work mismatch in {path} at step {index} ({key})")
    return {"path": path, "header": header, "footer": footer, "events": events}


def summarize_passes(events: List[Dict[str, Any]]) -> List[Dict[str, Any]]:
    by_pass: Dict[str, Dict[str, Any]] = {}
    for ev in events:
        if ev.get("type") != "pass_end":
            continue
        pname = ev.get("pass", "unknown")
        bucket = by_pass.setdefault(
            pname,
            {
                "pass": pname,
                "calls": 0,
                "changed_calls": 0,
                "work": zero_work("work-v11" if "cl_v" in ev.get("work_delta", {}) else "work-v12"),
                "lits_elim": 0,
                "vars_elim": 0,
                "perm_deductions": 0,
            },
        )
        bucket["calls"] += 1
        if int(ev.get("delta_mask", 0)) != 0 or ev.get("outcome") in ("sat", "unsat"):
            bucket["changed_calls"] += 1
        add_work(bucket["work"], ev.get("work_delta", {}))
        before = ev.get("before", {})
        after = ev.get("after", {})
        dlits = int(before.get("lits", 0)) - int(after.get("lits", 0))
        dvars = int(before.get("vars", 0)) - int(after.get("vars", 0))
        if dlits > 0:
            bucket["lits_elim"] += dlits
        if dvars > 0:
            bucket["vars_elim"] += dvars
        bucket["perm_deductions"] += int(ev.get("perm_deductions", 0))

    rows = list(by_pass.values())
    for r in rows:
        w = r["work"]
        r["cost"] = eval_cost(w, "MemCost")
        r["uniform"] = eval_cost(w, "Uniform")
        r["mem"] = eval_cost(w, "BusTraffic")
        inspections = w["lit_r"] + w["bin_e"] + w["watch_v"]
        r["lit_yield"] = (r["lits_elim"] / inspections) if inspections > 0 else 0.0
        r["retention"] = (
            (r["perm_deductions"] / w["t_push"]) if w["t_push"] > 0 else None
        )
    rows.sort(key=lambda x: x["cost"], reverse=True)
    return rows


def extract_clock_series(trace: Dict[str, Any]) -> List[Tuple[int, int, int, int, int, str, str]]:
    """Returns monotonic `(cum_cost, vars, clauses, lits, bins, node_path, label)` points."""
    header = trace["header"]
    init = header.get("init", {})
    points: List[Tuple[int, int, int, int, int, str, str]] = [
        (
            0,
            int(init.get("vars", 0)),
            int(init.get("clauses", 0)),
            int(init.get("lits", 0)),
            int(init.get("bins", 0)),
            "0",
            "init",
        )
    ]
    for ev in trace["events"]:
        et = ev.get("type")
        if et == "pass_end":
            cw = ev.get("cum_work", {})
            cost = eval_cost(cw, "MemCost")
            after = ev.get("after", {})
            points.append(
                (
                    cost,
                    int(after.get("vars", 0)),
                    int(after.get("clauses", 0)),
                    int(after.get("lits", 0)),
                    int(after.get("bins", 0)),
                    str(ev.get("node_path", "")),
                    str(ev.get("pass", "pass")),
                )
            )
        elif et == "node_exit":
            cw = ev.get("cum_work", {})
            cost = eval_cost(cw, "MemCost")
            st = ev.get("state", {})
            points.append(
                (
                    cost,
                    int(st.get("vars", 0)),
                    int(st.get("clauses", 0)),
                    int(st.get("lits", 0)),
                    int(st.get("bins", 0)),
                    str(ev.get("node_path", "")),
                    f"exit:{ev.get('outcome', '')}",
                )
            )
    # Rod hits can end without a subsequent node snapshot.
    footer = trace["footer"]
    if footer and header.get("accounting_version") in JOURNAL_VERSIONS:
        cost = eval_cost(footer["total_work"], "MemCost")
        if cost > points[-1][0]:
            points.append((cost, *points[-1][1:6], "end (last snapshot)"))
    return points


def summarize_density_regimes(events: List[Dict[str, Any]]) -> Dict[str, List[Tuple[float, float, float]]]:
    """Collects `(alpha_tot, alpha_2, p_long)` for split nodes vs. pre-collapse refuted nodes."""
    last_state: Dict[str, Dict[str, Any]] = {}
    split_dens: List[Tuple[float, float, float]] = []
    refuted_dens: List[Tuple[float, float, float]] = []
    for ev in events:
        et = ev.get("type")
        np = str(ev.get("node_path", ""))
        if et == "node_enter":
            last_state[np] = ev.get("state", {})
        elif et == "pass_end":
            if ev.get("outcome") == "unsat":
                st = ev.get("before", {})
                if int(st.get("vars", 0)) > 0:
                    refuted_dens.append(
                        density_metrics(
                            int(st.get("vars", 0)),
                            int(st.get("clauses", 0)),
                            int(st.get("bins", 0)),
                        )
                    )
            else:
                last_state[np] = ev.get("after", {})
        elif et == "branch_split":
            st = last_state.get(np)
            if st and int(st.get("vars", 0)) > 0:
                split_dens.append(
                    density_metrics(
                        int(st.get("vars", 0)),
                        int(st.get("clauses", 0)),
                        int(st.get("bins", 0)),
                    )
                )
    return {"split": split_dens, "refuted": refuted_dens}


def characterize_cliff(
    points: List[Tuple[int, int, int, int, int, str, str]]
) -> Dict[str, Any]:
    if len(points) < 2:
        return {"detected": False}
    init_vars = points[0][1]
    if init_vars == 0:
        return {"detected": False}
    high_thresh = int(init_vars * 0.80)
    low_thresh = int(init_vars * 0.20)
    onset_cost: Optional[int] = None
    collapse_cost: Optional[int] = None
    min_vars = init_vars
    for cost, v, _c, _l, _b, _np, _lbl in points:
        if v < min_vars:
            min_vars = v
        if onset_cost is None and v <= high_thresh:
            onset_cost = cost
        if onset_cost is not None and collapse_cost is None and v <= low_thresh:
            collapse_cost = cost
    end_cost = points[-1][0]
    if onset_cost is None:
        return {
            "detected": False,
            "init_vars": init_vars,
            "min_vars": min_vars,
            "total_cost": end_cost,
        }
    end_collapse = collapse_cost if collapse_cost is not None else end_cost
    return {
        "detected": True,
        "init_vars": init_vars,
        "min_vars": min_vars,
        "onset_cost": onset_cost,
        "collapse_cost": end_collapse,
        "cliff_width_cost": max(0, end_collapse - onset_cost),
        "total_cost": end_cost,
    }


def print_single_report(trace: Dict[str, Any], max_clock_rows: int = 12) -> None:
    hdr = trace["header"]
    ftr = trace["footer"] or {}
    cfg = hdr.get("config", {})
    init = hdr.get("init", {})
    if "total_work" not in ftr:
        print("INCOMPLETE trace. Run totals and ratios are unavailable.")
        return
    total_work = ftr["total_work"]
    host = ftr.get("host_telemetry", {})

    init_atot, init_a2, init_p = density_metrics(
        int(init.get("vars", 0)), int(init.get("clauses", 0)), int(init.get("bins", 0))
    )

    print(f"=== Blackboard-SAT Observatory Report ({trace['path']}) ===")
    print(
        f"Schema: {hdr.get('schema_version')} | Accounting: {hdr.get('accounting_version')} | "
        f"Solver: {hdr.get('solver_version')} | Level: {hdr.get('obs_level')}"
    )
    print(
        f"Formula Hash: {hdr.get('formula_hash')} | Seed: {hdr.get('seed')} | "
        f"Init: vars={init.get('vars')} clauses={init.get('clauses')} lits={init.get('lits')} bins={init.get('bins')} "
        f"(a_tot={init_atot:.3f}, a_2={init_a2:.3f}, p={init_p:.2f})"
    )
    print(
        f"Config: split={cfg.get('split')} ladder={cfg.get('ladder')} "
        f"leaf_limit={cfg.get('leaf_limit')} threads={cfg.get('threads')}"
    )
    print(
        f"Verdict: {ftr.get('verdict', 'incomplete').upper()} | "
        f"Nodes: {ftr.get('nodes', 0)} | Splits: {ftr.get('splits', 0)} | "
        f"Space Closed: {ftr.get('space_closed', 0.0):.6f}"
    )

    print("\n--- Machine-Independent Work Models ---")
    for model in ("Uniform", "MemCost", "BusTraffic"):
        print(f"  {model:<12}: {eval_cost(total_work, model):>14,}")
    print(
        "  Raw counters: "
        + ", ".join(f"{k}={int(total_work.get(k, 0)):,}" for k in (*WORK_KEYS, "cl_v") if k in total_work)
    )

    if host:
        peak_kb = float(host.get("peak_live_bytes", 0)) / 1024.0
        print("\n--- Host Telemetry (Non-Deterministic / Machine-Specific) ---")
        print(
            f"  wall_ms={float(host.get('wall_ms', 0.0)):.3f}ms | "
            f"peak_live={peak_kb:.1f}KB | peak_os_threads={host.get('peak_os_threads', 1)}"
        )

    pass_rows = summarize_passes(trace["events"])
    if pass_rows:
        tot_pass_cost = sum(r["cost"] for r in pass_rows) or 1
        run_cost = eval_cost(total_work, "MemCost")
        print("\n--- Per-Pass Expenditure vs. Mathematical Yield ---")
        print(
            f"{'Pass':<18} {'Calls':>6} {'Cost':>12} {'%Pass':>6} {'%Run':>6} "
            f"{'LitsElim':>9} {'LitYield':>9} {'PermDed':>8} {'RetRate':>8}"
        )
        for r in pass_rows:
            pct = 100.0 * r["cost"] / tot_pass_cost
            run_share = f"{100 * r['cost'] / run_cost:5.1f}%" if run_cost else "n/a"
            ret_s = f"{r['retention']:.3f}" if r["retention"] is not None else "n/a"
            print(
                f"{r['pass']:<18} {r['calls']:>6} {r['cost']:>12,} {pct:>5.1f}% {run_share:>6} "
                f"{r['lits_elim']:>9,} {r['lit_yield']:>9.4f} {r['perm_deductions']:>8,} {ret_s:>8}"
            )

    if hdr.get("accounting_version") not in JOURNAL_VERSIONS:
        print("Legacy worker-local clocks cannot establish a run-wide collapse window.")
        return
    points = extract_clock_series(trace)
    cliff = characterize_cliff(points)
    print("\n--- Mathematical Clock (Active Vars & Effective (2+p)-SAT Densities vs. MemCost) ---")
    if cliff.get("detected"):
        print(
            f"  Collapse window (80% -> 20% vars): onset={cliff['onset_cost']:,} cost, "
            f"collapse={cliff['collapse_cost']:,} cost, width={cliff['cliff_width_cost']:,} cost "
            f"(init={cliff['init_vars']} -> min={cliff['min_vars']} vars)"
        )
    else:
        print(
            f"  No 80%->20% collapse window observed (init={init.get('vars', 0)}, "
            f"min={cliff.get('min_vars', init.get('vars', 0))}, total_cost={points[-1][0]:,})"
        )

    if len(points) <= max_clock_rows:
        sample = points
    else:
        idxs = [
            round(i * (len(points) - 1) / (max_clock_rows - 1))
            for i in range(max_clock_rows)
        ]
        sample = [points[i] for i in dict.fromkeys(idxs)]
    print(
        f"  {'CumCost':>12} {'Vars':>6} {'Lits':>8} {'Bins':>6} "
        f"{'a_tot':>6} {'a_2':>6} {'p':>5}  {'Node':<12} {'Event'}"
    )
    for cost, v, c, l, b, np, lbl in sample:
        a_tot, a_2, p_long = density_metrics(v, c, b)
        print(
            f"  {cost:>12,} {v:>6,} {l:>8,} {b:>6,} "
            f"{a_tot:>6.2f} {a_2:>6.2f} {p_long:>5.2f}  {np:<12} {lbl}"
        )

    regimes = summarize_density_regimes(trace["events"])
    if regimes["split"] or regimes["refuted"]:
        print("\n--- Effective (2+p)-SAT Regime Summary (Split vs. Pre-Collapse Refuted) ---")
        print(
            f"  {'Group':<24} {'Count':>6} {'Mean a_tot':>10} {'Mean a_2':>9} "
            f"{'Med a_2':>8} {'Max a_2':>8} {'Mean p':>7}"
        )
        for label, rows in (
            ("Nodes that split", regimes["split"]),
            ("Refuted (pre-collapse)", regimes["refuted"]),
        ):
            if not rows:
                continue
            n_r = len(rows)
            a_tots = [x[0] for x in rows]
            a_2s = sorted(x[1] for x in rows)
            ps = [x[2] for x in rows]
            print(
                f"  {label:<24} {n_r:>6} {sum(a_tots)/n_r:>10.3f} {sum(a_2s)/n_r:>9.3f} "
                f"{a_2s[n_r//2]:>8.3f} {a_2s[-1]:>8.3f} {sum(ps)/n_r:>7.2f}"
            )


def print_comparison(trace_a: Dict[str, Any], trace_b: Dict[str, Any]) -> None:
    ha, fa = trace_a["header"], trace_a["footer"] or {}
    hb, fb = trace_b["header"], trace_b["footer"] or {}
    if "total_work" not in fa or "total_work" not in fb:
        print("INCOMPLETE trace. Comparison suppressed.")
        return
    wa, wb = fa["total_work"], fb["total_work"]
    same_formula = ha.get("formula_hash") == hb.get("formula_hash")

    print("=== Blackboard-SAT Observatory Side-by-Side Comparison ===")
    print(f"  Trace A: {trace_a['path']} (split={ha.get('config', {}).get('split')}, ladder={ha.get('config', {}).get('ladder')})")
    print(f"  Trace B: {trace_b['path']} (split={hb.get('config', {}).get('split')}, ladder={hb.get('config', {}).get('ladder')})")
    print(
        f"  Formula Hash Match: {'YES' if same_formula else 'NO'} "
        f"(A={ha.get('formula_hash')}, B={hb.get('formula_hash')})"
    )
    print(
        f"  Verdict: A={fa.get('verdict', 'n/a').upper()} vs B={fb.get('verdict', 'n/a').upper()}"
    )

    if (not same_formula or not ha.get("formula_hash")
            or fa.get("verdict") not in ("sat", "unsat")
            or fa.get("verdict") != fb.get("verdict")
            or not ha.get("accounting_version")
            or ha.get("accounting_version") != hb.get("accounting_version")
            or ha.get("schema_version") != hb.get("schema_version")):
        print("Ratios suppressed for incomplete or incompatible runs.")
        return

    print(f"\n{'Metric':<22} {'Trace A':>14} {'Trace B':>14} {'B / A':>10}")
    def row(label: str, a_val: float, b_val: float, is_int: bool = True) -> None:
        ratio = f"{(b_val / a_val):.3f}x" if a_val > 0 else "n/a"
        if is_int:
            print(f"{label:<22} {int(a_val):>14,} {int(b_val):>14,} {ratio:>10}")
        else:
            print(f"{label:<22} {a_val:>14.2f} {b_val:>14.2f} {ratio:>10}")

    row("Nodes", fa.get("nodes", 0), fb.get("nodes", 0))
    row("Splits", fa.get("splits", 0), fb.get("splits", 0))
    for model in ("Uniform", "MemCost", "BusTraffic"):
        row(f"Work ({model})", eval_cost(wa, model), eval_cost(wb, model))
    row("Literal reads", wa.get("lit_r", 0), wb.get("lit_r", 0))
    for key, name in (("cl_v", "Legacy visits"), ("cl_s", "Clause scans"), ("cl_j", "Clause jumps"), ("map_p", "Map probes")):
        if key in wa or key in wb:
            row(name, wa.get(key, 0), wb.get(key, 0))
    row("Binary edges", wa.get("bin_e", 0), wb.get("bin_e", 0))
    row("Trail pushes", wa.get("t_push", 0), wb.get("t_push", 0))
    row("Word ops", wa.get("wops", 0), wb.get("wops", 0))

    host_a = fa.get("host_telemetry", {})
    host_b = fb.get("host_telemetry", {})
    if host_a and host_b:
        print("\n--- Host Telemetry (Machine-Specific) ---")
        row("Wall time (ms)", float(host_a.get("wall_ms", 0.0)), float(host_b.get("wall_ms", 0.0)), is_int=False)
        row("Peak live (KB)", float(host_a.get("peak_live_bytes", 0)) / 1024.0, float(host_b.get("peak_live_bytes", 0)) / 1024.0, is_int=False)


def main() -> None:
    parser = argparse.ArgumentParser(
        description="Analyze Blackboard-SAT v36 obs-v1 JSONL observatory traces."
    )
    parser.add_argument("trace", nargs="?", help="Path to a single obs-v1 JSONL trace file.")
    parser.add_argument(
        "--compare",
        nargs=2,
        metavar=("TRACE_A", "TRACE_B"),
        help="Compare two obs-v1 JSONL traces side by side.",
    )
    parser.add_argument(
        "--clock-rows",
        type=int,
        default=12,
        help="Maximum rows in the mathematical clock trajectory table (default: 12).",
    )
    args = parser.parse_args()

    if args.compare:
        ta = load_trace(args.compare[0])
        tb = load_trace(args.compare[1])
        print_comparison(ta, tb)
        return

    if not args.trace:
        parser.error("Provide a trace JSONL path or --compare TRACE_A TRACE_B.")

    t = load_trace(args.trace)
    print_single_report(t, max_clock_rows=max(2, args.clock_rows))


if __name__ == "__main__":
    main()
