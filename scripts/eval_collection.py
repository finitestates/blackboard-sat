#!/usr/bin/env python3
"""Compare one Pilot eval-seq policy with autopilot on CNFs or recorded nodes."""
import argparse
import json
import math
import subprocess
import sys
from collections import Counter
from pathlib import Path

ACCOUNTING_VERSION = "fuel-v2"
DEFAULT_BINARY = Path(__file__).resolve().parents[1] / "target/release/blackboard_sat"


def cases(args):
    for path in args.inputs:
        if path.is_dir():
            for cnf in sorted(path.rglob("*.cnf")):
                if cnf.is_file():
                    yield {"cnf": str(cnf.resolve())}
        else:
            yield {"cnf": str(path.resolve())}
    for cnf, trace in args.replay:
        seen = set()
        with trace.open(encoding="utf-8") as stream:
            for line in stream:
                if not line.strip():
                    continue
                event = json.loads(line)
                if (event.get("type") == "node_enter" and event["depth"] == args.depth
                        and event["node_path"] not in seen):
                    seen.add(event["node_path"])
                    yield {"cnf": str(cnf.resolve()), "trace": str(trace.resolve()),
                           "node": event["node_path"], "expected_hash": event["formula_hash"]}
        if not seen:
            raise ValueError(f"{trace} has no nodes at depth {args.depth}")


def preserves_problem(policy):
    # A matching verdict for one restricted slice is insufficient evidence.
    for step in policy.split(";"):
        words = step.split()
        if not words:
            continue
        op = words[0].lower()
        if op in ("assume", "subst"):
            return False
        if op in ("add-clause", "del-clause") and words[1:2] != ["--rup"]:
            return False
    return True


def score(args, case):
    cmd = [args.binary, "--pilot", "--json", "--profile", args.profile,
           "--fl-metric", args.fl_metric]
    if "trace" in case:
        cmd += ["--strict-replay", "--replay", case["cnf"], case["trace"],
                "--at-node", case["node"]]
    else:
        cmd.append(case["cnf"])
    # One fresh session per sample. Measure the reference before setting a budget.
    definitions = "".join(f"macro {body}\n" for body in args.macro)
    commands = definitions + f"auto\ncutoff {args.cutoff}\neval-seq {args.policy}\nquit\n"
    proc = subprocess.run(cmd, input=commands, text=True, capture_output=True,
                          timeout=args.timeout)
    if proc.returncode:
        raise ValueError(proc.stderr.strip() or f"Pilot exited with {proc.returncode}")
    events = [json.loads(line) for line in proc.stdout.splitlines()]
    by_name = {ev["event"]: ev for ev in events}
    if "error" in by_name:
        raise ValueError(by_name["error"]["message"])
    if "trace" in case:
        replay = by_name["replay_ok"]
        if (not replay["fully_verified"] or replay["hash"] != case["expected_hash"]
                or replay["node_path"] != case["node"]):
            raise ValueError("Replay evidence differs from the requested node")
    base, move = by_name["autopilot"], by_name["eval_seq"]
    if any(row.get("accounting_version") != ACCOUNTING_VERSION for row in (base, move)):
        raise ValueError("Evaluation requires matching fuel-v2 baseline and policy results")
    reason = "compared"
    if not move["complete"] or move["verdict"] == "CUTOFF":
        reason = "cutoff"
    elif move.get("exploratory", not preserves_problem(args.policy)):
        reason = "exploratory"
    elif base["verdict"] not in ("SAT", "UNSAT") or base["verdict"] != move["verdict"]:
        reason = "verdict_mismatch"
    elif base["profile"] != move["profile"]:
        reason = "profile_mismatch"
    elif min(base["solver_cost"], move["total_cost"]) <= 0:
        reason = "zero_cost"
    ratio = move["total_cost"] / base["solver_cost"] if reason == "compared" else None
    return dict(case, status=reason, ratio=ratio, hash=by_name["status"]["hash"],
                baseline=base, policy=move, budget=by_name["cutoff"]["effective_cost"])


def summarize(rows):
    valid = [row for row in rows if row["status"] == "compared"]
    if any(row[side].get("accounting_version") != ACCOUNTING_VERSION
           for row in valid for side in ("baseline", "policy")):
        raise ValueError("Cannot aggregate results with missing or incompatible accounting versions")
    ratios = [row["ratio"] for row in valid]
    wins = sum(r < 1 for r in ratios)
    losses = [row for row in valid if row["ratio"] > 1]
    worst = sorted(losses, key=lambda row: -row["ratio"])[:5]
    return {
        "total": len(rows), "compared": len(valid),
        "counts": dict(Counter(r["status"] for r in rows)),
        "wins": wins, "ties": ratios.count(1), "losses": len(losses),
        "win_rate": wins / len(valid) if valid else None,
        "geomean_ratio": (math.exp(math.fsum(map(math.log, ratios)) / len(valid))
                          if valid else None),
        "worst_regressions": [
            {key: row[key] for key in ("cnf", "trace", "node", "ratio") if key in row}
            for row in worst
        ],
        "compared_selector_cost": sum(row["policy"].get("selector_cost", 0) for row in valid),
        "compared_selector_ns": sum(row["policy"]["selector_ns"] for row in valid),
    }


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("inputs", type=Path, nargs="*", help="CNFs or directories searched recursively")
    ap.add_argument("--binary", type=Path, default=DEFAULT_BINARY)
    ap.add_argument("--replay", action="append", default=[], nargs=2, type=Path,
                    metavar=("CNF", "TRACE"), help="Replay recorded nodes. Repeat for multiple runs.")
    ap.add_argument("--depth", type=int, default=1, help="Replay depth (default 1)")
    ap.add_argument("--macro", action="append", default=[], help="Repeatable NAME = STEPS definition")
    ap.add_argument("--policy", required=True, help="One quoted eval-seq body")
    ap.add_argument("--cutoff", default="off", help="Policy only, e.g. 1.5x or 50000")
    ap.add_argument("--profile", choices=["auto", "full", "in-tree", "low"], default="auto")
    ap.add_argument("--fl-metric", choices=["raw", "effective"], default="raw")
    ap.add_argument("--timeout", type=float, default=120, help="Seconds per session")
    args = ap.parse_args()
    if args.depth < 0 or not math.isfinite(args.timeout) or args.timeout <= 0:
        ap.error("Depth must be nonnegative and timeout must be finite and positive")
    if any(len(s.splitlines()) != 1 or "\n" in s or "\r" in s
           for s in (args.policy, args.cutoff, *args.macro)) or not args.policy.strip(" ;\t"):
        ap.error("Use a single nonempty line for the policy and cutoff")
    args.binary = args.binary.resolve()
    if not args.binary.is_file():
        ap.error(f"Build the solver or provide --binary. Missing {args.binary}")
    try:
        samples = list(cases(args))
    except (OSError, ValueError, KeyError, TypeError, AttributeError) as exc:
        ap.error(f"Cannot enumerate the collection. {exc}")
    if not samples:
        ap.error("No CNFs or replay nodes selected")
    rows = []
    for case in samples:
        try:
            rows.append(score(args, case))
        except (OSError, ValueError, KeyError, TypeError, subprocess.TimeoutExpired) as exc:
            rows.append(dict(case, status="error", error=str(exc), ratio=None))
    summary = summarize(rows)
    json.dump({"accounting_version": ACCOUNTING_VERSION, "macros": args.macro, "policy": args.policy, "cutoff": args.cutoff, "profile": args.profile,
               "fl_metric": args.fl_metric, "summary": summary, "rows": rows},
              sys.stdout, indent=2, allow_nan=False)
    print()
    return int(any(row["status"] in ("error", "verdict_mismatch", "profile_mismatch")
                   for row in rows))


if __name__ == "__main__":
    raise SystemExit(main())
