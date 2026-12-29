"""Run isolated Pilot policy comparisons over DIMACS inputs."""
import argparse
import json
import math
from pathlib import Path
import subprocess

from eval_collection import DEFAULT_BINARY


def geomean(values):
    return math.exp(math.fsum(map(math.log, values)) / len(values)) if values else None


def summarize(cases, names, penalty_cost):
    summary = {}
    for i, name in enumerate(names):
        stats = dict(sat=0, unsat=0, cutoff=0, incomplete=0, wins=0, ties=0, losses=0)
        paired, nodes, common, common_nodes = [], [], [], []
        score = 0
        for case in cases:
            rows = case["rows"]
            base, row = rows[0], rows[i]
            status = row["verdict"].lower()
            stats[status if status in ("sat", "unsat", "cutoff") else "incomplete"] += 1
            if status not in ("sat", "unsat"):
                score += penalty_cost or 0
                continue
            cost = row["total_cost"]
            score += cost
            if base["verdict"] not in ("SAT", "UNSAT"):
                continue
            baseline = base["total_cost"]
            stats["wins" if cost < baseline else "losses" if cost > baseline else "ties"] += 1
            if cost and baseline:
                paired.append(cost / baseline)
            if row["nodes"] and base["nodes"]:
                nodes.append(row["nodes"] / base["nodes"])
            if case["complete_agreement"]:
                if all(r["total_cost"] for r in rows):
                    common.append(cost / baseline)
                if all(r["nodes"] for r in rows):
                    common_nodes.append(row["nodes"] / base["nodes"])
        stats.update(pairs=len(paired), geomean_ratio=geomean(paired),
                     node_pairs=len(nodes), geomean_node_ratio=geomean(nodes),
                     common_pairs=len(common), common_geomean_ratio=geomean(common),
                     common_node_pairs=len(common_nodes),
                     common_geomean_node_ratio=geomean(common_nodes))
        if penalty_cost is not None:
            stats["penalized_mean_cost"] = score / len(cases)
        summary[name] = stats
    return summary


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs", nargs="+", type=Path)
    parser.add_argument("--binary", default=DEFAULT_BINARY)
    parser.add_argument("--macro", action="append", default=[])
    parser.add_argument("--policies", required=True)
    parser.add_argument("--cutoff-cost", "--cutoff-total", dest="cutoff_total", type=int)
    parser.add_argument("--penalty", type=int, metavar="K",
                        help="score undecided cases at K times --cutoff-total")
    args = parser.parse_args()
    penalty_cost = None
    if args.penalty is not None:
        if args.penalty < 1 or args.cutoff_total is None:
            parser.error("--penalty needs a positive multiplier and --cutoff-total")
        penalty_cost = args.penalty * args.cutoff_total
    names = args.policies.split()
    if len(names) < 2 or len(set(names)) != len(names):
        parser.error("supply two or more distinct policies")
    if any(len(x.splitlines(keepends=True)) != 1 or '\n' in x or '\r' in x
           for x in args.macro + [args.policies]):
        parser.error("use one line per definition")
    commands = ["macro " + x for x in args.macro]
    if args.cutoff_total is not None:
        if args.cutoff_total <= 0:
            parser.error("expected a positive cutoff")
        commands.append(f"cutoff-cost {args.cutoff_total}")
    commands.extend(["compare-policy " + args.policies, "quit", ""])
    files = sorted({f for p in args.inputs for f in
                    (p.rglob("*.cnf") if p.is_dir() else [p]) if not f.is_dir()})
    if not files:
        parser.error("no inputs")
    results = []
    failed = False
    for path in files:
        proc = subprocess.run([args.binary, "--pilot-solo", "--json", path],
                              input="\n".join(commands), text=True, capture_output=True)
        events = [json.loads(line) for line in proc.stdout.splitlines()]
        errors = [e for e in events if e["event"] == "error"]
        matches = [e for e in events if e["event"] == "compare_policy"]
        if proc.returncode or errors or len(matches) != 1:
            parser.error(f"{path} {errors or proc.stderr or 'missing comparison'}")
        result = matches[0]
        results.append(dict(result, path=str(path)))
        failed |= result["agreement"] is False
        rows = result["rows"]
        if [r["policy"] for r in rows] != names:
            parser.error(f"{path} unexpected policy order")
        for row in rows:
            failed |= row["verified"] is False or not row["audit"]["consistent"]
    summary = summarize(results, names, penalty_cost)
    print(json.dumps(dict(summary=summary, cases=results, penalty_cost=penalty_cost,
                          complete_agreement=all(c["complete_agreement"] for c in results))))
    return int(failed)


if __name__ == "__main__":
    raise SystemExit(main())
