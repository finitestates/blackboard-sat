"""Run isolated Pilot policy comparisons over DIMACS inputs."""
import argparse
import json
import math
from pathlib import Path
import subprocess

from eval_collection import DEFAULT_BINARY


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs", nargs="+", type=Path)
    parser.add_argument("--binary", default=DEFAULT_BINARY)
    parser.add_argument("--macro", action="append", default=[])
    parser.add_argument("--policies", required=True)
    parser.add_argument("--cutoff-total", type=int)
    args = parser.parse_args()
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
        commands.append(f"cutoff-total {args.cutoff_total}")
    commands.extend(["compare-policy " + args.policies, "quit", ""])
    files = sorted({f for p in args.inputs for f in
                    (p.rglob("*.cnf") if p.is_dir() else [p]) if not f.is_dir()})
    if not files:
        parser.error("no inputs")
    results = []
    ratios = {name: [] for name in names}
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
            if row["ratio"] is not None and row["total_ticks"] > 0:
                ratios[row["policy"]].append(row["total_ticks"] / rows[0]["total_ticks"])
    summary = {name: dict(pairs=len(xs), geomean_ratio=(
        math.exp(math.fsum(map(math.log, xs)) / len(xs)) if xs else None))
        for name, xs in ratios.items()}
    print(json.dumps(dict(summary=summary, cases=results)))
    return int(failed)


if __name__ == "__main__":
    raise SystemExit(main())
