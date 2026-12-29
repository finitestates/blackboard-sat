#!/usr/bin/env python3
"""Compare native root dispatch and recursive Pilot leaf thresholds on small CNFs."""
import argparse
import json
from pathlib import Path
import random
import tempfile
import statistics
import subprocess

HERE = Path(__file__).resolve().parent
POLICIES = [s for s in (HERE / "adaptive-leaf.pilot").read_text().splitlines()
            if s.startswith("macro ")] + [
    f"macro k{k} = pass t0 ; if n <= {k} then solve-leaf else split @top-var recurse k{k}"
    for k in (14, 22)
]
MODES = {
    "native": ["set-root-leaf off", "auto"],
    "root": ["set-root-leaf on", "auto"],
    "fixed14": ["eval-seq k14"],
    "fixed22": ["eval-seq k22"],
    "adaptive": ["eval-seq adaptive"],
}


def bench(binary, path, repeats):
    # Hold the native limit constant across both root modes. The recursive
    # policies make their own leaf decisions and never delegate to native RFS.
    order = []
    for i in range(repeats + 1):
        keys = list(MODES)
        offset = i % len(keys)
        order.extend(keys[offset:] + keys[:offset])
    lines = POLICIES + [line for mode in order for line in MODES[mode]]
    proc = subprocess.run([binary, "--pilot", "--json", "--leaf-limit", "22", path],
                          input="\n".join(lines + ["quit", ""]), text=True,
                          capture_output=True, check=True, timeout=120)
    events = [json.loads(line) for line in proc.stdout.splitlines()]
    for ev in events:
        if ev["event"] == "error":
            raise ValueError(f"{path}: {ev['message']}")
    rows = [ev for ev in events if ev["event"] in ("autopilot", "eval_seq")]
    if len(rows) != len(order) or len({ev["verdict"] for ev in rows}) != 1 or rows[0]["verdict"] not in ("SAT", "UNSAT"):
        raise ValueError(f"{path}: missing or inconsistent verdicts")
    samples = list(zip(order, rows))[len(MODES):]
    report = {"path": str(path), "verdict": rows[0]["verdict"], "modes": {}}
    for name in MODES:
        group = [e for key, e in samples if key == name]
        if any(e.get("native_calls", 0) for e in group):
            raise ValueError(f"{path}: unexpected native handoff")
        report["modes"][name] = {
            "ms": statistics.median(e["wall_ms"] for e in group),
            "ticks": statistics.median(e["cache_ticks"] for e in group),
            "leaf": group[0]["leaf"],
        }
    return report


def random_suite(binary, repeats):
    """Use a Python truth table to independently check every generated formula."""
    with tempfile.TemporaryDirectory() as tmp:
        for n in range(12, 23, 2):
            mask = (1 << (1 << n)) - 1
            bits = {i: mask // ((1 << (1 << (i-1))) + 1) for i in range(1, n+1)}
            bits.update({-i: mask ^ value for i, value in bits.items()})
            for seed in range(12):
                rng = random.Random(seed)
                clauses = [[v * rng.choice([-1, 1]) for v in rng.sample(range(1, n+1), 3)]
                           for _ in range(round(4.3 * n))]
                valid = mask
                for a, b, c in clauses:
                    valid &= bits[a] | bits[b] | bits[c]
                path = Path(tmp) / f"random-{n}-{seed}.cnf"
                body = "".join(f"{a} {b} {c} 0\n" for a, b, c in clauses)
                path.write_text(f"p cnf {n} {len(clauses)}\n" + body)
                result = bench(binary, path, repeats)
                if result["verdict"] != ("SAT" if valid else "UNSAT"):
                    raise ValueError(f"Truth table mismatch on {path.name}")
                result.update(path=path.name, variables=n, seed=seed)
                yield result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs", nargs="*", type=Path)
    parser.add_argument("--binary", type=Path, default=HERE.parent / "target/release/blackboard_sat")
    parser.add_argument("--repeats", type=int, default=5)
    parser.add_argument("--random-suite", action="store_true",
                        help="Also run 72 seeded random 3-SAT cases with truth-table verification")
    args = parser.parse_args()
    if not args.inputs and not args.random_suite:
        parser.error("Specify input files or --random-suite")
    if args.repeats < 1:
        parser.error("repeats must be positive")
    if args.random_suite:
        for result in random_suite(args.binary.resolve(), args.repeats):
            print(json.dumps(result), flush=True)
    for path in args.inputs:
        print(json.dumps(bench(args.binary.resolve(), path, args.repeats)), flush=True)


if __name__ == "__main__":
    main()
