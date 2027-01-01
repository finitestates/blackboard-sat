"""Combine complete reversible_bench CSV runs into one row per formula."""

import csv
import sys
from collections import defaultdict
from statistics import median

ENGINES = ("Rfs", "Dfs", "Bve")


def summarize(paths):
    samples = defaultdict(list)
    for path in paths:
        seen = set()
        with open(path, newline="") as file:
            for row in csv.DictReader(file):
                key = row["family"], row["vars"], row["id"]
                sample = key, row["engine"], int(row["round"])
                if sample in seen or row["engine"] not in ENGINES:
                    raise ValueError(f"Duplicate or unknown sample in {path}: {sample}")
                seen.add(sample)
                samples[key].append(row)
        if len(seen) != 79 * len(ENGINES) * 9:
            raise ValueError(f"Incomplete benchmark run: {path}")

    expected = [i for i in range(1, 10) for _ in paths]
    for key, rows in samples.items():
        verdicts = {r["sat"] for r in rows}
        if len(verdicts) != 1:
            raise ValueError(f"Inconsistent verdicts for {key}")
        result = dict(zip(("family", "vars", "id"), key))
        result["sat"] = verdicts.pop()
        for engine in ENGINES:
            group = [r for r in rows if r["engine"] == engine]
            rounds = sorted(int(r["round"]) for r in group)
            if rounds != expected:
                raise ValueError(f"Incomplete rounds for {key} / {engine}")
            for metric in ("ns", "peak_bytes", "allocations"):
                result[f"{engine.lower()}_{metric}"] = median(int(r[metric]) for r in group)
            if engine == "Rfs":
                ticks = {r["rfs_ticks"] for r in group}
                if len(ticks) != 1:
                    raise ValueError(f"Non-deterministic RFS work for {key}")
                result["rfs_ticks"] = ticks.pop()
            elif "decisions" in group[0]:
                for name in ("decisions", "propagations", "backtracks", "clause_visits", "lit_inspections"):
                    values = {int(r[name]) for r in group}
                    if len(values) != 1:
                        raise ValueError(f"Inconsistent {name} for {key} / {engine}")
                    result[f"{engine.lower()}_{name}"] = values.pop()
        yield result


if __name__ == "__main__":
    rows = list(summarize(sys.argv[1:]))
    if not rows:
        sys.exit("Usage: python3 scripts/summarize_reversible.py RUN.csv [RUN.csv ...]")
    writer = csv.DictWriter(sys.stdout, fieldnames=rows[0], lineterminator="\n")
    writer.writeheader()
    writer.writerows(rows)
