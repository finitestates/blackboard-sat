"""Read-only comparison of the four interrupted v46 cases at seven cutoffs."""
import json
from pathlib import Path
import subprocess
import sys

ROOT = Path(__file__).resolve().parent


def observations(binary, cutoff):
    commands = f"cutoff-cost {cutoff}\n" + (ROOT / "interrupted").read_text()
    output = subprocess.check_output(
        [binary, "--pilot-solo", "--json", ROOT / "u.cnf"],
        input=commands, text=True, timeout=10,
    )
    results = []
    for event in map(json.loads, output.splitlines()):
        assert event["event"] != "error", event
        if event["event"] == "eval_seq":
            cost = event["logical_cost"]
            assert cost == event["solver_cost"] + event["selector_cost"]
            assert cost == event["total_work"]["ticks"]
            results.append((cost, event["stop_reason"]))
    return results


if __name__ == "__main__":
    for limit in (5, 6, 7, 11, 12, 13, 30):
        expected = [(cost, "total_cutoff" if cost > limit else "compute_fuel")
                    for cost in (12, 12, 0, 6 if limit == 5 else 7)]
        actual = observations(sys.argv[1], limit)
        assert actual == expected, (limit, expected, actual)
        print(limit, actual)
