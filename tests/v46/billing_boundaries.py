"""Check v48 costs on the historical interruption script around both cutoffs."""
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
            assert event["accounting_version"] == "fuel-v2"
            cost = event["logical_cost"]
            assert cost == event["solver_cost"] + event["selector_cost"]
            assert cost == event["total_work"]["ticks"] == event["total_cost"]
            assert event["policy_profile"]["overshoot_cost"] == max(0, cost - cutoff)
            results.append((cost, event["stop_reason"]))
    return results


def check(binary):
    # Each f(_) costs two ticks. Every domain visit costs one.
    # Five f(1) calls plus five numeric operator dispatches cost 15.
    for limit in (5, 6, 7, 11, 12, 13, 14, 15, 16, 30):
        expected = [(cost, "total_cutoff" if cost > limit else "compute_fuel")
                    for cost in (6, 6, 15, 6 if limit == 5 else 7)]
        actual = observations(binary, limit)
        assert actual == expected, (limit, expected, actual)
        if __name__ == "__main__":
            print(limit, actual)


if __name__ == "__main__":
    check(sys.argv[1])
