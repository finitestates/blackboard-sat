"""Run the pinned v46 cases in independent processes and compare logical output."""
import difflib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent


def stable(value):
    if isinstance(value, list):
        return [stable(item) for item in value]
    if isinstance(value, dict):
        return {
            k: stable(v) for k, v in value.items()
            if not k.endswith(("_ns", "_ms", "_us", "_seconds"))
        }
    return value


def run(binary, script, directory):
    cnf = ROOT / ("sat.cnf" if script == "sat" else "u.cnf")
    data = subprocess.check_output(
        [binary, "--pilot-solo", "--json", cnf],
        input=(ROOT / script).read_bytes(), cwd=directory, timeout=30,
    )
    rows = [stable(json.loads(line)) for line in data.splitlines()]
    errors = [r for r in rows if r["event"] == "error"]
    if errors:
        raise AssertionError(errors)
    return json.dumps(rows, indent=2) + "\n"


def expected_v2(script):
    """Apply only the explicit migration deltas to the immutable v46 records."""
    events = json.loads((ROOT / (script + ".json")).read_text())
    for event in events:
        if "accounting_version" in event:
            assert event["accounting_version"] == "fuel-v1"
            event["accounting_version"] = "fuel-v2"
    if script == "interrupted":
        rows = [r for r in events if r["event"] == "eval_seq"]
        assert [r["logical_cost"] for r in rows] == [12, 12, 0, 7]
        changes = [("integer", 6), ("set", 6), ("arithmetic", 15), ("arithmetic", 7)]
        for row, (op, cost) in zip(rows, changes):
            for key in ("total_cost", "logical_cost", "physical_total_cost", "selector_cost"):
                row[key] = cost
            row["total_work"]["ticks"] = cost
            for profile in (row["policy_profile"], row["by_depth"][0]["profile"]):
                profile["billed_policy_cost"] = profile["policy_work"]["ticks"] = cost
                profile["last_operation"] = op
                costs = profile["costs"]
                old = costs.pop("array-reduction")
                costs[op] = dict(old, cost=cost)
                costs["macro:root"].update(calls=1, cost=cost)
    return events


def compare(binary):
    with tempfile.TemporaryDirectory() as directory:
        checkpoint = Path(directory) / "v46.cp"
        for script in ["policy", "resume", "sat", "returns", "interrupted"]:
            observed = run(binary, script, directory)
            expected = json.dumps(expected_v2(script), indent=2) + "\n"
            if json.loads(observed) != json.loads(expected):
                raise AssertionError("".join(difflib.unified_diff(
                    expected.splitlines(True), observed.splitlines(True),
                    fromfile="v46/" + script, tofile="current/" + script,
                )))
            if script == "policy":
                header = checkpoint.read_bytes().splitlines()[:3]
                if header != [b"Pilot-v48-fuel-v2", b"65536", b"262144"]:
                    raise AssertionError(header)
                # The next script loads this save in an independent process.


def replay_boundaries(binary):
    """Check both checkpoint paths around the opening, first return and final return."""
    policy = """set-hook-fuel 120000
set-live-slots 60000
fn plus(x) = x+1
macro child = solve-leaf
macro h(x) = { set search.total = get(search.total)+x ; set table.log[0] = get(search.total) }
macro go = { int k = plus(2) ; split 1 recurse child after h(k) }
"""
    def call(commands, directory):
        output = subprocess.check_output(
            [binary, "--pilot-solo", "--json", ROOT / "u.cnf"],
            input=commands.encode(), cwd=directory, timeout=30,
        )
        return [json.loads(line) for line in output.splitlines()]

    def result(rows):
        final = [r for r in rows if r["event"] in ("eval_seq", "resume")][-1]
        fields = ("verdict", "complete", "logical_cost", "solver_cost", "selector_cost", "total_work")
        return tuple(final[k] for k in fields), [r for r in rows if r["event"] in ("registers", "table")]

    with tempfile.TemporaryDirectory() as directory:
        inspect = "registers\ntable log\n"
        full = result(call(policy + "eval-seq go\n" + inspect, directory))
        changed = "set-hook-fuel 1\nfn plus(x) = 99\nmacro h(x) = noop\n"
        resume = "resume c 1000000\n" + inspect
        for cutoff in [1, 45, 55, 90, 92]:
            commands = policy + f"cutoff-cost {cutoff}\neval-seq go\ncheckpoint c\nsave-checkpoint c test.cp\n"
            memory = call(commands + changed + resume, directory)
            if any(r["event"] == "error" for r in memory):
                raise AssertionError((cutoff,[r for r in memory if r["event"]=="error"]))
            disk = call(changed + "load-checkpoint c test.cp\n" + resume, directory)
            if result(memory) != full or result(disk) != full:
                raise AssertionError((cutoff,full,result(memory),result(disk)))


if __name__ == "__main__":
    path = Path(sys.argv[1]).resolve()
    compare(path)
    replay_boundaries(path)
