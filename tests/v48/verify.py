"""Fuel-v2 ownership, cutoff and cross-process replay checks. No v1 execution path."""
import json
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
OLD = ROOT.parent / "v46"
BINARY = Path(sys.argv[1]).resolve()


def run(script, directory=None, errors=False):
    output = subprocess.check_output(
        [BINARY, "--pilot-solo", "--json", OLD / "u.cnf"],
        input=script, text=True, cwd=directory, timeout=30,
    )
    events = [json.loads(line) for line in output.splitlines()]
    for r in events:
        if not errors:
            assert r["event"] != "error", r
        if r["event"] == "audit_work":
            assert r["consistent"], r
        if r["event"] in ("eval_seq", "resume"):
            assert r["accounting_version"] == "fuel-v2", r
            ticks = r["solver_cost"] + r["selector_cost"]
            assert ticks == r["total_work"]["ticks"] == r["logical_cost"] == r["total_cost"], r
            assert r["physical_total_cost"] == ticks + r["replay_cost"], r
            assert "array-reduction" not in r["policy_profile"]["costs"], r
    return events


def event(rows, kind="eval_seq"):
    found = [r for r in rows if r["event"] == kind]
    assert len(found) == 1, (kind, found)
    return found[0]


def owners():
    definitions = ("fn f(x) = x+1\nfn tail(x,a) = x == 0 ? a : tail(x-1,a+1)\n"
                   "set-fuel 200 5\n")
    cases = [
        ("set table.t[f(0)] = +/[1..10](f(_))", "set", 6),
        ("set scratch[10] = f(1)", "set", 2),
        ("set table.t[10] = f(1)", "set", 2),
        ("if f(1) == +/[1..10](f(_)) then noop", "arithmetic", 8),
        ("while +/[1..10](f(_)) == 2 do noop", "arithmetic", 6),
        ("probe { int x = +/[1..10](f(_)) }", "integer", 6),
        ("int x = tail(20,0)", "integer", 20),
        ("int x = +/[1..10](+/[1..10](_))", "integer", 4),
    ]
    for command, owner, ticks in cases:
        rows = run(f"{definitions}eval-seq {command}\naudit-work\n")
        result = event(rows)
        event(rows, "audit_work")
        assert result["stop_reason"] == "compute_fuel", result
        profile = result["policy_profile"]
        assert profile["costs"][owner]["cost"] == ticks, result
        assert profile["costs"][owner]["calls"] == 1, result
        wrapper = 21 if command.startswith("probe") else 0
        assert result["logical_cost"] == ticks + wrapper, result
        assert profile["registers"]["search"] == {}, result


def replay():
    program = "fn f(x) = x+1\neval-seq set search.x = +/[1..10](f(_)) ; solve-leaf\n"
    full = event(run(program))
    assert full["logical_cost"] == 85
    with tempfile.TemporaryDirectory() as directory:
        save = "checkpoint c\nsave-checkpoint c saved.cp\n"
        resume = "set-fuel default\nfn f(x) = 99\nresume c 100000\naudit-work\n"
        memory = run("set-fuel 200 5\n" + program + save + resume, directory)
        partial = event(memory)
        assert partial["logical_cost"] == 6
        assert partial["policy_profile"]["registers"]["search"] == {}
        disk = run("load-checkpoint c saved.cp\n" + resume, directory)
        for log in (memory, disk):
            resumed = event(log, "resume")
            event(log, "audit_work")
            for key in ("logical_cost", "total_work", "solver_cost", "selector_cost",
                        "verdict", "complete", "policy_profile"):
                assert resumed[key] == full[key], (key, resumed, full)
            assert resumed["replay_cost"] == 6 and resumed["physical_total_cost"] == 91


def legacy():
    for path in (OLD / "legacy.cp", ROOT / "v47.cp"):
        with tempfile.TemporaryDirectory() as directory:
            (Path(directory) / "old.cp").write_bytes(path.read_bytes())
            rows = run("load-checkpoint c old.cp\neval-seq set search.ok = 1\n",
                       directory, errors=True)
            msg = event(rows, "error")["message"]
            assert "fuel-v1" in msg and "fuel-v2" in msg, msg
            assert event(rows)["policy_profile"]["registers"]["search"] == {"ok": 1}


if __name__ == "__main__":
    subprocess.run([sys.executable, OLD / "billing_boundaries.py", BINARY],
                   check=True, stdout=subprocess.DEVNULL, timeout=60)
    owners()
    replay()
    legacy()
