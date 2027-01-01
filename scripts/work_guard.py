"""Deterministic fuel-v2 cutoff-boundary and replay-conservation gates. Wall time never gates CI."""
import argparse
import itertools
import json
import subprocess
import tempfile


def run(binary, clauses, commands):
    with tempfile.NamedTemporaryFile("w") as f:
        n = max(abs(v) for c in clauses for v in c)
        f.write(
            f"p cnf {n} {len(clauses)}\n"
            + "".join(" ".join(map(str, c)) + " 0\n" for c in clauses)
        )
        f.flush()
        lines = subprocess.check_output(
            [binary, "--pilot-solo", "--json", f.name],
            input=commands + "\naudit-work\nquit\n",
            text=True,
            timeout=60,
        )
    events = list(map(json.loads, lines.splitlines()))
    assert not any(e["event"] == "error" for e in events), str(events)[-600:]
    audit = next(e for e in events if e["event"] == "audit_work")
    assert audit["consistent"], audit
    assert audit["accounting_version"] == "fuel-v2", audit
    return next(e for e in events if e["event"] in ("eval_seq", "resume"))


def run_all(binary, clauses, commands):
    with tempfile.NamedTemporaryFile("w") as f:
        n = max(abs(v) for c in clauses for v in c)
        f.write(
            f"p cnf {n} {len(clauses)}\n"
            + "".join(" ".join(map(str, c)) + " 0\n" for c in clauses)
        )
        f.flush()
        lines = subprocess.check_output(
            [binary, "--pilot-solo", "--json", f.name],
            input=commands + "\naudit-work\nquit\n",
            text=True,
            timeout=60,
        )
    events = list(map(json.loads, lines.splitlines()))
    assert not any(e["event"] == "error" for e in events), str(events)[-600:]
    audit = next(e for e in events if e["event"] == "audit_work")
    assert audit["consistent"], audit
    assert audit["accounting_version"] == "fuel-v2", audit
    return events


def cases():
    chain = [[1]] + [[-v, v + 1] for v in range(1, 20)]
    pairs = [[1, 2], [3, 4]]
    cube = list(itertools.product(*[(v, -v) for v in range(1, 7)]))
    yield "pass", chain, "eval-seq pass t0"
    yield "leaf", cube, "eval-seq solve-leaf"
    yield "sat", pairs, "eval-seq solve-leaf"
    yield "factor", pairs, "macro leaf = solve-leaf\neval-seq factor recurse leaf"
    yield (
        "hook",
        cube,
        "macro leaf = solve-leaf\nmacro h = set search.x = last_child_nodes\neval-seq split 1 recurse leaf after h",
    )
    yield "sum", pairs, "eval-seq int a = sum(t,0,1023) ; solve-leaf"
    yield "decay", pairs, "eval-seq set table.t[1023] = 10 ; decay table.t 1/2 ; solve-leaf"


def check_interrupted_work(binary):
    definitions = "fn f(x) = x+1\nset-fuel 200 5\n"
    for owner, command, ticks in [
        ("integer", "int x = +/[1..10](f(_))", 6),
        ("set", "set search.x = +/[1..10](f(_))", 6),
        ("arithmetic", "if f(1) == +/[1..10](f(_)) then noop", 8),
    ]:
        for cap in (ticks - 1, ticks, ticks + 1):
            row = run(binary, [[1, 2]], definitions + f"cutoff-cost {cap}\neval-seq {command}")
            assert row["stop_reason"] == ("total_cutoff" if ticks > cap else "compute_fuel"), row
            assert row["total_work"]["ticks"] == row["logical_cost"] == ticks, row
            assert row["policy_profile"]["costs"][owner]["cost"] == ticks, row
        print(json.dumps(dict(case="interrupted_" + owner, ticks=ticks)))


def check_replay_conservation(binary):
    pairs = [[1, 2], [3, 4]]
    cmd = "eval-seq int a = sum(t,0,1023) ; solve-leaf"
    events = run_all(
        binary,
        pairs,
        f"{cmd}\ncutoff-cost 50\n{cmd}\ncheckpoint c\nresume c 100000",
    )
    evals = [e for e in events if e["event"] == "eval_seq"]
    full, cut = evals[0], evals[1]
    resumed = next(e for e in events if e["event"] == "resume")
    # The 26th table read + addition crosses 50. Preserve that atomic
    # overshoot without charging the interrupted prefix a second time.
    assert cut["total_cost"] == 52 and cut["stop_reason"] == "total_cutoff", cut
    assert full["total_cost"] == 2079 and resumed["physical_total_cost"] == 2131
    assert full["complete"] and not cut["complete"] and resumed["complete"]
    assert resumed["total_work"] == full["total_work"] == {"ticks": full["total_cost"]}
    assert resumed["logical_cost"] == full["total_cost"]
    assert resumed["replay_cost"] == cut["total_cost"]
    assert resumed["physical_total_cost"] == full["total_cost"] + cut["total_cost"]
    print(
        json.dumps(
            dict(
                case="replay_conservation",
                logical_cost=resumed["logical_cost"],
                replay_cost=resumed["replay_cost"],
                physical_total_cost=resumed["physical_total_cost"],
            )
        )
    )


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("binary")
    args = ap.parse_args()

    pure_horn = [[-1, -2, 3], [-2, 1], [-3, 2], [-1, 2]]
    ren_horn = [[1, 2, 3], [1, -2, -3], [-1, 2, -3], [1, 2, -3]]
    struct_small = [
        [1, 2, -3],
        [1, -2, 3],
        [-1, 2, 3],
        [-1, -2, -3],
        [-1, -4],
        [-2, -4],
        [4, 5, 6],
        [5, 6, 7],
        [6, 7, 8],
        [7, 8, 4],
    ]
    fixtures = list(cases()) + [
        (
            "normalize",
            [[1], [-1, 2]],
            "macro step = fixpoint compact ; if m2 > 0 then compact plain\neval-seq normalize step ; solve-leaf",
        ),
        ("pass-horn", ren_horn, "eval-seq pass horn"),
        ("solve-horn", pure_horn, "eval-seq solve-horn"),
        ("sel-cut", struct_small, "eval-seq if has @top-cut-var then solve-leaf else solve-leaf"),
        ("sel-bva", struct_small, "eval-seq if has @top-bva then solve-leaf else solve-leaf"),
        ("sel-eo", struct_small, "eval-seq if has @smallest-eo then solve-leaf else solve-leaf"),
    ]

    for name, cs, cmd in fixtures:
        full = run(args.binary, cs, cmd)
        c = full["total_cost"]
        assert full["complete"], (name, full)
        assert full["accounting_version"] == "fuel-v2", (name, full)
        assert full["total_work"] == {"ticks": c}, (name, full)
        print(json.dumps(dict(case=name, verdict=full["verdict"], ticks=c)))
        for limit in (1, 5, 10, 50, c - 1, c, c + 1):
            if limit < 0:
                continue
            row = run(args.binary, cs, f"cutoff-cost {limit}\n{cmd}")
            assert row["total_work"] == {"ticks": row["total_cost"]}, (name, limit, row)
            assert row["complete"] == (c <= limit), (
                name,
                c,
                limit,
                row["verdict"],
                row["total_cost"],
            )
            assert not row["complete"] or row["total_cost"] <= limit

    check_interrupted_work(args.binary)
    check_replay_conservation(args.binary)


if __name__ == "__main__":
    main()
