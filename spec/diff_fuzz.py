#!/usr/bin/env python3
"""Differential fuzzer: Rocq-extracted native OCaml oracle vs. blackboard_sat GlobalBlackboard."""

import os
import random
import subprocess
import sys


def eval_lit(m: int, l: int) -> bool:
    v = abs(l) - 1
    b = ((m >> v) & 1) == 1
    return b if l > 0 else (not b)


def eval_xor(m: int, lits: list[int], rhs: int) -> bool:
    acc = False
    for l in lits:
        acc ^= eval_lit(m, l)
    return acc == (rhs != 0)


def main():
    num_traces = int(sys.argv[1]) if len(sys.argv) > 1 else 4000
    repo_root = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
    crate_dir = repo_root if os.path.isfile(os.path.join(repo_root, "Cargo.toml")) else os.path.join(repo_root, "blackboard_sat")
    subprocess.run(
        ["cargo", "build", "--release", "--bin", "bb_harness"],
        cwd=crate_dir,
        check=True,
    )
    rust_bin = os.path.join(crate_dir, "target", "release", "bb_harness")
    oracle_bin = "/tmp/bb_oracle"

    oracle = subprocess.Popen(
        [oracle_bin], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True
    )
    rust = subprocess.Popen(
        [rust_bin], stdin=subprocess.PIPE, stdout=subprocess.PIPE, text=True
    )

    rng = random.Random(42)
    nvars = 6
    total_ops = 0
    unsat_agreements = 0
    exact_mask_agreements = 0

    for t in range(num_traces):
        # Half traces: planted SAT model (verify neither oracle nor Rust ever loses planted model)
        # Half traces: unconstrained random operations (stress UNSAT / equivalence / XOR / bin interactions)
        planted = rng.randrange(1 << nvars) if (t % 2 == 0) else None
        n_ops = rng.randint(6, 20)
        cmds = [f"RESET {nvars}"]

        for _ in range(n_ops):
            op = rng.choice(["UNIT", "EQUIV", "BIN", "BIN", "XOR"])
            if op == "UNIT":
                v = rng.randint(1, nvars)
                if planted is not None:
                    l = v if ((planted >> (v - 1)) & 1) else -v
                else:
                    l = v if rng.random() < 0.5 else -v
                cmds.append(f"UNIT {l}")
            elif op == "EQUIV":
                a = rng.randint(1, nvars) * (1 if rng.random() < 0.5 else -1)
                b = rng.randint(1, nvars) * (1 if rng.random() < 0.5 else -1)
                if planted is not None and eval_lit(planted, a) != eval_lit(planted, b):
                    b = -b
                cmds.append(f"EQUIV {a} {b}")
            elif op == "BIN":
                a = rng.randint(1, nvars) * (1 if rng.random() < 0.5 else -1)
                b = rng.randint(1, nvars) * (1 if rng.random() < 0.5 else -1)
                if planted is not None and (not eval_lit(planted, a) and not eval_lit(planted, b)):
                    a = -a
                cmds.append(f"BIN {a} {b}")
            else:  # XOR
                k = rng.randint(2, 4)
                vs = rng.sample(range(1, nvars + 1), k)
                lits = [v if rng.random() < 0.5 else -v for v in vs]
                if planted is not None:
                    acc = False
                    for l in lits:
                        acc ^= eval_lit(planted, l)
                    rhs = 1 if acc else 0
                else:
                    rhs = rng.randint(0, 1)
                cmds.append(f"XOR {rhs} " + " ".join(map(str, lits)))
            total_ops += 1

        cmds.append("DUMP")
        payload = "\n".join(cmds) + "\n"

        oracle.stdin.write(payload)
        oracle.stdin.flush()
        rust.stdin.write(payload)
        rust.stdin.flush()

        o_line = oracle.stdout.readline().strip().split()
        r_line = rust.stdout.readline().strip().split()

        o_unsat, o_mask = int(o_line[0]), int(o_line[1], 16)
        r_unsat, r_mask = int(r_line[0]), int(r_line[1], 16)

        if planted is not None:
            bit = 1 << planted
            assert o_unsat == 0 and (o_mask & bit) != 0, f"Rocq oracle lost planted model! trace={t}\n{cmds}"
            assert r_unsat == 0 and (r_mask & bit) != 0, f"Rust blackboard lost planted model! trace={t}\n{cmds}"

        assert o_mask == r_mask, (
            f"MODEL-SET MISMATCH at trace {t}: "
            f"oracle=({o_unsat}, {o_mask:#x}) vs rust=({r_unsat}, {r_mask:#x})\n" + "\n".join(cmds)
        )
        exact_mask_agreements += 1
        if o_unsat == 1 and r_unsat == 1:
            unsat_agreements += 1

    oracle.stdin.close()
    rust.stdin.close()
    oracle.wait()
    rust.wait()

    print(
        f"DIFF-FUZZ PASSED: {exact_mask_agreements}/{num_traces} Rocq-oracle traces "
        f"({total_ops} ops, {unsat_agreements} UNSAT agreements, 0 model-set mismatches)!"
    )


if __name__ == "__main__":
    main()
