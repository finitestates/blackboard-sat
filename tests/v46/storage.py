"""Check both sides of the admission boundary without hard-coding the minimum."""
import json
from pathlib import Path
import subprocess
import sys

CNF = Path(__file__).with_name("u.cnf")
CASES = {
    "non-tail": "fn down(x) = x == 0 ? 0 : 1+down(x-1)\neval-seq int y = down(200)",
    "tail": "fn tail(x) = x == 0 ? 0 : tail(x-1)\neval-seq int y = tail(2000)",
    "stream": "eval-seq int y = +/[1..5000](_)",
    "nested heap": "eval-seq int y = >/#17[1..20]([_,>/#30[1..40]([_,_,_])])",
    "array": "eval-seq set scratch[1024] = 1",
    "guard": "eval-seq if " + "not " * 600 + "is_horn == 1 then noop",
    "normalization": "eval-seq normalize " + "fixpoint " * 80 + "compact",
    "probe": "fn down(x) = x == 0 ? 0 : 1+down(x-1)\neval-seq probe { int y = down(200) }",
    "hook": """macro child = solve-leaf
macro h = { set search.calls = get(search.calls)+1 ; set table.x[0] = 9 }
eval-seq set table.x[1023] = 7 ; split 1 recurse child after h""",
}


def admitted(binary, program, slots):
    script = (f"set-live-slots {slots}\n{program}\nset-live-slots default\n"
              "eval-seq set search.ok = 1\nregisters\n")
    output = subprocess.check_output(
        [binary, "--pilot-solo", "--json", CNF], input=script, text=True, timeout=10
    )
    events = [json.loads(line) for line in output.splitlines()]
    registers = [r for r in events if r["event"] == "registers"][-1]
    assert registers["registers"]["search"]["ok"] == 1, registers
    errors = [r for r in events if r["event"] == "error"]
    if errors:
        assert len(errors) == 1 and "storage requested" in str(errors[0]), errors
        return False
    first = next(r for r in events if r["event"] == "eval_seq")
    assert first["verdict"] not in ("STOPPED", "CUTOFF"), first
    return True


def main(binary):
    for name, program in CASES.items():
        low, high = 1, 262144
        while high - low > 1:
            mid = (low + high) // 2
            if admitted(binary, program, mid):
                high = mid
            else:
                low = mid
        assert not admitted(binary, program, low)
        assert admitted(binary, program, high)
        assert admitted(binary, program, high + 1)
        print(f"{name}: first admitted at {high} slots")


if __name__ == "__main__":
    main(sys.argv[1])
