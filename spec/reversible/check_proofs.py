"""Reject unproved declarations outside Coq comments and string literals."""

from pathlib import Path
import re
import sys

TOKENS = re.compile(r'''\(\*|\*\)|"|[\w']+''')
FORBIDDEN = {"Axiom", "Axioms", "Parameter", "Parameters", "Admitted"}


def check(path):
    depth = 0
    quoted = False
    for number, line in enumerate(path.read_text(encoding="utf-8").splitlines(), 1):
        for token in TOKENS.findall(line):
            # Coq escapes a quote by doubling it, so two toggles cancel.
            if token == '"':
                quoted = not quoted
            elif not quoted:
                if token == "(*":
                    depth += 1
                elif token == "*)" and depth:
                    depth -= 1
                elif not depth and token in FORBIDDEN:
                    sys.exit(f"{path}:{number}: forbidden declaration {token}")
    if depth or quoted:
        sys.exit(f"{path}: unterminated comment or string")


if __name__ == "__main__":
    for name in sys.argv[1:]:
        check(Path(name))
