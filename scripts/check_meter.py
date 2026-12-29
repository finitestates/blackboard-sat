"""Fail on additional unreviewed raw formula reads in tracked Rust modules."""
import collections
import json
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
RAW = re.compile(r"\.(?:unit_lits|lit_slab|clause_offs|raw_parts|raw_clause|raw_units_for_test|clause|active_vars)\b")
LIMITS = ROOT / "scripts" / "raw_access.json"


LIT_EXEMPT_IMPLS = re.compile(r"^\s*impl(?:<[^>]*>)?\s+(?:Formula|MeteredFormula|MeteredClause)\b")


def inventory():
    counts = collections.Counter()
    for path in sorted((ROOT / "src").rglob("*.rs")):
        owner = "module"
        lit_exempt_depth = 0
        for line in path.read_text().splitlines():
            code = line.split("//", 1)[0]
            if path.name == "lit.rs":
                if lit_exempt_depth == 0 and LIT_EXEMPT_IMPLS.search(code):
                    lit_exempt_depth = code.count("{") - code.count("}")
                    if lit_exempt_depth > 0:
                        continue
                elif lit_exempt_depth > 0:
                    lit_exempt_depth += code.count("{") - code.count("}")
                    if lit_exempt_depth < 0:
                        lit_exempt_depth = 0
                    continue
            match = re.search(r"\bfn\s+(\w+)\s*[(<]", code)
            if match:
                owner = match[1]
            if re.search(r"fn\s+estimate_\w*work\b", code) and owner != "estimate_leaf_work":
                raise SystemExit(f"New work estimate in {path}::{owner}")
            for item in RAW.findall(code):
                counts[f"{path.relative_to(ROOT)}::{owner}{item}"] += 1
    return counts


if __name__ == "__main__":
    allowed = collections.Counter(json.loads(LIMITS.read_text()))
    current = inventory()
    for key, increase in (current - allowed).items():
        print(f"{key} has {increase} new raw access sites")
    if current - allowed:
        raise SystemExit("Route new accesses through metered views or document an explicit exemption")
    print(f"{sum(current.values())} raw access sites inventoried. No increases.")
