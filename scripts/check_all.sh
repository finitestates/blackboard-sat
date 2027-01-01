#!/bin/sh
set -eu
cd "$(dirname "$0")/.."
cargo check --all-targets
cargo test --no-fail-fast
cargo test --release --no-fail-fast
for profile in debug release; do
    python3 scripts/test_eval_collection.py --binary "target/$profile/blackboard_sat"
done
python3 scripts/audit_cli.py --trials 100
python3 scripts/work_guard.py target/release/blackboard_sat
coqc spec/BlackboardSpec.v
(cd spec && ocamlopt -o /tmp/bb_oracle blackboard_oracle.mli blackboard_oracle.ml oracle_driver.ml)
python3 spec/diff_fuzz.py
