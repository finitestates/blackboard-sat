# Frozen work-v10 results

Source [exp/v40-a at 4422f7c](https://github.com/finitestates/blackboard-sat/tree/4422f7c5cfadfe2315e708f2cb7ffabc23081ba0). The pinned tree preserves the [benchmark tables](https://github.com/finitestates/blackboard-sat/blob/4422f7c5cfadfe2315e708f2cb7ffabc23081ba0/README.md#benchmarks-historical-baselines), [test fixtures](https://github.com/finitestates/blackboard-sat/tree/4422f7c5cfadfe2315e708f2cb7ffabc23081ba0/tests), analyzer and checkpoint reader. Some historical tables predate v10.

`solo.jsonl` records the original v40-a release binary on the seven deterministic inputs in `scripts/work_guard.py`. Each case has an unrestricted result followed by seven caps. The over-budget completions are intentional records of the old bug. Reproduce from v41 with the old binary and compare without modifying the archive.

```sh
python3 scripts/work_guard.py /path/to/v40-a/blackboard_sat --legacy > /tmp/v10.jsonl
diff -u baselines/work-v10/solo.jsonl /tmp/v10.jsonl
```

Keep the old binary for old checkpoints. Re-run inputs before comparing policies. Repricing an archived vector cannot recover missing events or reconstruct decisions influenced by old prices.

Lessons from v10

* A balanced ledger can omit an entire scan or count it twice.
* A correct logical answer can still be inadmissible under a work cap.
* Byte counts must follow logical payloads across replay, independent of shared ownership.
* Verification, failed attempts and child-return work all affect the cost of a strategy.
