# Searching for fuel-sensitive Pilot programs

**Trial 341 changed its decision count on 48 of 58 held-out inputs when we zeroed the fuel reading.** Its [generated rule](search-v53/alien.pilot) mixes fuel, probe deltas, formula size and recursion depth. The result chooses between compact symmetry breaking with a balanced split and an XOR extension with a Jeroslow–Wang split.

```text
int signal = hash((probe.fuel ^ ((((3 ^ n) - (m & m)) - ((hash(probe.dlits) & 65535) + (probe.dclauses + depth))) & probe.dclauses))) & 15
```

There is a simple explanation for some of that strange arithmetic. When the probe removes zero clauses, the outer bitwise AND zeroes the entire right operand of the XOR. The expression then reduces to `hash(probe.fuel) & 15`. Budget exhaustion can make that value constant. This is why the experiment also tries the full budget, the statement count and both fixed branches.

## Seed 53 results

The search evaluated **512 distinct programs** on 21 training inputs. Of these, 243 passed all three fuel interventions. Training used random3 at 32 and 48 variables with seeds 1–6, all six planted3 inputs at 64 variables and pigeonhole sizes 3–5. The other 58 inputs in the v52 suite were excluded from scoring. These are exploratory results on a familiar suite, and the search design was refined after an initial run.

| Policy | Trial | Training score ↓ | Held-out fuel | Held-out decisions | PHP7 decisions |
|---|---:|---:|---:|---:|---:|
| DFS baseline | — | 21,000 | 285,465 | 19,272 | 11,831 |
| [Best training score](search-v53/best.pilot) | 306 | 13,800 | 190,709 | 14,638 | 11,421 |
| [Fuel-sensitive](search-v53/fuel.pilot) | 500 | 15,374 | 83,163 | 5,884 | 3,364 |
| [Alien](search-v53/alien.pilot) | 341 | 15,976 | 84,508 | 5,892 | 3,364 |

The best training policy had the same held-out decision counts as always taking its left branch. The alien policy spent 269,632 fuel with zero substituted for fuel, 84,148 with the budget substituted, and 84,803 with the statement count substituted. Forcing the left branch while still running the probe took 83,187. The fuel reading influences decisions, but the comparison gives no evidence that this particular expression beats the simpler tactic.

Removing the probe altogether and always running [compact symmetry breaking followed by the balanced split](search-v53/alien-bare-left.pilot) used **80,699** held-out fuel. Both responsive finalists shared that arm. It made the same 3,364 decisions on PHP7. That figure compares against plain reversible DFS, not production RFS. PHP7 alone accounts for more than half of baseline held-out fuel.

The [per-input results](search-v53/finalists.csv) cover the DFS baseline, three generated policies and seven controls per policy. All 25 variants solved all 79 inputs with production agreement. The archive includes the three selected policies and the shared left arm. The command below regenerates the remaining controls and the full trial log.

## Run a search

From the repository root, choose a fresh output directory for each experiment. The built-in suite requires no downloads.

```sh
cargo run --release --example search-policy -- \
  --seed 53 --trials 512 --fuel-cap 2000000 --out target/sweep
```

To supply your own inputs, add `--train path/to/train --held path/to/test`. Use two nonempty directories of DIMACS `.cnf` files. The loader sorts paths and rejects duplicates after DIMACS parsing and serialization. It cannot detect every logically equivalent pair. Split related instances by family or size before running.

Each trial produces one distinct Pilot program. The search log contains the full single-line source of every trial. The finalists are ordinary multiline `.pilot` files. Replay any of them on a directory or manifest with the v52 evaluator to measure elapsed time and allocations separately.

```sh
cargo run --release --example eval-policy -- \
  --policy target/sweep/alien.pilot --suite path/to/test --fuel-cap 2000000 --json
```

The output includes `settings.txt`, `search.csv`, `finalists.csv`, `baseline.pilot` and the selected policies with controls. A small search or a suite with little variation may yield only `best.pilot`. Check the solved counts before comparing total fuel. A rejection or timeout is a miss, never an UNSAT result. The cap applies to each Pilot run. Reference solves are uncapped, and a sweep runs several controls per candidate.

## What evolves

The [grammar](../examples/search-policy/grammar.rs) represents a bounded subset of reversible Pilot. Every tree has a depth limit, a speculative sequence of one to three operations, a fuel-dependent integer expression, a threshold and two arms. Each arm can preprocess the board, then split recursively or call DFS. A target failure can fall back to DFS. Probe operations can include assumptions, substitution, elimination, local testing and fresh gates. The expression combines spent fuel with board metrics, probe deltas, constants, bitwise operations, arithmetic and Pilot's hash function.

After the first random policy, each proposal has a one-in-four chance of starting fresh. Other proposals mutate a parent or borrow a probe or arm from another candidate. The search keeps up to twelve parents in each of two pools. Within each pool it keeps one representative per vector of training statuses and decision counts. This is a coarse behavioral comparison. Two different search trees can have the same number of decisions.

The reference is single-worker production RFS on each input. The evaluator verifies lifted SAT models on the original formula. A verdict mismatch aborts the search with the offending source. The scoring baseline is reversible `solve-leaf`. The search minimizes training misses first, then sums per-input fuel ratios in thousandths, rounded down and capped at 10,000 per case. Misses also contribute 10,000. The denominator is at least one. This keeps the largest instance from dominating by sheer size.

- **Best** minimizes that training score.
- **Fuel** is the best remaining distinct training behavior that solves every training input and passes all three fuel interventions below.
- **Alien** also needs an expression with at least seven nodes. Its pool subtracts 60 score units per expression node and 150 per training input whose decision count changed with fuel zeroed. Those weights deliberately reward complexity and observable behavior. They are adjustable search preferences.

Except for the two bare variants, the controls keep probe execution and its cost intact. `-zero` reads zero, `-full` reads the configured probe budget and `-flat` reads the number of statements in the probe. Each intervention must change decision counts on at least one training case solved in both runs for the policy to qualify as responsive. `-left` and `-right` force one arm throughout recursion. The `-bare-left` and `-bare-right` variants remove the probe and the conditional entirely. They test whether the conditional earns its keep. Sensitivity alone does not establish a speedup.

Pilot fuel charges statements, loop and DFS iterations and selected scans. Some expensive operations are atomic. This search optimizes that counter. Use independent timing before considering production changes.
