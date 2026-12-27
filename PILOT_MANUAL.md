# `blackboard_sat` Interactive Pilot Manual (`--pilot`, v35)

Because `blackboard_sat` is stateless, the **entire solver state** at any node $y$ is just the compacted CNF `Formula`. Interactive Pilot (`--pilot`) drops you (or an AI/script over stdin) directly into that formula so you can inspect the wavefront, test alternative moves, invent manual operators not yet in the solver, and score every counterfactual in exact machine-independent **`CacheTicks`**.

---

## 1. Launching `--pilot`

### From the root of a CNF
```bash
./target/release/blackboard_sat --pilot problem.cnf --leaf-limit 14
```

### Teleporting to any mid-search node from an Observatory trace
First record an `obs-v1` trace, then jump straight to any `node_path` (e.g. `0.b0`, `0.b1.c0`), verifying the SHA-256 `formula_hash` at every hop:
```bash
./target/release/blackboard_sat problem.cnf --leaf-limit 14 --observe trace.jsonl
./target/release/blackboard_sat --pilot --replay problem.cnf trace.jsonl --at-node 0.b0 --leaf-limit 14
```

Add `--json` for strict line-delimited JSON (NDJSON) output across **every** command (`status`, `cands`, `inspect`, `probe`, `pass`, `eval-*`, `sweep`, `autopilot`, and errors) when driving `--pilot` from a script or AI agent.

---

## 2. Reading the Wavefront Dashboard

Every step prints a 1-line status bar:
```text
[step 0 | replay:0.b0 | hash=2c3a8e54d48a] n=146 m=604 (m2=15, m3=589) | a_tot=4.137 a2=0.103 p=0.975 | fss_deficit=109.1 (fl=CLOSED) | cum_ticks=0 | siblings=0
```

- `n`, `m`, `m2`, `m3`: active variables, total clauses, binary clauses, and length $\ge 3$ clauses.
- `a_tot = m / n`, `a2 = m2 / n`, `p = m3 / m`: `(2+p)`-SAT regime coordinates.
- `fss_deficit = 0.85 * n - m2`: binary-clause distance below the depth-5 staircase threshold. When `fss_deficit <= 75.0` (or `--fl-reach R`), `fl=OPEN` and full depth 1..6 wavefront diving activates; above `75.0`, `fl=CLOSED` (flat water).
- `siblings`: number of remaining sibling branches saved on the current frame (switch to them with `next`, or step back with `undo`).

---

## 3. Command Reference

### Inspect & Dry-Run (read-only)
| Command | What it does |
| :--- | :--- |
| `status` (`s`) | Reprint the current wavefront dashboard. |
| `cands [K]` | Show what `sp-cube4`, `sp-tau4`, `up-big`, and `big-ms` propose right now, plus the top-$K$ degree variables (default 8) with 1-step `T0` previews for both `+v` and `-v`. |
| `inspect <var>` | List binary neighbors and long-clause counts for `+<var>` and `-<var>`. |
| `probe <l1> [l2 ...]` | Dry-run assuming literals `l1, l2, ...` followed by `T0` (UP + 2-SAT SCC + ELS) **without** changing state; prints `Δn`, `Δm2`, `Δa2`, new `fss_deficit`, and `fl=OPEN/CLOSED`. |

### Step Forward / Rewind
| Command | What it does |
| :--- | :--- |
| `pass <name>` | Run one reduction pass (`t0`, `oneway_fl`, `fl`, `fl1`, `dl`, `vivify`, `ssr`, `bve`, `ple`, `autarky`, `xor`, `amo`, `horn`, or `full`). Explicit single passes like `pass fl` **bypass** the FSS gate so you can measure what `fl` would have cost or found in flat water. |
| `split <rule> [idx]` | Commit a built-in pure-`&Formula` splitter (`sp-cube4`, `sp-tau4`, `beam2-tau4`, `up-big`, `big-ms`, `polar-heavy`, `asymm-ms`, `sym-ms`, `vanilla-ms`), enter branch `idx` (default `0`), and save the other branches as siblings. |
| `branch <c1> \| <c2> ...` | Commit a manual disjoint cube partition and enter branch 0 (saving the rest as siblings). |
| `eqsplit <v1> <v2>` | Commit a 2-variable equivalence/parity cut `(v1 == v2) \| (v1 != v2)`. |
| `xorsplit <v1> <v2> <v3>` | Commit a 3-variable XOR parity cut `(v1 ^ v2 ^ v3 == 0) \| (v1 ^ v2 ^ v3 == 1)`. |
| `clausesplit <l1> [l2 ...]` | Commit a semantic clause cut `(F /\ (l1 v ... v lk)) \| F[~l1, ..., ~lk]`. |
| `next` | Pop and enter the next saved sibling branch on the current frame. |
| `undo` (`u`) | Pop back to the previous formula state. |
| `save <path.cnf>` | Export the current formula to a DIMACS file. |

### Counterfactual Scoring (read-only, exact `CacheTicks`)
| Command | What it does |
| :--- | :--- |
| `autopilot` (`auto`) | Solve the current formula to completion with the default v35 solver and report `Nodes`, `Splits`, `CacheTicks`, and wall time. |
| `eval-split <rule>` | Solve **every** branch of `<rule>` with autopilot and print total + per-branch `CacheTicks`. |
| `eval-var <v>` | Counterfactual 2-way split `[+v] \| [-v]`. |
| `eval-eq <v1> <v2>` | Counterfactual 2-variable equivalence/parity cut `(v1 == v2) \| (v1 != v2)`. |
| `eval-xor3 <v1> <v2> <v3>` | Counterfactual 3-variable XOR parity cut `(v1 ^ v2 ^ v3 == 0) \| (v1 ^ v2 ^ v3 == 1)`. |
| `eval-clause <l1> [l2 ...]` | Counterfactual semantic clause cut `(F /\ C) \| F[~C]`. |
| `eval-branch <c1> \| <c2> ...` | Counterfactual arbitrary manual cube partition (see Section 4). |
| `sweep [K]` | Batch counterfactual: evaluate `autopilot`, `sp-tau4`, `up-big`, `big-ms`, and the top-$K$ degree variables (default 6), ranked by `CacheTicks` and ratio vs. `autopilot`. |

---

## 4. Inserting Arbitrary Manual Moves (`branch`, `eqsplit`, `xorsplit`, `clausesplit`)

The main research payoff of `--pilot` is testing moves that **do not exist** in the solver's built-in menu before writing any heuristic code.

### A. Arbitrary Cube Partitions (`branch` and `eval-branch`)
- **Syntax**: signed DIMACS literals separated by spaces inside each cube, and cubes separated by `|`:
  ```text
  <lit ...> | <lit ...> [| <lit ...> ...]
  ```
- Positive integer `12` means $x_{12} = \text{true}$; negative integer `-12` means $x_{12} = \text{false}$.
- **Automatic Cover Verification**: for partitions touching $\le 12$ distinct variables, `--pilot` automatically checks all $2^k$ truth assignments and prints:
  - `cover=EXACT` when your cubes are **complete and pairwise-disjoint** (a sound DPLL/RFS partition), or
  - `cover=WARNING(missing=..., overlap=...)` if you accidentally omitted an assignment or created overlapping cubes (it still runs so you can explore partial slices intentionally).

**Worked examples:**
```text
# Standard 2-way split on variable 108
eval-branch 108 | -108

# Exact 3-way asymmetric partition covering all 4 assignments of (12, 17)
eval-branch 12 | -12 17 | -12 -17

# Exact 4-way 2-variable cube jump on (8, 108)
eval-branch 8 108 | 8 -108 | -8 108 | -8 -108

# Commit a manual 3-way partition and step into branch 0 (saving branches 1 & 2 as siblings)
branch 12 | -12 17 | -12 -17
```

### B. 2-Variable Equivalence / Parity Cuts (`eqsplit` and `eval-eq`)
`blackboard_sat` does not have a built-in equivalence-splitting rule, so `--pilot` provides one directly:
```text
eval-eq 53 108
eqsplit 53 108
```
This partitions $F$ into two strictly disjoint branches:
1. $F[x_{108} := +x_{53}]$ (enforcing $x_{53} = x_{108}$), and
2. $F[x_{108} := -x_{53}]$ (enforcing $x_{53} \ne x_{108}$).

Both branches simplify tautologies, duplicate literals, and unit clauses immediately, letting you test whether a parity cut accelerates collapse on a given formula family.

### C. 3-Variable XOR Parity Partitions (`xorsplit` and `eval-xor3`)
Test whether injecting a 3-variable GF(2) parity constraint unlocks Tier-1 XOR RREF and Tier-2 `XOR3 + bin` exchange:
```text
eval-xor3 12 45 108
xorsplit 12 45 108
```
This partitions $F$ into two strictly disjoint, exhaustive branches by appending the 4 CNF 3-clauses encoding:
1. $x_{12} \oplus x_{45} \oplus x_{108} = 0$ (even parity), and
2. $x_{12} \oplus x_{45} \oplus x_{108} = 1$ (odd parity).

### D. Semantic Clause / Lemma Cuts (`clausesplit` and `eval-clause`)
Test whether adding a candidate binary edge or lemma $C = (l_1 \lor \dots \lor l_k)$ triggers a `T0` / `fl` cascade while preserving exact completeness:
```text
eval-clause 12 -45
clausesplit 12 -45
```
This partitions $F$ into two strictly disjoint, exhaustive branches:
1. $F \land (l_1 \lor \dots \lor l_k)$ (adds the candidate clause directly, e.g. adding a binary edge to BIG), and
2. $F[\neg l_1, \dots, \neg l_k]$ (restricts by falsifying every literal in $C$; collapses immediately if $C$ is entailed or near-entailed).

### E. Multi-Literal Dry-Run Probing (`probe`)
Want to see if a specific 2- or 3-literal assignment punches into supercritical water before committing?
```text
probe -108
probe -108 45
```
`probe` restricts the formula, runs `T0` (UP + 2-SAT SCC + ELS), reports exact `Δn`, `Δm2`, `Δa2`, and whether `fl` flips to `OPEN`, and discards the temporary state.

---

## 5. Typical Research Workflow (Scripted, Batch, or Interactive)

You can pipe an investigation or batch `sweep` script straight into `--pilot` (add `--json` for machine-parseable NDJSON records on every line):
```bash
./target/release/blackboard_sat --pilot --json --replay problem.cnf trace.jsonl --at-node 0.b0 --leaf-limit 14 << 'EOF'
sweep 8
eval-branch -108 | 108 45 | 108 -45
eval-eq 108 45
eval-xor3 108 45 78
eval-clause 108 -45
quit
EOF
```

Compare `CacheTicks` across `sweep`, `eval-split`, `eval-var`, `eval-branch`, `eval-eq`, `eval-xor3`, and `eval-clause`:
- If `eval-var` (or `sweep`'s top variable) beats `autopilot` / `eval-split`, you have a **ranking/scoring blind spot** ("solver did X instead of Y because of Z").
- If `eval-branch`, `eval-eq`, `eval-xor3`, or `eval-clause` beats every built-in rule and single-variable split, you have quantitative evidence for a **missing solver operator**.

---

## 6. Broad Discovery, Rewriting & Extended-Resolution Ops (Pilot+)

### Structural Discovery (read-only)
| Command | What it does |
| :--- | :--- |
| `pairs [K]` | List top-$K$ 3..6-clause co-occurring pairs (inverse-length weighted) (with dominant literal pair for `clausesplit`/`def-or`) and top-$K$ non-adjacent binary-bridge pairs ranked by shared binary neighbors (Zykov `eqsplit` targets). |
| `motifs [K]` (`xors`) | Find 2/4 and 3/4 partial XOR3 triples (printing exact missing clauses for `clausesplit`/`xorsplit`) plus BIG triangle/diamond counts. |
| `wave [K]` | Probe top candidate variables via `T0` and rank single literals by largest $\Delta\text{fss\_deficit}$ drop toward `fl=OPEN`. |
| `inspect <var>` | Shows binary neighbors **and** actual long clauses touching `+<var>` and `-<var>` (full lists in `--json`). |

### Rewriting, Extended-Resolution (ER) & Manual BVE
| Command | What it does |
| :--- | :--- |
| `def-or <l1> <l2>` | Commit Tseitin ER definition $z \leftrightarrow (l_1 \lor l_2)$ and rewrite clauses containing $\{l_1, l_2\}$. |
| `def-and <l1> <l2>` | Commit Tseitin ER definition $z \leftrightarrow (l_1 \land l_2)$ and rewrite clauses containing $\{\neg l_1, \neg l_2\}$ to $\neg z$. |
| `def-xor <v1> <v2>` | Commit Tseitin ER definition $z \leftrightarrow (v_1 \oplus v_2)$ and compress matching XOR-pair clauses `(v1 v v2 v R) /\ (~v1 v ~v2 v R) -> (z v R)` (and odd pairs to `~z v R`). |
| `resolve <v> [max_res]` | Commit manual single-variable Davis-Putnam / BVE elimination of `<v>` (default cap `2048` resolvents). |

### Extended Counterfactuals & Broad Sweeps
| Command | What it does |
| :--- | :--- |
| `eval-pass <name>` | Read-only counterfactual: apply `pass <name>` (bypassing FSS gate) + `autopilot`, reporting `pass_ticks + downstream_ticks`. |
| `eval-def-or`, `eval-def-and`, `eval-def-xor`, `eval-resolve` | Read-only `CacheTicks` counterfactuals for each ER/rewriting operator above. |
| `eval-all [on\|off]` | Toggle evaluating **all** branches on SAT formulas (disables short-circuit branch-order bias; also `--eval-all` CLI flag). |
| `sweep-ops [K]` | Broad operator discovery sweep ranking `autopilot`, built-in splitters, top-$K$ vars, co-occurring & binary-bridge `eqsplit`/`clausesplit`, partial-XOR3 `xorsplit`/`clausesplit`, and `def-or`/`def-xor` by `CacheTicks`. |

### Python / Agent Scripting Ergonomics (`--json`)
- **Deterministic framing:** In `--json` mode, startup and **every** command (including errors and multi-line mutating commands) ends with `{"event":"ready","step":<depth>}`. A Python client simply reads lines until `ev["event"] == "ready"` with zero per-command special cases.
- **Stack navigation & bookmarks:** Use `undo [N|all]` to pop multiple frames at once, and `mark <name>` / `goto <name>` / `marks` to snapshot and jump back to any formula state during multi-step tree search.
