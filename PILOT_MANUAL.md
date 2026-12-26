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

Add `--json` for line-delimited JSON `status` records when driving `--pilot` from a script or AI agent.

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
| `next` | Pop and enter the next saved sibling branch on the current frame. |
| `undo` (`u`) | Pop back to the previous formula state. |
| `save <path.cnf>` | Export the current formula to a DIMACS file. |

### Counterfactual Scoring (read-only, exact `CacheTicks`)
| Command | What it does |
| :--- | :--- |
| `autopilot` (`auto`) | Solve the current formula to completion with the default v35 solver and report `Nodes`, `Splits`, `CacheTicks`, and wall time. |
| `eval-split <rule>` | Solve **every** branch of `<rule>` with autopilot and print total + per-branch `CacheTicks`. |
| `eval-var <v>` | Counterfactual 2-way split `[+v] | [-v]`. |
| `eval-eq <v1> <v2>` | Counterfactual equivalence/parity cut `(v1 == v2) | (v1 != v2)`. |
| `eval-branch <c1> \| <c2> ...` | Counterfactual arbitrary manual cube partition (see Section 4). |

---

## 4. Inserting Arbitrary Manual Moves (`branch`, `eval-branch`, `eqsplit`)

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

# Asymmetric 3-way cube (like Monien-Speckenmeyer on a 3-clause (12 v 17 v -5))
eval-branch 12 | -12 17 | -12 -17 -5
# Note: missing 1/8 assignment (-12 -17 5) unless (12 v 17 v -5) is already a clause in F!

# Exact 3-way asymmetric partition covering all 4 assignments of (12, 17)
eval-branch 12 | -12 17 | -12 -17

# Exact 4-way 2-variable cube jump on (8, 108)
eval-branch 8 108 | 8 -108 | -8 108 | -8 -108

# Commit a manual 3-way partition and step into branch 0 (saving branches 1 & 2 as siblings)
branch 12 | -12 17 | -12 -17
```

### B. Equivalence / Parity Cuts (`eqsplit` and `eval-eq`)
`blackboard_sat` does not have a built-in equivalence-splitting rule, so `--pilot` provides one directly:
```text
eval-eq 53 108
eqsplit 53 108
```
This partitions $F$ into two strictly disjoint branches:
1. $F[x_{108} := +x_{53}]$ (enforcing $x_{53} = x_{108}$), and
2. $F[x_{108} := -x_{53}]$ (enforcing $x_{53} \ne x_{108}$).

Both branches simplify tautologies and duplicate literals immediately, letting you test whether a parity cut accelerates collapse on a given formula family.

### C. Multi-Literal Dry-Run Probing (`probe`)
Want to see if a specific 2- or 3-literal assignment punches into supercritical water before committing?
```text
probe -108
probe -108 45
```
`probe` restricts the formula, runs `T0` (UP + 2-SAT SCC + ELS), reports exact `Δn`, `Δm2`, `Δa2`, and whether `fl` flips to `OPEN`, and discards the temporary state.

---

## 5. Typical Research Workflow (Scripted or Interactive)

You can pipe a short investigation script straight into `--pilot`:
```bash
./target/release/blackboard_sat --pilot --replay problem.cnf trace.jsonl --at-node 0.b0 --leaf-limit 14 << 'EOF'
cands 8
probe 108
probe -108
eval-var 78
eval-var 108
eval-branch -108 | 108 45 | 108 -45
eval-eq 108 45
quit
EOF
```

Compare `CacheTicks` across `eval-split`, `eval-var`, `eval-branch`, and `eval-eq`:
- If `eval-var` beats `eval-split`, you have a **ranking/scoring blind spot** ("solver did X instead of Y because of Z").
- If `eval-branch` or `eval-eq` beats every built-in rule, you have quantitative evidence for a **missing solver operator**.
