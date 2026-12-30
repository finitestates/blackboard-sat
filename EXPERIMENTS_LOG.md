# Experiments Log

Historical solver benchmarks and experimental baselines for `blackboard_sat`, moved out of [README.md](README.md) so the main README stays focused on the kernel, Pilot tactic language, and formal verification architecture. Add new Pilot strategy experiments, ablations, and solver comparisons here.

## Historical Baselines (v30–v36)

### 1. v31 Split Rule Comparison (Random 3-SAT at $\alpha \approx 4.267$, `--leaf-limit 14`, 100% Verified)

| Suite | Rule | All Nodes | vs `up-big` | All Time | UNSAT AvgN | vs `up-big` | UNSAT AvgMs | MaxD |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| 42-inst `n=150..225` (1T) | `up-big` (v28) | `2,559` | — | `8,374ms` | `80.8` | — | `249.5ms` | `13` |
| 42-inst `n=150..225` (1T) | `beam2-tau4` | `2,020` | `-21.1%` | **`6,399ms`** | `71.4` | `-11.6%` | `232.0ms` | `13` |
| 42-inst `n=150..225` (1T) | `sp-tau4` | `2,002` | `-21.8%` | `6,631ms` | `68.3` | `-15.4%` | `230.3ms` | `11` |
| 42-inst `n=150..225` (1T) | **`sp-cube4` (v31)** | **`1,928`** | **`-24.7%`** | `6,865ms` | **`63.1`** | **`-21.9%`** | **`220.8ms`** | **`8`** |
| Unseen 6-inst `n=250` (1T) | `up-big` (v28) | `1,980` | — | `9,748ms` | `404.0` | — | `1,944ms` | `13` |
| Unseen 6-inst `n=250` (1T) | `beam2-tau4` | `1,610` | `-18.7%` | `8,132ms` | `360.0` | `-10.9%` | `1,768ms` | `14` |
| Unseen 6-inst `n=250` (1T) | `sp-tau4` | `1,482` | `-25.2%` | `7,581ms` | `326.0` | `-19.3%` | `1,620ms` | `13` |
| Unseen 6-inst `n=250` (1T) | **`sp-cube4` (v31)** | **`1,361`** | **`-31.3%`** | **`7,524ms`** | **`298.2`** | **`-26.2%`** | **`1,595ms`** | **`10`** |
| Unseen 6-inst `n=250` (4T) | `up-big` (v28) | `2,025` | — | `2,606ms` | `404.0` | — | `505.7ms` | `13` |
| Unseen 6-inst `n=250` (4T) | **`sp-cube4` (v31)** | **`1,303`** | **`-35.7%`** | **`1,885ms`** | **`298.2`** | **`-26.2%`** | **`421.8ms`** | **`10`** |

### 2. Standalone Solver (v30 Structured & Multi-Core Baseline, `--leaf-limit 14`)

- **212-inst SATLIB (17 families, 1T, 6s timeout):** **`183/212` solved (`86.3%`), 0 errors, `53.9s` wall time**.
- **23-inst Synthetic Structured Suite:** `23/23` solved (`42` total nodes, `338.6ms`).

| Size | 1T | 2T | 4T | 4T Speedup (Eff.) | Nodes (1T / 4T) | `space_closed` | 4T Peak RAM |
|---|---:|---:|---:|---:|---:|---:|---:|
| `n = 200` (5 UNSAT) | `496.4ms` | `260.1ms` (`1.91×`) | **`139.1ms`** | **`3.57×` (89.2%)** | `102.6 / 102.6` | `1.000000` | `2.97 MB` |
| `n = 225` (4 UNSAT) | `1,028.4ms` | `529.4ms` (`1.94×`) | **`298.7ms`** | **`3.44×` (86.1%)** | `180.0 / 180.0` | `1.000000` | `3.39 MB` |
| `n = 250` (2 UNSAT) | `3,365.6ms` | `1,727.9ms` (`1.95×`) | **`878.7ms`** | **`3.83×` (95.8%)** | `489.0 / 489.0` | `1.000000` | `4.16 MB` |
| 65-inst R3SAT (`150..200`) | `9.62s` | `6.17s` (`1.56×`) | **`3.46s`** | **`2.78×`** (U `3.49×`) | `1518 / 1518` U | `1.000000` | `2.96 MB` |

### 3. Standalone Logical Compiler (`--compile-fast`) in Front of Conventional CDCL Solvers

173 clean DIMACS instances (`4s` timeout; 0 verification errors):

| Downstream CDCL Solver | Raw Solved | Raw Time | **`BB-Compile-Fast + Solver`** | **Time** | **PHP 6–13 Speedup** | **Alg-Struct Speedup** | **Overall** |
|---|---:|---:|---:|---:|---:|---:|---:|
| **MiniSat 2.2.1** | `152/173` | `96.80s` | **`161/173`** (`+9`) | **`66.21s`** | **`668×`** (`3/9 -> 9/9`) | **`205×`** (`4/7 -> 7/7`) | **`1.46×`** |
| **CaDiCaL 1.7.4** | `152/173` | `104.15s` | **`162/173`** (`+10`) | **`72.05s`** | **`679×`** (`3/9 -> 9/9`) | **`233×`** (`4/7 -> 7/7`) | **`1.45×`** |
| **CryptoMiniSat5** | `150/173` | `125.25s` | **`159/173`** (`+9`) | **`87.51s`** | **`705×`** (`3/9 -> 9/9`) | **`205×`** (`4/7 -> 7/7`) | **`1.43×`** |

### 4. v34 FSS Constant-Reach `fl` Gate (`--fl-reach 75` vs. `--fl-reach off`)

| Size (Instances) | `--fl-reach off` Wall | **`--fl-reach 75` Wall** | **Wall Ratio** |
|---|---:|---:|---:|
| `n = 150` (8 inst) | `196.9ms` | **`162.2ms`** | **`0.824×`** |
| `n = 175` (8 inst) | `444.2ms` | **`341.2ms`** | **`0.768×`** |
| `n = 200` (8 inst) | `1,860.3ms` | **`1,367.5ms`** | **`0.735×`** |
| `n = 225` (6 inst) | `2,851.1ms` | **`1,884.5ms`** | **`0.661×`** |
| `n = 250` (4 inst) | `7,939.1ms` | **`5,726.5ms`** | **`0.721×`** |

### 5. v36 Opt-In SAT-Seeking Lightning-Rod Sniper (`--sat-rod <N|ballistic|off>`)

| Config | `--sat-rod` | SAT Snipes | SAT Wall | UNSAT `n=185` | UNSAT `n=210` | All-20 Wall |
|---|---|---:|---:|---:|---:|---:|
| `--threads 1` | `8` | `3/10` | `0.412×` | `1.101×` | `1.033×` | `0.663×` |
| `--threads 1` | **`16`** | **`5/10`** | **`0.328×`** | `1.201×` | **`1.072×`** | **`0.615×`** |
| `--threads 2` | **`16`** | **`5/10`** | **`0.773×`** | `1.206×` | **`1.076×`** | **`0.944×`** |
| `--threads 4` *(2-core VM)* | **`16`** | `4/10` | `0.791×` | `1.163×` | `1.092×` | `0.947×` |
