# Three regimes: random CNF, pigeonholes, and parity systems.
engine = reversible
search = evolve
mode = pareto
objectives = fuel, peak_slots
aggregate = per_family_mean
train = random3:20:85:1..3;php:3..4;xor3:16:20:1..2;tseitin:3x3:1..2
held_out = random3:22:94:11..13;php:5;xor3:18:23:11..12;tseitin:3x4:11..12
der_cap = 8
ext_cap = 4
fuel_cap = 100000
live_slots = 4096
trials = 64
threads = 2
seed = 55
require_active_branch = true
require_ablation_gain = true
min_ablation_margin = 0.02
