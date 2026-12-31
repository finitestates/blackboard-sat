//! Formula status reporting, structural diffing, and Pilot help rendering.
use super::*;

pub(super) fn write_status<W: Write>(
    out: &mut W,
    frame: &PilotFrame,
    depth: usize,
    cfg: &PilotConfig,
) {
    let f = &frame.formula;
    let (snap, a_tot, a2, deficit, fl_open, m2_eff) =
        formula_metrics(f, cfg.fl_fss_reach, cfg.fl_fss_metric);
    let fh = formula_fingerprint(f);
    let m_long = f.num_clauses().saturating_sub(snap.bins);
    let p_ratio = if snap.clauses > 0 {
        m_long as f64 / snap.clauses as f64
    } else {
        0.0
    };
    let prof = active_profile_label(frame, cfg);
    if cfg.json_mode {
        let _ = writeln!(
            out,
            "{{\"event\":\"status\",\"step\":{},\"depth\":{},\"profile\":\"{}\",\"label\":\"{}\",\"hash\":\"{}\",\"n\":{},\"m\":{},\"m2\":{},\"m3\":{},\"lits\":{},\"a_tot\":{:.4},\"a2\":{:.4},\"p\":{:.4},\"fss_deficit\":{:.2},\"fl_gate\":\"{}\",\"cum_cost\":{},\"siblings\":{},\"fl_metric\":\"{}\",\"m2_eff\":{:.2}}}",
            depth,
            frame.depth,
            prof,
            json_escape(&frame.label),
            &fh[..12],
            snap.vars,
            snap.clauses,
            snap.bins,
            m_long,
            snap.lits,
            a_tot,
            a2,
            p_ratio,
            deficit,
            if fl_open { "OPEN" } else { "CLOSED" },
            frame.work.cost(),
            frame.siblings.len(),
            cfg.fl_fss_metric.as_str(),
            m2_eff
        );
    } else {
        let eff_note = if cfg.fl_fss_metric == FlFssMetric::Effective {
            format!(" m2_eff={m2_eff:.1}")
        } else {
            String::new()
        };
        let _ = writeln!(
            out,
            "[step {} | {} | prof={} | hash={}] n={} m={} (m2={}, m3={}){} | a_tot={:.3} a2={:.3} p={:.3} | fss_deficit={:.1} (fl={}) | cum_cost={} | siblings={}",
            depth,
            frame.label,
            prof,
            &fh[..12],
            snap.vars,
            snap.clauses,
            snap.bins,
            m_long,
            eff_note,
            a_tot,
            a2,
            p_ratio,
            deficit,
            if fl_open { "OPEN" } else { "CLOSED" },
            frame.work.cost(),
            frame.siblings.len()
        );
    }
}

pub(super) struct DiffMetrics {
    pub(super) n: usize,
    pub(super) m: usize,
    pub(super) m2: usize,
    pub(super) m3: usize,
    pub(super) fss_deficit: f64,
    pub(super) fl_open: bool,
}

pub(super) fn compute_diff_metrics(
    f: &Formula,
    reach: Option<f64>,
    metric: FlFssMetric,
) -> DiffMetrics {
    let (snap, _, _, fss_deficit, fl_open, _) = formula_metrics(f, reach, metric);
    let m3 = snap
        .clauses
        .saturating_sub(snap.bins)
        .saturating_sub(f.unit_lits.len());
    DiffMetrics {
        n: snap.vars,
        m: snap.clauses,
        m2: snap.bins,
        m3,
        fss_deficit,
        fl_open,
    }
}

pub(super) struct FormulaDiff {
    pub(super) m_base: DiffMetrics,
    pub(super) m_cur: DiffMetrics,
    pub(super) eliminated_vars: Vec<usize>,
    pub(super) new_vars: Vec<usize>,
    pub(super) added_bins: Vec<(i32, i32)>,
    pub(super) removed_bins: Vec<(i32, i32)>,
    pub(super) new_equivs: Vec<(usize, usize, bool)>, // (u, v, same_sign)
    pub(super) added_long: Vec<Vec<i32>>,
    pub(super) removed_long: Vec<Vec<i32>>,
    pub(super) shortened: Vec<(Vec<i32>, Vec<i32>)>, // (old_clause, new_shorter_clause)
    pub(super) tri_base: usize,
    pub(super) tri_cur: usize,
    pub(super) dia_base: usize,
    pub(super) dia_cur: usize,
    pub(super) new_xor3_complete: Vec<(usize, usize, usize, u8)>,
    pub(super) new_xor3_partial: Vec<(usize, usize, usize, u8)>,
}

pub(super) fn formula_active_vars(f: &Formula) -> BTreeSet<usize> {
    let mut vars = BTreeSet::new();
    for &l in &f.unit_lits {
        vars.insert(lit_var(l));
    }
    for ci in 0..f.num_clauses() {
        for &l in f.clause(ci) {
            vars.insert(lit_var(l));
        }
    }
    vars
}

pub(super) fn canonical_bins(f: &Formula) -> BTreeSet<(i32, i32)> {
    let mut out = BTreeSet::new();
    for ci in 0..f.num_clauses() {
        let cl = f.clause(ci);
        if cl.len() == 2 {
            let da = lit_to_dimacs(cl[0]);
            let db = lit_to_dimacs(cl[1]);
            if da <= db {
                out.insert((da, db));
            } else {
                out.insert((db, da));
            }
        }
    }
    out
}

pub(super) fn canonical_longs(f: &Formula) -> BTreeSet<Vec<i32>> {
    let mut out = BTreeSet::new();
    for ci in 0..f.num_clauses() {
        let mut c: Vec<i32> = f.clause(ci).iter().map(|&l| lit_to_dimacs(l)).collect();
        c.sort_unstable();
        c.dedup();
        if c.len() >= 3 {
            out.insert(c);
        }
    }
    out
}

pub(super) fn binary_equivs(bins: &BTreeSet<(i32, i32)>) -> BTreeSet<(usize, usize, bool)> {
    let mut out = BTreeSet::new();
    for &(a, b) in bins {
        let ua = a.unsigned_abs() as usize;
        let ub = b.unsigned_abs() as usize;
        if ua == ub {
            continue;
        }
        let (u, v) = if ua < ub { (ua, ub) } else { (ub, ua) };
        let ui = u as i32;
        let vi = v as i32;
        // u == v  <=>  (-u, v) and (-v, u)
        let p1 = if -ui <= vi { (-ui, vi) } else { (vi, -ui) };
        let p2 = if -vi <= ui { (-vi, ui) } else { (ui, -vi) };
        if bins.contains(&p1) && bins.contains(&p2) {
            out.insert((u, v, true));
        }
        // u != v  <=>  (u, v) and (-u, -v)
        let q1 = (ui, vi);
        let q2 = (-vi, -ui);
        if bins.contains(&q1) && bins.contains(&q2) {
            out.insert((u, v, false));
        }
    }
    out
}

pub(super) fn xor3_blocks(
    f: &Formula,
) -> (
    BTreeSet<(usize, usize, usize, u8)>,
    BTreeSet<(usize, usize, usize, u8)>,
) {
    let mut triples: BTreeMap<(usize, usize, usize), u8> = BTreeMap::new();
    for ci in 0..f.num_clauses() {
        let cl = f.clause(ci);
        if cl.len() != 3 {
            continue;
        }
        let mut items = [
            (lit_var(cl[0]), lit_is_neg(cl[0])),
            (lit_var(cl[1]), lit_is_neg(cl[1])),
            (lit_var(cl[2]), lit_is_neg(cl[2])),
        ];
        items.sort_by_key(|x| x.0);
        if items[0].0 == items[1].0 || items[1].0 == items[2].0 {
            continue;
        }
        let mask_bit = (usize::from(items[0].1) << 2)
            | (usize::from(items[1].1) << 1)
            | usize::from(items[2].1);
        *triples
            .entry((items[0].0, items[1].0, items[2].0))
            .or_insert(0) |= 1u8 << mask_bit;
    }
    // Even parity (x1^x2^x3 == 0) forbids odd-negation patterns: 0b001, 0b010, 0b100, 0b111 => mask 0b1001_0110 = 0x96
    // Odd  parity (x1^x2^x3 == 1) forbids even-negation patterns: 0b000, 0b011, 0b101, 0b110 => mask 0b0110_1001 = 0x69
    let mut complete = BTreeSet::new();
    let mut partial3 = BTreeSet::new();
    for ((v1, v2, v3), m) in triples {
        for (rhs, target) in [(0u8, 0x96u8), (1u8, 0x69u8)] {
            let cnt = (m & target).count_ones();
            if cnt == 4 {
                complete.insert((v1, v2, v3, rhs));
            } else if cnt == 3 {
                partial3.insert((v1, v2, v3, rhs));
            }
        }
    }
    (complete, partial3)
}

pub(super) fn is_strict_subset_sorted(small: &[i32], big: &[i32]) -> bool {
    if small.len() >= big.len() {
        return false;
    }
    small.iter().all(|x| big.binary_search(x).is_ok())
}

pub(super) fn compute_formula_diff(
    base: &Formula,
    cur: &Formula,
    fl_reach: Option<f64>,
    metric: FlFssMetric,
) -> FormulaDiff {
    let m_base = compute_diff_metrics(base, fl_reach, metric);
    let m_cur = compute_diff_metrics(cur, fl_reach, metric);
    let v_base = formula_active_vars(base);
    let v_cur = formula_active_vars(cur);
    let eliminated_vars: Vec<usize> = v_base.difference(&v_cur).copied().collect();
    let new_vars: Vec<usize> = v_cur.difference(&v_base).copied().collect();

    let b_base = canonical_bins(base);
    let b_cur = canonical_bins(cur);
    let added_bins: Vec<(i32, i32)> = b_cur.difference(&b_base).copied().collect();
    let removed_bins: Vec<(i32, i32)> = b_base.difference(&b_cur).copied().collect();

    let eq_base = binary_equivs(&b_base);
    let eq_cur = binary_equivs(&b_cur);
    let new_equivs: Vec<(usize, usize, bool)> = eq_cur.difference(&eq_base).copied().collect();

    let l_base = canonical_longs(base);
    let l_cur = canonical_longs(cur);
    let added_long: Vec<Vec<i32>> = l_cur.difference(&l_base).cloned().collect();
    let removed_long: Vec<Vec<i32>> = l_base.difference(&l_cur).cloned().collect();

    // Detect shortened clauses: any newly added binary or long clause that is a strict subset of a removed long clause
    let mut shortened: Vec<(Vec<i32>, Vec<i32>)> = Vec::new();
    let mut new_candidates: Vec<Vec<i32>> = added_bins.iter().map(|&(a, b)| vec![a, b]).collect();
    new_candidates.extend(added_long.iter().cloned());
    for nc in &new_candidates {
        if let Some(old_cl) = removed_long
            .iter()
            .find(|rc| is_strict_subset_sorted(nc, rc))
        {
            shortened.push((old_cl.clone(), nc.clone()));
        }
    }

    let (_, tri_base, dia_base) = discover_motifs(base, 0);
    let (_, tri_cur, dia_cur) = discover_motifs(cur, 0);
    let (xc_base, xp_base) = xor3_blocks(base);
    let (xc_cur, xp_cur) = xor3_blocks(cur);
    let new_xor3_complete: Vec<(usize, usize, usize, u8)> =
        xc_cur.difference(&xc_base).copied().collect();
    let new_xor3_partial: Vec<(usize, usize, usize, u8)> =
        xp_cur.difference(&xp_base).copied().collect();

    FormulaDiff {
        m_base,
        m_cur,
        eliminated_vars,
        new_vars,
        added_bins,
        removed_bins,
        new_equivs,
        added_long,
        removed_long,
        shortened,
        tri_base,
        tri_cur,
        dia_base,
        dia_cur,
        new_xor3_complete,
        new_xor3_partial,
    }
}

pub(super) fn json_int_slice(xs: &[i32]) -> String {
    let inner = xs
        .iter()
        .map(|x| x.to_string())
        .collect::<Vec<_>>()
        .join(",");
    format!("[{inner}]")
}

pub(super) fn json_usize_slice(xs: &[usize]) -> String {
    let inner = xs
        .iter()
        .map(|x| x.to_string())
        .collect::<Vec<_>>()
        .join(",");
    format!("[{inner}]")
}

pub(super) fn json_str_slice(xs: &[String]) -> String {
    let inner = xs
        .iter()
        .map(|s| format!("\"{}\"", json_escape(s)))
        .collect::<Vec<_>>()
        .join(",");
    format!("[{inner}]")
}

pub(super) fn write_help<W: Write>(out: &mut W) {
    let _ = writeln!(
        out,
        "Pilot commands:\n  \
         status                       Show wavefront metrics (n, m, m2, m2_eff, a2, FSS deficit, fl gate)\n  \
         cands [K]                    Show built-in splitter choices + top-K vars with +/- T0 previews\n  \
         inspect <var>                Show binary neighbors, clause IDs, and long clauses touching +<var> / -<var>\n  \
         clauses [var|lit|--len L|--limit K] List clauses with cid indices for res-pair / del-clause\n  \
         components                   Report connected components of the clause-variable primal graph\n  \
         cut-check [--t0] <v|l ...>   Analyze whether removing vars (or restricting+T0) disconnects the graph\n  \
         pairs [K]                    Discover top-K 3-clause co-occurring pairs & binary-bridge (Zykov) pairs\n  \
         motifs [K]                   Discover partial XOR3 triples (with missing clauses) & BIG triangles/diamonds\n  \
         wave [--balanced] [K]        Rank top literals (or balanced vars with --balanced) by T0 fss_deficit drop\n  \
         wave-vars [K]                Balanced cliff-crosser ranking: min max(def(+v), def(-v)) + both_open\n  \
         preview-er [K]               Dry-run ER preview (def-or/def-xor): rewritten clauses, dm2, d_fss_deficit\n  \
         preview-bva [K]              Dry-run one-sided BVA biclique preview: matched clauses, net clause delta\n  \
         preview-bridge [K]           Dry-run bipolar bridge/HBR preview ranked by Delta m2_eff (alias: preview-hbr)\n  \
         probe <lit1> [lit2 ...]      Dry-run restricting by literals + T0 (no state change)\n  \
         pass <name>                  Apply one pass or comma ladder (t0|oneway_fl|fl|fl1|dl|fl1,dl|vivify|ssr|bve|ple|autarky|xor|amo|horn|full)\n  \
         fl-local [cands|cone] [hops=H] [limit=K] <v|lit|@sel> [...]  Locally-scoped depth-1 FL (candidate or compact cone)\n  \
         add-clause [--rup] <l1 ...>  Commit single clause/lemma with strict RUP check and T0 fallback\n  \
         del-clause [--rup] <cid>     Delete clause cid with automatic RUP redundancy check\n  \
         res-pair <cid1> <cid2>       Resolve two clauses on their unique complementary pivot\n  \
         hbr [<l1> <l2>|all [limit]]  Apply targeted or global Hyper-Binary Resolution\n  \
         bridge <l1> <l2>             Apply bipolar bridge compression (HBR if c+*c-<=c++c-, else factorized z)\n  \
         assume <l1> [l2 ...]         Commit single-branch literal restriction (reports autarky=true/false)\n  \
         subst <v> <lit>              Commit single-branch variable substitution x_v := lit\n  \
         def-or <l1> <l2>             Commit ER Tseitin def z <-> (l1 v l2) and rewrite clauses\n  \
         def-or1 <l1> <l2>            Commit one-sided ER OR (omits redundant binaries so m2/fss_deficit is unspoofed)\n  \
         def-and <l1> <l2>            Commit ER Tseitin def z <-> (l1 /\\ l2) and rewrite (~l1 v ~l2) clauses\n  \
         def-xor <v1> <v2>            Commit ER Tseitin def z <-> (v1 ^ v2) and compress XOR-pair clauses\n  \
         def-ite <c> <t> <e>          Commit 3-input ER ITE def z <-> ITE(c,t,e) and compress ITE-pair clauses\n  \
         bva <l1> <l2> [l3 ...]       Commit one-sided Bounded Variable Addition on complete biclique L x R\n  \
         resolve <v> [max_res]        Commit manual single-variable Davis-Putnam / BVE elimination of <v>\n  \
         split <rule> [idx]           Commit a built-in SplitRule (sp-cube4|sp-tau4|up-big|big-ms|...) and enter branch idx\n  \
         branch <c1> | <c2> ...       Commit manual cubes (e.g. 'branch 12 17 | 12 -17 | -12')\n  \
         eqsplit <v1> <v2>            Commit manual equivalence/parity cut (v2 := +v1 | v2 := -v1)\n  \
         xorsplit <v1> <v2> [v3 ...]  Commit generalized k-XOR parity partition (even | odd; k>=2)\n  \
         card-split <l1..lk> <= <b>   Commit cardinality partition (sum<=b | sum>=b+1)\n  \
         clausesplit <l1> [l2 ...]    Commit semantic clause cut (F /\\ (l1 v ... v lk) | F[~l1 ... ~lk])\n  \
         split LIT recurse NAME       End a policy with a recursive two-way literal split (inside eval-seq)\n  \
         eqsplit/xorsplit/clausesplit ... recurse NAME  Recursive structural split (parity, k-XOR, or clause cut)\n  \
         solve-leaf | solve           Finish with the bit solver (up to 22 variables) or native solver\n  \
         solo [on|off]                Disable native search and expose open branches\n  \
         macro NAME = STEPS | macros  Define or list session programs\n  \
         expand-seq STEPS             Preview concrete steps without committing or searching\n  \
         repeat N do STEP             Run STEP N times\n  \
         while EXPR do STEP           Repeat while EXPR holds; loop STEP runs until exit or fuel stop\n  \
         noop                         Zero-cost no-op step inside conditional or loop bodies\n  \
         if EXPR then A [else if ... else B] Compound predicates: and, or, not/!, (...), [!]has @SEL, METRIC OP X\n  \
         seq <c1> ; <c2> [; ...]      Commit multi-step rewrite/pass macro (@top-var|jw|bal-var|big-var|bve-var|bve-shrink|cut-var|wave|wave-var|er|bva|bridge|eq|sim-eq|xor3|xor3-miss, @split:<rule>)\n  \
         next                         Switch to next saved sibling branch on current frame\n  \
         ascend                       Walk up to nearest ancestor with remaining siblings and enter its next sibling\n  \
         path                         Show full ancestry stack from root to current frame\n  \
         siblings                     Show explored and remaining sibling branches on current frame\n  \
         diff [bookmark]              Structural diff vs bookmark (or previous step): bins, vars, equivs, shortened, XOR3\n  \
         eval-pass <name>             Counterfactual: pass <name> + autopilot (reports pass + downstream SolverCost)\n  \
         eval-add-clause [--rup] ...  Counterfactual: single clause/lemma + autopilot\n  \
         eval-del-clause [--rup] cid  Counterfactual: clause deletion + autopilot\n  \
         eval-res-pair <c1> <c2>      Counterfactual: single-pair resolution + autopilot\n  \
         eval-hbr [<l1> <l2>|all [N]] Counterfactual: Hyper-Binary Resolution + autopilot\n  \
         eval-bridge <l1> <l2>        Counterfactual: bipolar bridge compression + autopilot\n  \
         eval-assume <l1> [l2 ...]    Counterfactual: single-branch restriction + autopilot\n  \
         eval-subst <v> <lit>         Counterfactual: single-branch equivalence subst + autopilot\n  \
         eval-def-or <l1> <l2>        Counterfactual: ER Tseitin z <-> (l1 v l2) + autopilot\n  \
         eval-def-or1 <l1> <l2>       Counterfactual: one-sided ER OR + autopilot\n  \
         eval-def-and <l1> <l2>       Counterfactual: ER Tseitin z <-> (l1 /\\ l2) + autopilot\n  \
         eval-def-xor <v1> <v2>       Counterfactual: ER Tseitin z <-> (v1 ^ v2) + autopilot\n  \
         eval-def-ite <c> <t> <e>     Counterfactual: 3-input ER ITE + autopilot\n  \
         eval-bva <l1> <l2> [l3 ...]  Counterfactual: one-sided BVA biclique + autopilot\n  \
         model / verify-model / save-model FILE   Inspect the last verified policy witness\n  \
         registers / tables / table NAME [LO..HI] [--nonzero] [--top N]  Inspect final policy registers and dense tables\n  \
         sample-total N|off           Sample cumulative work at DFS boundaries\n  \
         sym-break A:B [C:D ...]      Verify permutation and break symmetry in seq\n  \
         portfolio --stats --keep=I:NAME ...   Retain one Solo cutoff\n  \
         int NAME = EXPR              Bind a checked integer in a sequence\n  \
         for I = A..B do STEP         Loop over inclusive bounds, up to 256 iterations\n  \
         registers                     Last evaluation banks and child feedback\n  \
         set path.NAME = EXPR / set search.NAME = EXPR (in seq)\n  \
         diff-policy A B [count=N] [align=dfs|path|residual]\n  \
         inspect-learning NAME [arm=path.arm register=search.NAME tail=N]\n  \
         trace-policy [N] NAME [from=I count=N only=FILTER guards=top|all tail=N]\n  \
         compare-policy NAME NAME ...   Independent matched searches\n  \
         compare-normalize [plain compact full]   Compare isolated reductions\n  \
         normalize STEP               Shared-board compact, scc and fixpoint macros\n  \
         sym-chain blocks=RxS A..B    Verify compact cycles and run t0 after each stage\n  \
         fallbacks                    Last policy fallback reasons\n  \
         audit-work                   Reconcile the last individual policy score\n  \
         portfolio [--stats] CALL:COST ...    Restart policies under combined budgets\n  \
         portfolio NAME P=1..5 budget=1000,5000   Restart a grid for each budget\n  \
         choicesplit @smallest-eo [order=natural|reverse|degree|least-constraining] recurse NAME (in eval-seq)\n  \
         sweep-param NAME P=1..10:1   Evaluate numeric macro arguments\n  \
         cutoff-cost COST|off, set-max-depth N, set-fuel CONTROL COMPUTE, set-hook-fuel [N|default], set-live-slots [N|default]\n  \
         checkpoints / checkpoint-info NAME / drop-checkpoint NAME\n  \
         save-checkpoint / load-checkpoint NAME FILE, resume-latest COST\n  \
         checkpoint NAME / resume NAME COST      Save or continue a Solo cutoff\n  \
         eval-seq <c1> ; <c2> [; ..]  Counterfactual: multi-step macro (supports @top-* selectors) + autopilot\n  \
         eval-resolve <v> [max_res]   Counterfactual: manual BVE resolve <v> + autopilot\n  \
         eval-split <rule>            Counterfactual: autopilot branches of <rule> and report total SolverCost\n  \
         eval-var <v>                 Counterfactual: autopilot 2-way split (+v | -v)\n  \
         eval-eq <v1> <v2>            Counterfactual: autopilot 2-var parity cut (v2 := +v1 | v2 := -v1)\n  \
         eval-xor3 <v1> <v2> <v3>     Counterfactual: autopilot 3-var XOR parity cut (even | odd)\n  \
         eval-xor <v1> <v2> [v3 ...]  Counterfactual: autopilot generalized k-XOR parity cut (even | odd)\n  \
         eval-card <l1..lk> <= <b>    Counterfactual: autopilot cardinality split (sum<=b | sum>=b+1)\n  \
         eval-clause <l1> [l2 ...]    Counterfactual: autopilot semantic clause cut (F /\\ C | F[~C])\n  \
         eval-branch <c1> | <c2>..    Counterfactual: autopilot manual disjoint cubes\n  \
         eval-all [on|off]            Toggle evaluating ALL branches on SAT (disables short-circuit bias)\n  \
         profile [auto|full|in-tree|low] Show/set reduction profile (auto=faithful root/in-tree)\n  \
         set-split [rule]             Show/set active SplitRule (sp-cube4|up-big|sp-tau4|big-ms|...)\n  \
         set-fl-reach [R|off|default] Show/set active FSS fl gate reach (default 75.0)\n  \
         set-fl-metric [raw|effective] Show/set FSS fl gate metric (raw=m2 | effective=Molloy-Reed m2_eff)\n  \
         set-ladder [spec|default]    Show/set active reduction ladder\n  \
         set-root-leaf [on|off]       Try the configured leaf limit before root reduction\n  \
         set-leaf-limit [N]           Show/set active bit_leaf_solve limit (0..={MAX_LEAF_LIMIT})\n  \
         cutoff [off|<cost>|<R>x]    Show/set SolverCost cutoff for eval-*/sweep counterfactuals\n  \
         sweep [K]                    Batch counterfactual: rank autopilot, built-in splitters & top-K vars\n  \
         sweep-ops [K]                Broad operator discovery sweep: vars + eq/clause/xor3/def-or/def-xor\n  \
         explain [auto|<rank>|<op>]   Pass-cost & decisive-pass breakdown (compare sweep rank #<N> vs autopilot)\n  \
         apply <rank> [branch_idx]    Commit ranked move #<N> from last sweep/sweep-ops directly\n  \
         autopilot                    Finish current formula with configured native solver and report SolverCost\n  \
         undo [N|all]                 Pop N frames (default 1, or all back to step 0)\n  \
         mark <name> | goto <name>    Save or restore a named formula snapshot (list with marks)\n  \
         save <path.cnf>              Write current formula to DIMACS file\n  \
         help | quit"
    );
}
