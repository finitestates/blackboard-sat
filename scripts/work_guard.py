"""Deterministic budget gates and optional calibration. Wall time never gates CI."""
import argparse, itertools, json, random, subprocess, tempfile, statistics
from analyze_observatory import eval_cost

def run(binary,clauses,commands):
    with tempfile.NamedTemporaryFile('w') as f:
        n=max(abs(v) for c in clauses for v in c)
        f.write(f'p cnf {n} {len(clauses)}\n'+''.join(' '.join(map(str,c))+' 0\n' for c in clauses))
        f.flush()
        lines=subprocess.check_output([binary,'--pilot-solo','--json',f.name],input=commands+'\naudit-work\nquit\n',text=True,timeout=60)
    events=list(map(json.loads,lines.splitlines()))
    assert not any(e['event']=='error' for e in events),str(events)[-600:]
    assert next(e['consistent'] for e in events if e['event']=='audit_work')
    return next(e for e in events if e['event']=='eval_seq')

def cases():
    chain=[[1]]+[[-v,v+1] for v in range(1,20)]
    pairs=[[1,2],[3,4]]
    cube=list(itertools.product(*[(v,-v) for v in range(1,7)]))
    yield 'pass',chain,'eval-seq pass t0'
    yield 'leaf',cube,'eval-seq solve-leaf'
    yield 'sat',pairs,'eval-seq solve-leaf'
    yield 'factor',pairs,'macro leaf = solve-leaf\neval-seq factor recurse leaf'
    yield 'hook',cube,'macro leaf = solve-leaf\nmacro h = set search.x = last_child_nodes\neval-seq split 1 recurse leaf after h'
    yield 'sum',pairs,'eval-seq int a = sum(t,0,1023) ; solve-leaf'
    yield 'decay',pairs,'eval-seq set table.t[1023] = 10 ; decay table.t 1/2 ; solve-leaf'

def paired_inputs():
    """Hold active variables, unique clauses and literal volume fixed."""
    for width in (16, 128):
        rng = random.Random(41)
        rows = set()
        while len(rows) < 2000:
            start = 1 + width * rng.randrange(128 // width)
            rows.add(tuple(sorted(rng.sample(range(start, start + width), 3))))
        yield sorted(rows)


def counterfactuals(binary):
    clustered, spread = paired_inputs()
    for cs in (clustered, spread):
        assert len(set(itertools.chain.from_iterable(cs))) == 128
    def measure(cs, op):
        return run(binary, cs, 'eval-seq if has @top-' + op + ' then noop')
    low, high = [measure(cs, 'er') for cs in (clustered, spread)]
    assert low['total_work']['lit_r'] == high['total_work']['lit_r'] == 6000
    for key in ('bytes', 'wops'):
        assert high['total_work'][key] > low['total_work'][key]
    # Fixed binary edge count, different numbers of common neighbors.
    cycle = [[v, v % 128 + 1] for v in range(1, 129)]
    hubs = [[1 + i, j] for i in range(2) for j in range(3 + i*63, 66 + i*63)]
    hubs.extend([[3,4],[66,67]])
    assert len(hubs) == len(cycle)
    sparse, dense = [measure(cs, 'eq') for cs in (cycle, hubs)]
    assert dense['total_cost'] > sparse['total_cost']
    return [e['total_cost'] for e in (low, high, sparse, dense)]

def structured_calibration_clauses():
    """Structured CNF mixing binaries, AMO/EO cliques, XOR3 blocks, BVA pairs, and bridges."""
    clauses = []
    # 200 random 3-clauses + 30 XOR3 blocks + BVA pairs first so shortest-clause scanners
    # do non-trivial work before reaching the binary AMO/EO edges.
    rng = random.Random(41)
    for _ in range(200):
        clauses.append([x * rng.choice([-1, 1]) for x in rng.sample(range(1, 261), 3)])
    # 30 XOR3 blocks (vars 101..190)
    for g in range(30):
        a, b, c = 101 + g * 3, 102 + g * 3, 103 + g * 3
        clauses.extend([[a, b, -c], [a, -b, c], [-a, b, c], [-a, -b, -c]])
    # 40 BVA / bridge 3-clauses over vars 191..260
    for i in range(20):
        u, v = 191 + 2 * i, 192 + 2 * i
        for k in range(3):
            w = 231 + ((i + k) % 30)
            clauses.append([u, v, w])
            clauses.append([u, -v, w])
    # 20 disjoint EO cliques of size 5 (vars 1..100): ALO + pairwise AMO binaries
    for g in range(20):
        base = g * 5 + 1
        lits = list(range(base, base + 5))
        clauses.append(lits)
        for i in range(5):
            for j in range(i + 1, 5):
                clauses.append([-lits[i], -lits[j]])
    return clauses


def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('binary')
    ap.add_argument('--legacy',action='store_true')
    ap.add_argument('--calibrate',action='store_true')
    args=ap.parse_args()
    key='total_ticks' if args.legacy else 'total_cost'
    fixtures = list(cases())
    if not args.legacy:
        fixtures.append(("normalize", [[1],[-1,2]], "macro step = fixpoint compact ; if m2 > 0 then compact plain\neval-seq normalize step ; solve-leaf"))
        # Renamable-Horn parity check: native `pass horn` vs Pilot `solve-horn` on pure Horn & renamable-Horn.
        pure_horn = [[-1, -2, 3], [-2, 1], [-3, 2], [-1, 2]]
        ren_horn = [[1, 2, 3], [1, -2, -3], [-1, 2, -3], [1, 2, -3]]
        fixtures.append(("pass-horn", ren_horn, "eval-seq pass horn"))
        fixtures.append(("solve-horn", pure_horn, "eval-seq solve-horn"))
        # Selector cutoff boundaries (verify interruption & exact cost admission).
        struct_small = [[1,2,-3],[1,-2,3],[-1,2,3],[-1,-2,-3],[-1,-4],[-2,-4],[4,5,6],[5,6,7],[6,7,8],[7,8,4]]
        fixtures.append(("sel-cut", struct_small, "eval-seq if has @top-cut-var then solve-leaf else solve-leaf"))
        fixtures.append(("sel-bva", struct_small, "eval-seq if has @top-bva then solve-leaf else solve-leaf"))
        fixtures.append(("sel-eo", struct_small, "eval-seq if has @smallest-eo then solve-leaf else solve-leaf"))
    for name,cs,cmd in fixtures:
        full=run(args.binary,cs,cmd)
        c=full[key]
        assert full['complete']
        if not args.legacy:
            assert full['total_cost'] == eval_cost(full['total_work'], 'MemCost')
        print(json.dumps(dict(case=name,verdict=full['verdict'],**{key:c})))
        for limit in (1,5,10,50,c-1,c,c+1):
            row=run(args.binary,cs,('cutoff-total ' if args.legacy else 'cutoff-cost ')+str(limit)+'\n'+cmd)
            if args.legacy:
                print(json.dumps(dict(case=name,limit=limit,complete=row['complete'],**{key:row[key]})))
            else:
                assert row['complete']==(c<=limit),(name,c,limit,row['verdict'],row[key])
                assert not row['complete'] or row[key]<=limit
    if args.calibrate:
        print('ER clustered/spread and EQ cycle/hubs', counterfactuals(args.binary))
        rng=random.Random(41)
        rand_cs=[[x*rng.choice([-1,1]) for x in rng.sample(range(1,471),3)] for _ in range(2000)]
        selectors = ("@top-amo-var @top-eo-var @smallest-eo @tightest-eo @top-var @top-jw "
                     "@top-bal-var @top-big-var @top-bve-var @top-bve-shrink @top-cut-var "
                     "@top-wave @top-wave-var @top-er @top-eq @top-sim-eq @top-xor3 "
                     "@top-xor3-miss @top-bva @top-bridge @top-sym").split()
        selectors += ["@split:"+x for x in ('up-big big-ms sym-ms asymm-ms vanilla-ms polar-heavy sp-tau4 beam2-tau4 sp-cube4').split()]
        for label, cs in (("random-3sat", rand_cs), ("structured-mix", structured_calibration_clauses())):
            ratios={}
            for op in selectors:
                cmd=f'eval-seq if has {op} then noop'
                samples=[run(args.binary,cs,cmd) for _ in range(3)]
                ratios[op]=statistics.median(e[key]*1e6/max(e['selector_ns'],1) for e in samples)
            mid=statistics.median(ratios.values())
            lo, hi = min(ratios.values()), max(ratios.values())
            print(f"=== {label} calibration: median={round(mid,2)} cost/ms, spread={round(hi/max(lo,1e-9),2)}x (min={round(lo,2)}, max={round(hi,2)}) ===")
            for op,r in sorted(ratios.items(),key=lambda kv:kv[1]):
                print(op,round(r,2),'cost/ms','inspect' if r>10*mid or r<mid/10 else '')
        # Keep selectors on ternaries. Seed passes with binaries so FL builds watches.
        large = [[x*rng.choice([-1,1]) for x in rng.sample(range(1,11751),3)] for _ in range(50000)]
        for cs in (rand_cs, large):
            mixed = [c[:2] if i % 10 == 0 else c for i, c in enumerate(cs)]
            rates = {}
            for op in ("@split:vanilla-ms", "@top-eq", "@top-var", "@top-er", "@top-bva", "@top-xor3", "pass fl1", "pass vivify", "pass ssr"):
                cmd = f"eval-seq if has {op} then noop" if op.startswith("@") else f"eval-seq {op}"
                workload = cs if op.startswith("@") else mixed
                samples = [run(args.binary, workload, cmd) for _ in range(3)]
                if not args.legacy:
                    w = samples[0]["total_work"]
                    assert all(r["total_work"] == w for r in samples)
                    assert eval_cost(w, "MemCost", "work-v12-a") == samples[0][key]
                    if op in ("pass fl1", "pass vivify"):
                        assert w["watch_v"] > 0 and w["cl_j"] > 0
                    elif op == "pass ssr":
                        assert w["cl_j"] > 0
                    elif op == "@top-eq":
                        assert w["cl_s"] == w["cl_j"] == w["lit_r"] == 0
                    elif op == "@split:vanilla-ms":
                        assert w["cl_s"] == 0 and w["cl_j"] == 1
                    elif op in ("@top-bva", "@top-er", "@top-xor3"):
                        assert w["map_p"] > 0
                assert all(r[key] == samples[0][key] for r in samples)
                clock = "selector_ns" if op.startswith("@") else "wall_ns"
                rates[op] = statistics.median(r[key]*1e6/max(r[clock],1) for r in samples)
                print(len(cs), op, round(rates[op]), "cost/ms")
            print(len(cs), "spread", round(max(rates.values())/max(min(rates.values()),1e-9),2))
        # Both policies compute the number of clauses falsified by all-false.
        # Different traversal strategies. See tests/native_equivalence.rs for matched loops.
        native=run(args.binary,rand_cs,'eval-seq try try-model scratch 1..num_vars else set search.bad = model_unsat')
        pure=run(args.binary,rand_cs,'eval-seq int bad = 0 ; for i = 0..clause_count - 1 do { int sat = 0 ; for j = 0..clause_len(i) - 1 do { if clause_lit(i,j) < 0 then int sat = 1 } ; int bad = bad + 1 - sat } ; set search.bad = bad')
        for r in (native,pure):
            assert r['policy_profile']['registers']['search']['bad']==sum(all(l>0 for l in c) for c in rand_cs)
        ratio = pure[key] / native[key]
        print("Full Pilot scan / short-circuit Rust model check (different algorithms)", round(ratio,2))
if __name__=='__main__':
    main()
