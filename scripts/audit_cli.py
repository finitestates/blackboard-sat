#!/usr/bin/env python3
"""Blackboard-SAT CLI and trace accounting regression checks. Run from the repository root.
Build first with cargo build --release --offline --bin blackboard_sat. No third-party Python modules.
Each FAIL identifies an invariant violated by the binary. Scheduling can vary.
"""
import argparse
import itertools
import json
from pathlib import Path
import subprocess
import tempfile
import sys

from analyze_observatory import load_trace


def audit(tmp, args):
    binary = args.binary.resolve()
    failures = []
    def check(name, ok, detail):
        print(f"{'PASS' if ok else 'FAIL'}  {name} | {detail}")
        if not ok:
            failures.append(name)

    def cnf(name, clauses):
        n = max(abs(l) for c in clauses for l in c)
        path = tmp / (name + ".cnf")
        path.write_text(f"p cnf {n} {len(clauses)}\n" +
                        "".join(" ".join(map(str,c))+" 0\n" for c in clauses))
        return path

    def run(*argv, commands=""):
        p = subprocess.run([binary, *map(str,argv)], input=commands, capture_output=True,
                           text=True, timeout=30, cwd=tmp)
        if p.returncode not in (0, 10, 20):
            raise RuntimeError(f"{argv} returned {p.returncode}\n{p.stderr}\n{p.stdout}")
        return p.stdout

    def pilot(f, commands, leaf=12):
        out = run("--pilot","--json",f,"--leaf-limit",leaf,commands=commands+"\nquit\n")
        return list(map(json.loads,out.splitlines()))

    def ev(rows,name):
        return [r for r in rows if r.get("event",r.get("type")) == name]

    def trace(label, *argv):
        path = tmp / (label+".jsonl")
        run(*argv,"--observe",path,"--obs-level","passes","--verify")
        rows = load_trace(path)["events"]
        if not rows or rows[-1]["type"] != "run_footer":
            raise RuntimeError(f"incomplete trace {label}")
        entered = sorted(e["node_path"] for e in ev(rows,"node_enter"))
        exited = sorted(e["node_path"] for e in ev(rows,"node_exit"))
        if entered != exited:
            raise RuntimeError(f"unbalanced node records in {label}")
        return rows

    tiny = cnf("one", [[1,2,3]])
    unit = cnf("unit", [[1]])
    wide = cnf("wide", [list(range(1,18))]+[[-i] for i in range(1,17)])
    for f in [wide, unit]:
        rows = pilot(f,"autopilot\neval-split vanilla-ms")
        a = ev(rows,"autopilot")[0]
        b = ev(rows,"eval_split")
        result = b[0]["verdict"] if b else "no evaluation"
        count = len(b[0]["cubes"]) if b else 0
        ok = result=="SAT" if f==wide else result in ("SAT","NO_PLAN","N/A") or bool(ev(rows,"error"))
        check(f"Pilot split coverage ({f.stem})", a["verdict"]=="SAT" and ok,
              f"autopilot={a['verdict']}, eval={result}, cubes={count}")
    r = pilot(tiny,"eval-all on\neval-var 1\ncutoff 1\neval-var 1\nsweep 1")
    full, partial = ev(r,"eval_var")
    check("all-branch completion", partial["verdict"]=="CUTOFF" or partial.get("complete") is False
          or partial["solver_cost"]==full["solver_cost"],
          f"full={full['solver_cost']}, limited={partial['solver_cost']}, verdict={partial['verdict']}")
    rank = [v for v in ev(r,"sweep")[0]["ranked"] if v["move"]=="var:1"]
    check("partial score excluded from ratios", not rank or rank[0].get("ratio") is None
          or rank[0]["solver_cost"]==full["solver_cost"], rank)
    r = pilot(tiny,"branch 1 | -1 2 | -1 -2\nnext\nnext")
    labels = [s["label"] for s in ev(r,"status")]
    check("next reaches third sibling", any("b2" in s for s in labels),labels)
    r = pilot(tiny,"pass full\nstatus",0)
    check("terminal pass cumulative cost", ev(r,"pass")[0]["cum_cost"]==ev(r,"status")[-1]["cum_cost"],
          [ev(r,"pass")[0]["cum_cost"],ev(r,"status")[-1]["cum_cost"]])
    r = pilot(tiny,"eval-split vanilla-ms",0)
    score = ev(r,"eval_split")[0]
    check("split total includes opening move", score["move_cost"]>0 and score["solver_cost"]==score["move_cost"]+score["downstream_cost"],
          f"nodes={score['nodes']}, cost={score['solver_cost']}")

    opts = ["--leaf-limit",0,"--ladder","none","--split","vanilla-ms"]
    pair = cnf("pair",[[1,2,3],[4,5,6]])
    one = trace("one",tiny,*opts)
    both = trace("pair",pair,*opts)
    p = one[-1]["space_closed"]
    expected = 1-(1-p)**2
    check("AND coverage after SAT", p==0.125 and abs(both[-1]["space_closed"]-expected)<1e-6,
          f"single={p}, pair={both[-1]['space_closed']}, expected={expected}")
    cost = [e["cum_work"]["ticks"] for e in both if "cum_work" in e]
    check("global serial clock never decreases",cost==sorted(cost),cost)
    ob = trace("bin",cnf("bin",[[1,2]]),"--leaf-limit",0)
    last = ev(ob,"pass_end")[-1]["after"]
    final = ev(ob,"node_exit")[-1]["state"]
    check("terminal snapshot agrees with last pass",last==final,
          f"bins={last['bins']} -> {final['bins']}")
    work = ob[-1]["total_work"]
    check("T0 SCC work recorded",work["ticks"]>0,
          f"ticks={work['ticks']}")

    signs = [[s*i for i,s in enumerate(row,1)] for row in itertools.product([1,-1],repeat=7)]
    u = cnf("all",signs)
    ts = [trace(f"u{n}",u,*opts,"--threads",n) for n in (1,2,4)]
    trees = [sorted((r["node_path"],r["formula_hash"]) for r in ev(t,"node_enter")) for t in ts]
    check("matched UNSAT control",trees[0]==trees[1]==trees[2] and
          all(t[-1]["verdict"]=="unsat" and t[-1]["space_closed"]==1 for t in ts),
          f"node counts={list(map(len,trees))}")
    vectors = [t[-1]["total_work"] for t in ts]
    check("same tree, same fuel ticks", vectors[0]==vectors[1]==vectors[2],
          f"1T/2T/4T ticks={[v['ticks'] for v in vectors]}")
    replay = ["--replay",u,tmp/"u1.jsonl","--at-node","0.b0","--counterfactual",*opts]
    cut = [trace(f"limit{n}",*replay,"--threads",n,"--cutoff",0) for n in (1,2)]
    check("zero budget before dispatch",all(t[-1]["nodes"]==0 for t in cut),
          f"1T/2T nodes={[t[-1]['nodes'] for t in cut]}")
    uncapped = trace("depth",*replay,"--threads",2)
    entry = ev(uncapped,"node_enter")[0]["depth"]
    exit_depth = ev(uncapped,"node_exit")[-1]["depth"]
    check("parallel replay entry/exit depth",entry==exit_depth,f"{entry} -> {exit_depth}")

    # One satisfying assignment. The only satisfying child under b0 may be stolen.
    sole = cnf("sole",[c for c in signs if c!=[-1,2,-3,-4,-5,-6,-7]])
    inversions = 0
    contradictions = set()
    unclosed = set()
    for i in range(args.trials):
        t = trace("race",sole,*opts,"--threads",2)
        if t[-1]["verdict"]!="sat":
            raise RuntimeError("incorrect main verdict on sole-model formula")
        inversions += sum(a["step"]>=b["step"] for a,b in zip(t,t[1:]))
        results = {e["node_path"]:e["outcome"] for e in ev(t,"node_exit")}
        unclosed.update(e["node_path"] for e in ev(t,"node_enter") if e["node_path"] not in results)
        for path, outcome in results.items():
            if outcome=="sat":
                parts = path.split(".")
                for k in range(1,len(parts)):
                    parent = ".".join(parts[:k])
                    if results.get(parent)=="unsat":
                        contradictions.add((parent,path))
    print(f"Scheduling sample of {args.trials} runs. A pass here cannot rule out a race.")
    check("JSONL step order",not inversions,f"{inversions} adjacent inversions")
    check("no SAT below UNSAT",not contradictions,sorted(contradictions)[:3])
    check("entered nodes get exit records",not unclosed,sorted(unclosed)[:5])

    recorded = ["--replay", tiny, tmp/"one.jsonl", "--at-node"]
    missing = run(*recorded, "0.b1")
    strict = subprocess.run([binary, *recorded, "0.b1", "--strict-replay"],
                            capture_output=True, text=True, cwd=tmp, timeout=30)
    verified = run(*recorded, "0.b0", "--strict-replay")
    check("strict replay requires evidence at every hop",
          "fully_verified=true" in verified and "reconstructed" in missing
          and "fully_verified=false" in missing and strict.returncode == 2, missing.strip())
    deep = trace("deep", "--replay", u, tmp/"u1.jsonl", "--at-node", "0.b0.b0",
                 "--counterfactual", "--threads", 2, *opts)
    depths = (ev(deep,"node_enter")[0]["depth"], ev(deep,"node_exit")[-1]["depth"])
    check("deep replay preserves the starting depth", depths == (2, 2), depths)
    zero = trace("zero", u, *opts, "--threads", 4, "--cutoff", 0)[-1]
    check("ordinary solve respects zero cutoff",
          zero["nodes"] == zero["total_work"]["ticks"] == 0
          and zero["verdict"] not in ("sat", "unsat"), zero["verdict"])
    rod = cnf("rod", [list(range(1,42))] + [[i] for i in range(1,42)])
    hit = trace("rod", rod, "--sat-rod", 8)
    report = ev(hit, "sat_rod")[0]
    check("SAT-rod visits, FL attempts and RFS nodes are distinct",
          report["hit"] and report["dfs_visits"] == 1 and report["fl_attempts"] == 0
          and hit[-1]["nodes"] == 0 and report["work_delta"] == hit[-1]["total_work"],
          f"visits={report['dfs_visits']}, nodes={hit[-1]['nodes']}")
    rewrites = pilot(tiny, "eval-def-or 1 2\neval-def-and 1 2\neval-def-xor 1 2\neval-resolve 1\neval-pass t0")
    records = [ev(rewrites, "eval_"+name)[0]
               for name in ("def_or", "def_and", "def_xor", "resolve", "pass")]
    check("Pilot scores include the opening rewrite or pass",
          all(e["complete"] and e["move_cost"] > 0 and
              e["solver_cost"] == e["move_cost"] + e["downstream_cost"] for e in records),
          [e["move_cost"] for e in records])

    nodes = tmp/"nodes.jsonl"
    run(u, *opts, "--threads", 4, "--observe", nodes, "--obs-level", "nodes")
    check("node-only trace reconciles with pass-level totals",
          load_trace(nodes)["footer"]["total_work"] == vectors[0], vectors[0]["ticks"])
    def analyze(*args):
        return subprocess.run([sys.executable, Path(__file__).with_name("analyze_observatory.py").resolve(), *args],
                              text=True, capture_output=True, timeout=30, check=True).stdout

    report = analyze(tmp/"u1.jsonl")
    check("pass and run denominators labelled", "%Pass" in report and "%Run" in report, "u1")
    other = tmp/"other.jsonl"
    def write_rows(rows):
        other.write_text("".join(json.dumps(row)+"\n" for row in rows))
    header = dict(one[0])
    header.pop("accounting_version")
    for label, rows in [("missing version", [header, *one[1:]]),
                        ("old version", [dict(header, accounting_version="work-v1"), *one[1:]]),
                        ("previous billing", [dict(header, accounting_version="work-v12-a"), *one[1:]]),
                        ("fuel-v1", [dict(header, accounting_version="fuel-v1"), *one[1:]]),
                        ("missing footer", one[:-1])]:
        write_rows(rows)
        report = analyze("--compare", tmp/"one.jsonl", other)
        check("incompatible ratios suppressed", "suppressed" in report and "B / A" not in report, label)
    invalid = dict(one[-1]["total_work"])
    invalid["ticks"] += 1
    write_rows([*one[:-1], dict(one[-1], total_work=invalid)])
    try:
        load_trace(other)
    except SystemExit as exc:
        rejected = "Work mismatch" in str(exc)
    else:
        rejected = False
    check("wrong footer total rejected", rejected, "ticks + 1")
    print(f"{len(failures)} failed checks. Related failures can share one cause.")
    return int(bool(failures))

if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--binary",type=Path,default=Path("target/release/blackboard_sat"))
    parser.add_argument("--trials",type=int,default=12,help="positive number of parallel SAT samples")
    args=parser.parse_args()
    if args.trials<1:
        parser.error("--trials must be positive")
    with tempfile.TemporaryDirectory() as d:
        raise SystemExit(audit(Path(d),args))
