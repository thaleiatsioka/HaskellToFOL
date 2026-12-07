#!/usr/bin/env python3
"""Run provers on the TIP false properties that involve Int (benchmarks/tip_int).

usage: tip_run.py OUTDIR [--provers vampire] [--timeout 60] [--jobs 2]
                         [--translate-flags "--poly-eq --int-builtin"]

Every property listed in benchmarks/tip_int/PROPS is false (TIP's false/
directory: benchmarks for counterexample finders).  Results: OUTDIR/provers.json.
"""
import argparse, concurrent.futures as cf, json, os, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from run_provers import run_one, HS2FOL

ROOT = os.path.join(HERE, "..", "benchmarks", "tip_int")
ap = argparse.ArgumentParser()
ap.add_argument("outdir")
ap.add_argument("--provers", default="vampire")
ap.add_argument("--timeout", type=int, default=60)
ap.add_argument("--jobs", type=int, default=2)
ap.add_argument("--translate-flags", default="--poly-eq --int-builtin")
a = ap.parse_args()

jobs = []
for line in open(os.path.join(ROOT, "PROPS")):
    line = line.split("#")[0].split()
    if not line:
        continue
    tipname, src, prop = line
    d = os.path.join(a.outdir, os.path.splitext(src)[0])
    os.makedirs(os.path.join(d, "problems"), exist_ok=True)
    os.makedirs(os.path.join(d, "outputs"), exist_ok=True)
    pfile = os.path.join(d, "problems", prop + ".p")
    if not os.path.exists(pfile):
        subprocess.run([HS2FOL, "translate", os.path.join(ROOT, src), "-o", os.path.join(d, "problems")]
                       + a.translate_flags.split(), stdout=subprocess.DEVNULL)
    for pv in a.provers.split(","):
        jobs.append((tipname, src, prop, pv, d, pfile))

def run(job):
    tipname, src, prop, pv, d, pfile = job
    if not os.path.exists(pfile):
        return {"tip": tipname, "file": src, "prop": prop, "prover": pv, "error": "translation failed"}
    r = run_one(prop, pv, pfile, d, a.timeout)
    r.update({"tip": tipname, "file": src, "expect": "counterexample"})
    return r

res = []
with cf.ThreadPoolExecutor(max_workers=a.jobs) as ex:
    for r in ex.map(run, jobs):
        print("%-40s %-8s %6.1fs  %-10s %s" % (r["tip"], r["prover"], r.get("time", 0),
              r.get("verified") or r.get("error") or "-", r.get("counterexample") or r.get("ill_typed") or ""), flush=True)
        res.append(r)
json.dump(res, open(os.path.join(a.outdir, "provers.json"), "w"), indent=1)
