#!/usr/bin/env python3
"""Run E, Vampire and Twee on all "How to Specify It!" benchmarks.

usage: hts_run.py OUTDIR [--short 10] [--long 60] [--jobs 2] [--qc QC_100.jsonl,QC_10000.jsonl]

Pass 1: every (variant, property, prover) with the short limit.
Pass 2: every prover that gave no verified answer on a pair known to be
falsifiable (paper's spreadsheet, QuickCheck, or another prover) is rerun
with the long limit.  Pairs where the property holds only get pass 1: no
prover can produce a verified counterexample for them at any limit, so pass
1 is their soundness check.
"""
import argparse, concurrent.futures as cf, json, os, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from run_provers import run_one, HS2FOL

ROOT = os.path.join(HERE, "..", "benchmarks", "hts")
PROVERS = ["vampire", "twee", "E"]

ap = argparse.ArgumentParser()
ap.add_argument("outdir")
ap.add_argument("--short", type=int, default=10)
ap.add_argument("--long", type=int, default=60)
ap.add_argument("--jobs", type=int, default=2)
ap.add_argument("--qc", default="")
ap.add_argument("--variants", default="0,1,2,3,4,5,6,7,8")
ap.add_argument("--spec", default="Spec.hs", help="property file in each variant directory (e.g. SpecGen.hs)")
ap.add_argument("--no-paper", action="store_true",
                help="do not treat the paper's failures as evidence of falsifiability for pass 2")
ap.add_argument("--provers", default="vampire,twee,E",
                help="run only these provers; results of the others are kept from OUTDIR/provers.json")
ap.add_argument("--root", default=None, help="benchmark directory (default benchmarks/hts)")
ap.add_argument("--translate-flags", default="", help="extra options for hs2fol translate")
ap.add_argument("--evidence", default="", help="provers.json files of other runs on the same pairs (falsifiability evidence for pass 2)")
a = ap.parse_args()
if a.root:
    ROOT = os.path.abspath(a.root)

variants = ["v" + v for v in a.variants.split(",")]
paper = json.load(open(os.path.join(ROOT, "paper_mttf.json")))
qc_fail = set()
for f in filter(None, a.qc.split(",")):
    for line in open(f):
        r = json.loads(line)
        if r["cex"] > 0:
            qc_fail.add((r["variant"], r["prop"]))

props = {}
for v in variants:
    d = os.path.join(a.outdir, v)
    os.makedirs(os.path.join(d, "problems"), exist_ok=True)
    os.makedirs(os.path.join(d, "outputs"), exist_ok=True)
    tr = subprocess.run([HS2FOL, "translate", os.path.join(ROOT, v, a.spec), "-o", os.path.join(d, "problems")]
                        + a.translate_flags.split(),
                        stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    sys.stderr.write(tr.stderr.decode())
    props[v] = [os.path.basename(p)[:-2] for p in tr.stdout.decode().split()]

def run(job, limit):
    v, p, pv = job
    r = run_one(p, pv, os.path.join(a.outdir, v, "problems", p + ".p"), os.path.join(a.outdir, v), limit)
    r["variant"], r["limit"] = v, limit
    return r

def batch(jobs, limit):
    out = []
    with cf.ThreadPoolExecutor(max_workers=a.jobs) as ex:
        for r in ex.map(lambda j: run(j, limit), jobs):
            print("%-3s %-28s %-8s %3ds %6.1fs  %-10s %s" % (r["variant"], r["prop"], r["prover"], limit, r["time"],
                  r["verified"] or "-", r["counterexample"] or ""), flush=True)
            out.append(r)
    return out

RUN = a.provers.split(",")
res = {}
old = os.path.join(a.outdir, "provers.json")
if os.path.exists(old):
    for r in json.load(open(old)):
        if r["prover"] not in RUN:
            res[(r["variant"], r["prop"], r["prover"])] = r
for r in batch([(v, p, pv) for v in variants for p in props[v] for pv in RUN], a.short):
    res[(r["variant"], r["prop"], r["prover"])] = r
json.dump(list(res.values()), open(os.path.join(a.outdir, "provers.json"), "w"), indent=1)

evid = set()
for f in filter(None, a.evidence.split(",")):
    for r in json.load(open(f)):
        if r.get("verified") == "VERIFIED":
            evid.add((r["variant"], r["prop"]))

def falsifiable(v, p):
    if (v, p) in evid:
        return True
    return (not a.no_paper and (paper.get(p, {}).get(v, 0) or 0) > 0) or (v, p) in qc_fail or \
        any(res.get((v, p, pv), {}).get("verified") == "VERIFIED" for pv in PROVERS)

again = [(v, p, pv) for v in variants for p in props[v] for pv in RUN
         if falsifiable(v, p) and res[(v, p, pv)]["verified"] != "VERIFIED"]
print("pass 2: %d runs with %ds" % (len(again), a.long), flush=True)
for r in batch(again, a.long):
    res[(r["variant"], r["prop"], r["prover"])] = r
json.dump(list(res.values()), open(os.path.join(a.outdir, "provers.json"), "w"), indent=1)
