#!/usr/bin/env python3
"""Compare two guard encodings (--guards aux vs --guards conditional) on the
falsifiable pairs of the "How to Specify It!" suite.

usage: hts_guards.py OUTDIR [--timeout 60] [--provers vampire,E,twee]

For each falsifiable (version, property) pair and each prover, the two
encodings run at the same time, each pinned to its own core (cores swapped
from pair to pair); then every answer is mapped back and checked in GHC.
Results: OUTDIR/guards.json.
"""
import argparse
import concurrent.futures as cf
import json
import os
import re
import subprocess
import sys
import threading

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from run_provers import PROVERS  # noqa: E402
from timing import run_prover     # noqa: E402

H = os.path.join(HERE, "..")
HS2FOL = os.path.join(H, "bin", "hs2fol")
ENC = {"aux": ["--guards", "aux"], "conditional": ["--guards", "conditional"]}

ap = argparse.ArgumentParser()
ap.add_argument("outdir")
ap.add_argument("--timeout", type=int, default=60)
ap.add_argument("--provers", default="vampire,E,twee")
ap.add_argument("--pairs", default=os.path.join(H, "results", "hts_analysis", "falsifiable.json"))
a = ap.parse_args()

pairs = [tuple(x) for x in json.load(open(a.pairs))]
variants = sorted({v for v, _ in pairs})
for enc, flags in ENC.items():
    for v in variants:
        d = os.path.join(a.outdir, enc, v, "problems")
        os.makedirs(d, exist_ok=True)
        os.makedirs(os.path.join(a.outdir, enc, v, "outputs"), exist_ok=True)
        props = [p for (w, p) in pairs if w == v]
        args = [HS2FOL, "translate", os.path.join(H, "benchmarks", "hts", v, "Spec.hs"), "-o", d] + flags
        for p in props:
            args += ["--prop", p]
        subprocess.run(args, check=True, stdout=subprocess.DEVNULL)

results = []
log = open(os.path.join(a.outdir, "guards.log"), "a")
i = 0
for v, p in pairs:
    for pv in a.provers.split(","):
        res = {}

        def one(enc, core):
            prob = os.path.join(a.outdir, enc, v, "problems", p + ".p")
            out = os.path.join(a.outdir, enc, v, "outputs", "%s.%s.out" % (p, pv))
            wall, cpu, to = run_prover(PROVERS[pv](prob, a.timeout), core, a.timeout, out)
            res[enc] = {"variant": v, "prop": p, "prover": pv, "encoding": enc, "time": wall,
                        "cpu": cpu, "timeout": to, "problem": prob, "output": out}
        ts = [threading.Thread(target=one, args=(enc, (i + k) % 2)) for k, enc in enumerate(ENC)]
        for t in ts:
            t.start()
        for t in ts:
            t.join()
        i += 1
        results += [res["aux"], res["conditional"]]
        line = "%s %-30s %-8s aux %6.2fs  cond %6.2fs" % (v, p, pv, res["aux"]["time"], res["conditional"]["time"])
        print(line, flush=True)
        log.write(line + "\n")
        log.flush()
        json.dump(results, open(os.path.join(a.outdir, "guards.json"), "w"), indent=1)


def map_back(r):
    c = subprocess.run([HS2FOL, "cex", r["problem"], r["output"], "--prover", r["prover"]],
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=900).stdout.decode("utf-8", "replace")
    m = re.search(r"HS2FOL-CEX: (.*)", c)
    r["counterexample"] = m.group(1) if m else None
    m = re.search(r"HS2FOL-VERIFY: (\S+)", c)
    r["verified"] = m.group(1) if m else None
    m = re.search(r"HS2FOL-RESULT: ILL-TYPED (.*)", c)
    r["ill_typed"] = m.group(1) if m else None
    m = re.search(r"HS2FOL-RESULT: NO-ANSWER (.*)", c)
    r["no_answer"] = m.group(1) if m else None
    return r


with cf.ThreadPoolExecutor(2) as ex:
    results = list(ex.map(map_back, results))
json.dump(results, open(os.path.join(a.outdir, "guards.json"), "w"), indent=1)
print("done", flush=True)
