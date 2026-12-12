#!/usr/bin/env python3
"""Run E with LPO, (a) with E's own precedence and (b) with the precedence
that follows the Haskell program (scripts/precedence.py), on the Isabelle
suite (all 49 properties) and the falsifiable pairs of the "How to Specify
It!" suite.  Every answer is mapped back and checked in GHC.

usage: e_precedence.py OUTDIR [--timeout 60]
Results: OUTDIR/e_precedence.json
"""
import argparse
import concurrent.futures as cf
import json
import os
import re
import subprocess
import time

HERE = os.path.dirname(os.path.abspath(__file__))
H = os.path.join(HERE, "..")
HS2FOL = os.path.join(H, "bin", "hs2fol")

ap = argparse.ArgumentParser()
ap.add_argument("outdir")
ap.add_argument("--timeout", type=int, default=60)
a = ap.parse_args()
os.makedirs(os.path.join(a.outdir, "outputs"), exist_ok=True)

problems = []   # (suite, id, path)
for f in sorted(os.listdir(os.path.join(H, "results", "isabelle", "problems"))):
    if f.endswith(".p"):
        problems.append(("isabelle", f[:-2], os.path.join(H, "results", "isabelle", "problems", f)))
for v, p in json.load(open(os.path.join(H, "results", "hts_analysis", "falsifiable.json"))):
    problems.append(("hts", "%s.%s" % (v, p), os.path.join(H, "results", "hts", v, "problems", p + ".p")))

BASE = ["eprover", "--auto", "--conjectures-are-questions", "--answers=1"]


def precedence(path):
    return subprocess.run(["python3", os.path.join(HERE, "precedence.py"), path],
                          stdout=subprocess.PIPE, check=True).stdout.decode().strip()


CONFIGS = {
    "E_lpo": lambda path: BASE + ["--term-ordering=LPO4"],
    "E_lpo_haskell": lambda path: BASE + ["--term-ordering=LPO4", "--precedence=" + precedence(path)],
}

jobs = [(s, i, path, c) for (s, i, path) in problems for c in CONFIGS]


def run(job):
    suite, ident, path, conf = job
    out = os.path.join(a.outdir, "outputs", "%s.%s.%s.out" % (suite, ident, conf))
    cmd = CONFIGS[conf](path) + ["--cpu-limit=%d" % a.timeout, path]
    t0 = time.time()
    try:
        r = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           timeout=a.timeout + 5).stdout.decode("utf-8", "replace")
    except subprocess.TimeoutExpired:
        r = "TIMEOUT"
    t = time.time() - t0
    open(out, "w").write(r)
    res = {"suite": suite, "id": ident, "config": conf, "time": round(t, 2), "problem": path, "output": out}
    m = re.search(r"SZS status (\w+)", r)
    res["status"] = m.group(1) if m else ("TIMEOUT" if r == "TIMEOUT" else "error: " + r[-300:])
    c = subprocess.run([HS2FOL, "cex", path, out, "--prover", "E"], stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, timeout=900).stdout.decode("utf-8", "replace")
    m = re.search(r"HS2FOL-CEX: (.*)", c)
    res["counterexample"] = m.group(1) if m else None
    m = re.search(r"HS2FOL-VERIFY: (\S+)", c)
    res["verified"] = m.group(1) if m else None
    m = re.search(r"HS2FOL-RESULT: ILL-TYPED (.*)", c)
    res["ill_typed"] = m.group(1) if m else None
    print("%-8s %-40s %-14s %6.2fs %s" % (suite, ident, conf, t, res["verified"] or res["status"]), flush=True)
    return res


with cf.ThreadPoolExecutor(2) as ex:
    results = list(ex.map(run, jobs))
json.dump(results, open(os.path.join(a.outdir, "e_precedence.json"), "w"), indent=1)
print("done", flush=True)
