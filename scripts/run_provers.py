#!/usr/bin/env python3
"""Run E, Vampire and Twee on every property of a benchmark file.

usage: run_provers.py BENCH.hs OUTDIR [--timeout 60] [--jobs 2] [--only prop,prop]

For each property:
  1. hs2fol translates it to OUTDIR/problems/<prop>.p
  2. each prover runs with the command lines below (wall-clock limit)
  3. hs2fol cex maps the answer back to Haskell and verifies it with GHC
Results go to OUTDIR/provers.json, raw outputs to OUTDIR/outputs/.
"""
import argparse
import concurrent.futures as cf
import json
import os
import re
import subprocess
import sys
import time

HERE = os.path.dirname(os.path.abspath(__file__))
HS2FOL = os.path.join(HERE, "..", "bin", "hs2fol")

PROVERS = {
    "vampire": lambda f, t: ["vampire", f, "--mode", "casc", "--question_answering", "plain",
                             "--proof", "tptp", "-t", str(t)],
    "twee":    lambda f, t: ["twee", f],
    "E":       lambda f, t: ["eprover", "--auto", "--conjectures-are-questions", "--answers=1",
                             "--cpu-limit=%d" % t, f],
}


def expectations(src):
    """@expect annotations: the line(s) above each prop_ signature."""
    exp, isa, cur, cur_isa = {}, {}, None, None
    for line in open(src):
        m = re.match(r"--\s*@expect\s+(\S+)", line)
        if m:
            cur = m.group(1)
        m = re.match(r"--\s*@isabelle\s+(.*)", line)
        if m:
            cur_isa = m.group(1).strip()
        m = re.match(r"(prop\w*)\s*::", line)
        if m:
            exp[m.group(1)] = cur
            isa[m.group(1)] = cur_isa
            cur, cur_isa = None, None
    return exp, isa


def run_one(prop, prover, problem, outdir, timeout):
    out_path = os.path.join(outdir, "outputs", "%s.%s.out" % (prop, prover))
    cmd = PROVERS[prover](problem, timeout)
    t0 = time.time()
    try:
        p = subprocess.run(cmd, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                           timeout=timeout + 2)
        out = p.stdout.decode("utf-8", "replace")
        timed_out = False
    except subprocess.TimeoutExpired as e:
        out = (e.stdout or b"").decode("utf-8", "replace")
        timed_out = True
    elapsed = time.time() - t0
    with open(out_path, "w") as f:
        f.write(out)
    res = {"prop": prop, "prover": prover, "time": round(elapsed, 2), "timeout": timed_out}
    # map back to Haskell and verify
    c = subprocess.run([HS2FOL, "cex", problem, out_path, "--prover", prover],
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=300)
    cout = c.stdout.decode("utf-8", "replace")
    m = re.search(r"HS2FOL-CEX: (.*)", cout)
    res["counterexample"] = m.group(1) if m else None
    m = re.search(r"HS2FOL-VERIFY: (\S+)(.*)", cout)
    res["verified"] = m.group(1) if m else None
    res["verify_detail"] = m.group(2).strip()[:300] if m else None
    m = re.search(r"HS2FOL-RESULT: NO-ANSWER (.*)", cout)
    res["no_answer"] = m.group(1) if m else None
    res["bindings"] = re.findall(r"^  (\S+) = (.*)$", cout, re.M)
    return res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("bench")
    ap.add_argument("outdir")
    ap.add_argument("--timeout", type=int, default=60)
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--only", default="")
    ap.add_argument("--provers", default="vampire,twee,E")
    a = ap.parse_args()

    os.makedirs(os.path.join(a.outdir, "problems"), exist_ok=True)
    os.makedirs(os.path.join(a.outdir, "outputs"), exist_ok=True)
    tr = subprocess.run([HS2FOL, "translate", a.bench, "-o", os.path.join(a.outdir, "problems")],
                        stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    sys.stderr.write(tr.stderr.decode())
    exp, isa = expectations(a.bench)
    props = [p for p in exp if os.path.exists(os.path.join(a.outdir, "problems", p + ".p"))]
    if a.only:
        props = [p for p in props if p in a.only.split(",")]
    provers = a.provers.split(",")

    jobs = [(p, pr) for p in props for pr in provers]
    results = []
    with cf.ThreadPoolExecutor(max_workers=a.jobs) as ex:
        futs = {ex.submit(run_one, p, pr, os.path.join(a.outdir, "problems", p + ".p"),
                          a.outdir, a.timeout): (p, pr) for p, pr in jobs}
        for fu in cf.as_completed(futs):
            r = fu.result()
            r["expect"] = exp.get(r["prop"])
            r["isabelle"] = isa.get(r["prop"])
            results.append(r)
            print("%-28s %-8s %6.1fs  %-12s %s" % (r["prop"], r["prover"], r["time"],
                  r["verified"] or "-", r["counterexample"] or r["no_answer"] or ""), flush=True)

    results.sort(key=lambda r: (props.index(r["prop"]), provers.index(r["prover"])))
    path = os.path.join(a.outdir, "provers.json")
    old = []
    if a.only and os.path.exists(path):
        old = [r for r in json.load(open(path)) if r["prop"] not in props or r["prover"] not in provers]
    json.dump(old + results, open(path, "w"), indent=1)


if __name__ == "__main__":
    main()
