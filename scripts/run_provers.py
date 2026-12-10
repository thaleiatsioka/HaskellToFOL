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
import random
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
    # E with strategy scheduling instead of a single auto-selected strategy
    "E_sched": lambda f, t: ["eprover", "--auto-schedule", "--conjectures-are-questions", "--answers=1",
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


def shuffled(problem, outdir, prop, k):
    """Copy of the problem with the axioms in a random order (seed k);
    the conjecture stays last."""
    lines = open(problem).read().splitlines()
    ax = [l for l in lines if l.startswith("fof(") and ", axiom," in l]
    rest = [l for l in lines if not (l.startswith("fof(") and ", axiom," in l)]
    random.Random(k).shuffle(ax)
    path = os.path.join(outdir, "problems", "shuffled", "%s.s%d.p" % (prop, k))
    with open(path, "w") as f:
        f.write("\n".join(ax + rest) + "\n")
    return path


RULES_DIR = None   # set with --logical-eq: problems with the equality equations, used for mapping back


def run_one(prop, prover, problem, outdir, timeout, order="default"):
    tag = "" if order == "default" else "." + order
    out_path = os.path.join(outdir, "outputs", "%s%s.%s.out" % (prop, tag, prover))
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
    res = {"prop": prop, "prover": prover, "order": order, "time": round(elapsed, 2), "timeout": timed_out}
    # map back to Haskell and verify
    extra = ["--rules", os.path.join(RULES_DIR, prop + ".p")] if RULES_DIR else []
    c = subprocess.run([HS2FOL, "cex", problem, out_path, "--prover", prover] + extra,
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=300)
    cout = c.stdout.decode("utf-8", "replace")
    m = re.search(r"HS2FOL-CEX: (.*)", cout)
    res["counterexample"] = m.group(1) if m else None
    m = re.search(r"HS2FOL-VERIFY: (\S+)(.*)", cout)
    res["verified"] = m.group(1) if m else None
    res["verify_detail"] = m.group(2).strip()[:300] if m else None
    m = re.search(r"HS2FOL-RESULT: NO-ANSWER (.*)", cout)
    res["no_answer"] = m.group(1) if m else None
    m = re.search(r"HS2FOL-RESULT: ILL-TYPED (.*)", cout)
    res["ill_typed"] = m.group(1) if m else None
    m = re.search(r"HS2FOL-CEX-TOTAL: (.*)", cout)
    res["counterexample_total"] = m.group(1) if m else None
    res["bindings"] = re.findall(r"^  (\S+) = (.*)$", cout, re.M)
    m = re.search(r"HS2FOL-ALTERNATIVES: (\d+)", cout)
    res["alternatives"] = int(m.group(1)) if m else 1
    return res


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("bench")
    ap.add_argument("outdir")
    ap.add_argument("--timeout", type=int, default=60)
    ap.add_argument("--jobs", type=int, default=2)
    ap.add_argument("--only", default="")
    ap.add_argument("--provers", default="vampire,twee,E")
    ap.add_argument("--translate-flags", default="",
                    help="extra options for hs2fol translate, e.g. --poly-eq")
    ap.add_argument("--shuffles", type=int, default=0,
                    help="also run each falsifiable property on N random axiom orders")
    a = ap.parse_args()

    os.makedirs(os.path.join(a.outdir, "problems"), exist_ok=True)
    os.makedirs(os.path.join(a.outdir, "outputs"), exist_ok=True)
    os.makedirs(os.path.join(a.outdir, "problems", "shuffled"), exist_ok=True)
    tr = subprocess.run([HS2FOL, "translate", a.bench, "-o", os.path.join(a.outdir, "problems")]
                        + a.translate_flags.split(),
                        stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    sys.stderr.write(tr.stderr.decode())
    if "--logical-eq" in a.translate_flags.split():
        global RULES_DIR
        RULES_DIR = os.path.join(a.outdir, "problems_rules")
        os.makedirs(RULES_DIR, exist_ok=True)
        subprocess.run([HS2FOL, "translate", a.bench, "-o", RULES_DIR], check=True,
                       stdout=subprocess.DEVNULL)
    exp, isa = expectations(a.bench)
    props = [p for p in exp if os.path.exists(os.path.join(a.outdir, "problems", p + ".p"))]
    if a.only:
        props = [p for p in props if p in a.only.split(",")]
    provers = a.provers.split(",")

    jobs = [(p, pr, os.path.join(a.outdir, "problems", p + ".p"), "default") for p in props for pr in provers]
    for p in props:
        if exp.get(p) == "counterexample":
            for k in range(a.shuffles):
                sp = shuffled(os.path.join(a.outdir, "problems", p + ".p"), a.outdir, p, k)
                jobs += [(p, pr, sp, "s%d" % k) for pr in provers]
    results = []
    with cf.ThreadPoolExecutor(max_workers=a.jobs) as ex:
        futs = {ex.submit(run_one, p, pr, f, a.outdir, a.timeout, o): (p, pr) for p, pr, f, o in jobs}
        for fu in cf.as_completed(futs):
            r = fu.result()
            r["expect"] = exp.get(r["prop"])
            r["isabelle"] = isa.get(r["prop"])
            results.append(r)
            print("%-28s %-8s %-7s %6.1fs  %-12s %s" % (r["prop"], r["prover"], r["order"], r["time"],
                  r["verified"] or "-", r["counterexample"] or r["no_answer"] or ""), flush=True)

    results.sort(key=lambda r: (props.index(r["prop"]), provers.index(r["prover"]), r["order"]))
    path = os.path.join(a.outdir, "provers.json")
    old = []
    if a.only and os.path.exists(path):
        old = [r for r in json.load(open(path)) if r["prop"] not in props or r["prover"] not in provers]
    json.dump(old + results, open(path, "w"), indent=1)


if __name__ == "__main__":
    main()
