#!/usr/bin/env python3
"""Extra runs for the comparison "witness vs. proof only" (results/PROOF_ONLY.md):
provers without answer extraction (only the SZS status counts), and Vampire
with LPO on the Isabelle suite (with answers, mapped back and checked).

usage: proof_only.py OUTDIR [--timeout 60]
"""
import argparse, concurrent.futures as cf, json, os, re, subprocess, time
HERE = os.path.dirname(os.path.abspath(__file__)); H = os.path.join(HERE, "..")
HS2FOL = os.path.join(H, "bin", "hs2fol")
ap = argparse.ArgumentParser(); ap.add_argument("outdir"); ap.add_argument("--timeout", type=int, default=60)
a = ap.parse_args(); os.makedirs(os.path.join(a.outdir, "outputs"), exist_ok=True)

isa = json.load(open(os.path.join(H, "results", "isabelle", "provers.json")))
isa_f = sorted({r["prop"] for r in isa if r["expect"] == "counterexample"})
problems = [("isabelle", p, os.path.join(H, "results", "isabelle", "problems", p + ".p")) for p in isa_f]
problems += [("hts", "%s.%s" % (v, p), os.path.join(H, "results", "hts", v, "problems", p + ".p"))
             for v, p in json.load(open(os.path.join(H, "results", "hts_analysis", "falsifiable.json")))]

def prec(path):
    return subprocess.run(["python3", os.path.join(HERE, "precedence.py"), path], stdout=subprocess.PIPE).stdout.decode().strip()

T = a.timeout
CONFIGS = {   # name: (command, answers?, suites)
    "vampire_noqa":        (lambda f: ["vampire", f, "--mode", "casc", "-t", str(T)], False, ("isabelle", "hts")),
    "E_noq":               (lambda f: ["eprover", "--auto", "--cpu-limit=%d" % T, f], False, ("isabelle", "hts")),
    "E_lpo_haskell_noq":   (lambda f: ["eprover", "--auto", "--term-ordering=LPO4", "--precedence=" + prec(f), "--cpu-limit=%d" % T, f], False, ("isabelle",)),
    "vampire_lpo":         (lambda f: ["vampire", f, "--mode", "casc", "--question_answering", "plain", "--proof", "tptp", "-t", str(T), "--term_ordering", "lpo"], True, ("isabelle",)),
}
jobs = [(s, i, f, c) for (s, i, f) in problems for c, (_, _, suites) in CONFIGS.items() if s in suites]

def run(job):
    s, i, f, c = job
    cmd, answers, _ = CONFIGS[c]
    out = os.path.join(a.outdir, "outputs", "%s.%s.%s.out" % (s, i, c))
    t0 = time.time()
    try:
        r = subprocess.run(cmd(f), stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=T + 5).stdout.decode("utf-8", "replace")
    except subprocess.TimeoutExpired:
        r = "TIMEOUT"
    t = time.time() - t0
    open(out, "w").write(r)
    m = re.search(r"SZS status (\w+)", r)
    res = {"suite": s, "id": i, "config": c, "time": round(t, 2), "status": m.group(1) if m else "none"}
    if answers:
        cc = subprocess.run([HS2FOL, "cex", f, out, "--prover", "vampire"], stdout=subprocess.PIPE, stderr=subprocess.STDOUT).stdout.decode()
        m = re.search(r"HS2FOL-VERIFY: (\S+)", cc); res["verified"] = m.group(1) if m else None
    print("%-8s %-36s %-18s %6.2fs %s %s" % (s, i, c, t, res["status"], res.get("verified", "")), flush=True)
    return res

with cf.ThreadPoolExecutor(2) as ex:
    res = list(ex.map(run, jobs))
json.dump(res, open(os.path.join(a.outdir, "proof_only.json"), "w"), indent=1)
print("done", flush=True)
