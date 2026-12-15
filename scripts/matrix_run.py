#!/usr/bin/env python3
"""The full prover x configuration x encoding matrix on all benchmarks.

usage: matrix_run.py OUTDIR [--bench isabelle,hts,hts_int,tip] [--guards aux,cond]
                            [--intenc axioms,builtin] [--configs ...] [--limit 60]
                            [--jobs 2] [--true-pairs] [--dry]

Benchmarks (falsifiable pairs only, unless --true-pairs):
  isabelle  benchmarks/isabelle/Isabelle.hs, the 40 properties marked @expect counterexample
  hts       Hughes' BST (benchmarks/hts, Nat keys/values), the 92 pairs of
            results/hts_analysis/falsifiable.json
  hts_int   the same with Int keys/values (benchmarks/hts_int), Int encoded
            with --int-axioms or --int-builtin (Vampire only)
  tip       all 68 TIP false properties (benchmarks/tip/PROPS); the 32 that
            use Int (benchmarks/tip_int/PROPS) in both Int encodings
Encodings: --guards aux (default of hs2fol) or --guards conditional.
Configurations: vampire (KBO), vampire_lpo, vampire_noqa (no answer
extraction), E (--auto), E_lpo (LPO4, E's precedence), E_lpo_haskell (LPO4,
precedence from the Haskell call graph), E_noq (no answer extraction), twee.
Default (bottom-up) axiom order.  Results: OUTDIR/results.jsonl, one line
per run (rerunning skips finished runs).
"""
import argparse, concurrent.futures as cf, json, os, re, subprocess, threading, time
HERE = os.path.dirname(os.path.abspath(__file__)); H = os.path.abspath(os.path.join(HERE, ".."))
HS2FOL = os.path.join(H, "bin", "hs2fol")

ap = argparse.ArgumentParser()
ap.add_argument("outdir")
ap.add_argument("--bench", default="isabelle,hts,hts_int,tip")
ap.add_argument("--guards", default="aux,cond")
ap.add_argument("--intenc", default="axioms,builtin")
ap.add_argument("--configs", default="vampire,vampire_lpo,vampire_noqa,E,E_lpo,E_lpo_haskell,E_noq,twee")
ap.add_argument("--limit", type=int, default=60)
ap.add_argument("--jobs", type=int, default=2)
ap.add_argument("--true-pairs", action="store_true", help="run the pairs without a counterexample instead")
ap.add_argument("--dry", action="store_true")
a = ap.parse_args()
OUT = os.path.abspath(a.outdir)

_prec = {}
def prec(path):
    if path not in _prec:
        _prec[path] = subprocess.run(["python3", os.path.join(HERE, "precedence.py"), path],
                                     stdout=subprocess.PIPE).stdout.decode().strip()
    return _prec[path]

VQA = ["--mode", "casc", "--question_answering", "plain", "--proof", "tptp"]
EQA = ["--conjectures-are-questions", "--answers=1"]
CONFIGS = {   # name: (prover family for `hs2fol cex`, answers?, command)
    "vampire":       ("vampire", True,  lambda f, t: ["vampire", f] + VQA + ["-t", str(t)]),
    "vampire_lpo":   ("vampire", True,  lambda f, t: ["vampire", f] + VQA + ["-t", str(t), "--term_ordering", "lpo"]),
    "vampire_noqa":  ("vampire", False, lambda f, t: ["vampire", f, "--mode", "casc", "-t", str(t)]),
    "E":             ("E",       True,  lambda f, t: ["eprover", "--auto"] + EQA + ["--cpu-limit=%d" % t, f]),
    "E_lpo":         ("E",       True,  lambda f, t: ["eprover", "--auto", "--term-ordering=LPO4"] + EQA + ["--cpu-limit=%d" % t, f]),
    "E_lpo_haskell": ("E",       True,  lambda f, t: ["eprover", "--auto", "--term-ordering=LPO4", "--precedence=" + prec(f)] + EQA + ["--cpu-limit=%d" % t, f]),
    "E_noq":         ("E",       False, lambda f, t: ["eprover", "--auto", "--cpu-limit=%d" % t, f]),
    "twee":          ("twee",    True,  lambda f, t: ["twee", f]),
}
GFLAGS = {"aux": [], "cond": ["--guards", "conditional"]}
IFLAGS = {"-": [], "axioms": ["--int-axioms"], "builtin": ["--int-builtin"]}

def translate(src, rel, intenc, guards):
    d = os.path.join(OUT, rel, intenc, guards)
    pd = os.path.join(d, "problems")
    if not os.path.isdir(pd) or not os.listdir(pd):
        os.makedirs(pd, exist_ok=True)
        subprocess.run([HS2FOL, "translate", src, "-o", pd] + IFLAGS[intenc] + GFLAGS[guards],
                       stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    os.makedirs(os.path.join(d, "outputs"), exist_ok=True)
    return d

# ---- the pairs: (bench, id, src, rel, prop, falsifiable, int?) ----------------
pairs = []
isa = os.path.join(H, "benchmarks", "isabelle", "Isabelle.hs")
lines = open(isa).read().splitlines()
for i, l in enumerate(lines):
    m = re.match(r"--\s*@expect\s+(\S+)\s*$", l.strip())
    if m:
        p = next(re.match(r"(prop_\w+)\s*::", x).group(1) for x in lines[i + 1:] if re.match(r"prop_\w+\s*::", x))
        pairs.append(("isabelle", p, isa, "isabelle", p, m.group(1) == "counterexample", False))
fals = {tuple(x) for x in json.load(open(os.path.join(H, "results", "hts_analysis", "falsifiable.json")))}
for b, d, isint in [("hts", "hts", False), ("hts_int", "hts_int", True)]:
    for v in range(9):
        src = os.path.join(H, "benchmarks", d, "v%d" % v, "Spec.hs")
        for p in re.findall(r"^(prop_\w+)\s*::", open(src).read(), re.M):
            pairs.append((b, "v%d.%s" % (v, p), src, os.path.join(b, "v%d" % v), p, ("v%d" % v, p) in fals, isint))
intip = {l.split()[0] for l in open(os.path.join(H, "benchmarks", "tip_int", "PROPS")) if l.strip() and not l.startswith("#")}
for l in open(os.path.join(H, "benchmarks", "tip", "PROPS")):
    x = l.split("#")[0].split()
    if x:
        name, srcf, prop = x
        pairs.append(("tip", name, os.path.join(H, "benchmarks", "tip", srcf),
                      os.path.join("tip", os.path.splitext(srcf)[0]), prop, True, name in intip))

# ---- jobs ----------------------------------------------------------------------
RES = os.path.join(OUT, "results.jsonl")
done = set()
if os.path.exists(RES):
    for l in open(RES):
        r = json.loads(l)
        done.add((r["bench"], r["intenc"], r["guards"], r["config"], r["id"]))
lock = threading.Lock()

jobs = []
benches = a.bench.split(","); guardss = a.guards.split(","); confs = a.configs.split(",")
for (b, ident, src, rel, prop, f, isint) in pairs:
    if b not in benches or f == a.true_pairs:
        continue
    for ienc in (a.intenc.split(",") if isint else ["-"]):
        for g in guardss:
            for c in confs:
                if ienc == "builtin" and not c.startswith("vampire"):
                    continue
                if (b, ienc, g, c, ident) not in done:
                    jobs.append((b, ident, src, rel, prop, ienc, g, c))
print("== %d jobs" % len(jobs), flush=True)
if a.dry:
    raise SystemExit

def run(job):
    b, ident, src, rel, prop, ienc, g, c = job
    fam, answers, cmd = CONFIGS[c]
    with lock:
        d = translate(src, rel, ienc, g)
    f = os.path.join(d, "problems", prop + ".p")
    res = {"bench": b, "id": ident, "intenc": ienc, "guards": g, "config": c, "limit": a.limit,
           "status": "untranslated", "verified": None, "time": 0}
    if os.path.exists(f):
        out = os.path.join(d, "outputs", "%s.%s.out" % (prop, c))
        t0 = time.time()
        try:
            o = subprocess.run(cmd(f, a.limit), stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                               timeout=a.limit + 3).stdout.decode("utf-8", "replace")
        except subprocess.TimeoutExpired as e:
            o = (e.stdout or b"").decode("utf-8", "replace") + "\nHS2FOL-RUNNER: TIMEOUT\n"
        res["time"] = round(time.time() - t0, 2)
        m = re.search(r"SZS status (\w+)", o) or re.search(r"^RESULT: (\w+)", o, re.M)
        res["status"] = m.group(1) if m else "none"
        proved = res["status"] in ("Theorem", "Unsatisfiable")
        if proved:
            open(out, "w").write(o)
        if answers and proved:
            try:
                cx = subprocess.run([HS2FOL, "cex", f, out, "--prover", fam], stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT, timeout=300).stdout.decode("utf-8", "replace")
            except subprocess.TimeoutExpired:
                cx = ""
            m = re.search(r"HS2FOL-VERIFY: (\S+)", cx); res["verified"] = m.group(1) if m else None
            m = re.search(r"HS2FOL-CEX: (.*)", cx); res["cex"] = m.group(1)[:400] if m else None
    with lock:
        with open(RES, "a") as fh:
            fh.write(json.dumps(res) + "\n")
        print("%-8s %-7s %-4s %-38s %-13s %6.2fs %-12s %s" % (b, ienc, g, ident, c, res["time"],
              res["status"], res["verified"] or ""), flush=True)

with cf.ThreadPoolExecutor(a.jobs) as ex:
    list(ex.map(run, jobs))
print("done", flush=True)
