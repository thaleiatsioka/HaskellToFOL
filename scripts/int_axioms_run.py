#!/usr/bin/env python3
"""All provers and configurations on the Int benchmarks with --int-axioms
(Int = IPos INat | INegSuc INat, equation-defined primitives).

usage: int_axioms_run.py OUTDIR [--short 10] [--long 60] [--sound 5] [--jobs 2]
                                [--configs a,b,...] [--phase falsifiable|sound|all]

Benchmarks: benchmarks/hts_int (9 versions x 44 properties; the 92 pairs of
results/hts_analysis/falsifiable.json have a counterexample) and
benchmarks/tip_int (32 false TIP properties).

Falsifiable pairs: every configuration, pass 1 at --short seconds; pass 2 at
--long seconds, for what pass 1 did not solve, for the --long-configs only
(two CPU cores: 14 configurations x 124 pairs at 60 s would take a day).
Pairs without a counterexample (hts only): --sound-configs at --sound
seconds; any answer there would be a translation bug (it would fail GHC
verification).

Results are appended to OUTDIR/results.jsonl (rerunning skips finished jobs).
"""
import argparse, concurrent.futures as cf, json, os, re, subprocess, sys, time, threading
HERE = os.path.dirname(os.path.abspath(__file__)); H = os.path.join(HERE, "..")
HS2FOL = os.path.join(H, "bin", "hs2fol")

ap = argparse.ArgumentParser()
ap.add_argument("outdir")
ap.add_argument("--short", type=int, default=10)
ap.add_argument("--long", type=int, default=60)
ap.add_argument("--sound", type=int, default=5)
ap.add_argument("--jobs", type=int, default=2)
ap.add_argument("--configs", default="")
ap.add_argument("--phase", default="all")
ap.add_argument("--long-configs", default="vampire,E,twee",
                help="configurations that get pass 2 (--long seconds); the others are run at --short only")
ap.add_argument("--sound-configs", default="vampire,E,twee")
a = ap.parse_args()

_prec = {}
def prec(path):
    if path not in _prec:
        _prec[path] = subprocess.run(["python3", os.path.join(HERE, "precedence.py"), path],
                                     stdout=subprocess.PIPE).stdout.decode().strip()
    return _prec[path]

VQA = ["--mode", "casc", "--question_answering", "plain", "--proof", "tptp"]
EQA = ["--conjectures-are-questions", "--answers=1"]
# name: (encoding, prover family for `hs2fol cex`, answers?, command)
CONFIGS = {
    "vampire":           ("aux",  "vampire", True,  lambda f, t: ["vampire", f] + VQA + ["-t", str(t)]),
    "vampire_lpo":       ("aux",  "vampire", True,  lambda f, t: ["vampire", f] + VQA + ["-t", str(t), "--term_ordering", "lpo"]),
    "E":                 ("aux",  "E",       True,  lambda f, t: ["eprover", "--auto"] + EQA + ["--cpu-limit=%d" % t, f]),
    "E_sched":           ("aux",  "E",       True,  lambda f, t: ["eprover", "--auto-schedule"] + EQA + ["--cpu-limit=%d" % t, f]),
    "E_lpo":             ("aux",  "E",       True,  lambda f, t: ["eprover", "--auto", "--term-ordering=LPO4"] + EQA + ["--cpu-limit=%d" % t, f]),
    "E_lpo_haskell":     ("aux",  "E",       True,  lambda f, t: ["eprover", "--auto", "--term-ordering=LPO4", "--precedence=" + prec(f)] + EQA + ["--cpu-limit=%d" % t, f]),
    "twee":              ("aux",  "twee",    True,  lambda f, t: ["twee", f]),
    "vampire_cond":      ("cond", "vampire", True,  lambda f, t: ["vampire", f] + VQA + ["-t", str(t)]),
    "E_cond":            ("cond", "E",       True,  lambda f, t: ["eprover", "--auto"] + EQA + ["--cpu-limit=%d" % t, f]),
    "E_sched_cond":      ("cond", "E",       True,  lambda f, t: ["eprover", "--auto-schedule"] + EQA + ["--cpu-limit=%d" % t, f]),
    "twee_cond":         ("cond", "twee",    True,  lambda f, t: ["twee", f]),
    "vampire_noqa":      ("aux",  "vampire", False, lambda f, t: ["vampire", f, "--mode", "casc", "-t", str(t)]),
    "E_noq":             ("aux",  "E",       False, lambda f, t: ["eprover", "--auto", "--cpu-limit=%d" % t, f]),
    "E_lpo_haskell_noq": ("aux",  "E",       False, lambda f, t: ["eprover", "--auto", "--term-ordering=LPO4", "--precedence=" + prec(f), "--cpu-limit=%d" % t, f]),
}
SOUND_CONFIGS = a.sound_configs.split(",")
LONG_CONFIGS = a.long_configs.split(",")
configs = a.configs.split(",") if a.configs else list(CONFIGS)

# ---- translation ----------------------------------------------------------
FLAGS = {"aux": ["--int-axioms"], "cond": ["--int-axioms", "--guards", "conditional"]}
def translate(src, outdir, enc):
    d = os.path.join(a.outdir, enc, outdir, "problems")
    if not os.path.isdir(d) or not os.listdir(d):
        os.makedirs(d, exist_ok=True)
        subprocess.run([HS2FOL, "translate", src, "-o", d] + FLAGS[enc], stdout=subprocess.DEVNULL)
    os.makedirs(os.path.join(a.outdir, enc, outdir, "outputs"), exist_ok=True)
    return os.path.join(a.outdir, enc, outdir)

pairs = []   # (suite, id, dir-relative, prop, falsifiable)
fals = {tuple(x) for x in json.load(open(os.path.join(H, "results", "hts_analysis", "falsifiable.json")))}
for enc in FLAGS:
    for v in range(9):
        translate(os.path.join(H, "benchmarks", "hts_int", "v%d" % v, "Spec.hs"), os.path.join("hts", "v%d" % v), enc)
for v in range(9):
    for p in sorted(os.listdir(os.path.join(a.outdir, "aux", "hts", "v%d" % v, "problems"))):
        p = p[:-2]
        pairs.append(("hts", "v%d.%s" % (v, p), os.path.join("hts", "v%d" % v), p, ("v%d" % v, p) in fals))
for line in open(os.path.join(H, "benchmarks", "tip_int", "PROPS")):
    line = line.split("#")[0].split()
    if not line:
        continue
    tipname, src, prop = line
    rel = os.path.join("tip", os.path.splitext(src)[0])
    for enc in FLAGS:
        translate(os.path.join(H, "benchmarks", "tip_int", src), rel, enc)
    pairs.append(("tip", tipname, rel, prop, True))

# ---- running --------------------------------------------------------------
RES = os.path.join(a.outdir, "results.jsonl")
done = {}
if os.path.exists(RES):
    for l in open(RES):
        r = json.loads(l)
        done[(r["suite"], r["id"], r["config"], r["limit"])] = r
lock = threading.Lock()

def run(job):
    suite, ident, rel, prop, conf, limit = job
    enc, fam, answers, cmd = CONFIGS[conf]
    base = os.path.join(a.outdir, enc, rel)
    f = os.path.join(base, "problems", prop + ".p")
    res = {"suite": suite, "id": ident, "config": conf, "limit": limit}
    if not os.path.exists(f):
        res.update(status="untranslated", verified=None, time=0)
    else:
        out = os.path.join(base, "outputs", "%s.%s.%d.out" % (prop, conf, limit))
        t0 = time.time()
        try:
            o = subprocess.run(cmd(f, limit), stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                               timeout=limit + 3).stdout.decode("utf-8", "replace")
        except subprocess.TimeoutExpired as e:
            o = (e.stdout or b"").decode("utf-8", "replace") + "\nHS2FOL-RUNNER: TIMEOUT\n"
        res["time"] = round(time.time() - t0, 2)
        open(out, "w").write(o)
        m = re.search(r"SZS status (\w+)", o) or re.search(r"^RESULT: (\w+)", o, re.M)   # twee: RESULT: Theorem
        res["status"] = m.group(1) if m else "none"
        res["verified"] = None
        if answers and res["status"] in ("Theorem", "Unsatisfiable"):
            try:
                c = subprocess.run([HS2FOL, "cex", f, out, "--prover", fam], stdout=subprocess.PIPE,
                                   stderr=subprocess.STDOUT, timeout=300).stdout.decode("utf-8", "replace")
            except subprocess.TimeoutExpired:
                c = ""
            m = re.search(r"HS2FOL-VERIFY: (\S+)", c); res["verified"] = m.group(1) if m else None
            m = re.search(r"HS2FOL-CEX: (.*)", c); res["cex"] = m.group(1)[:400] if m else None
            m = re.search(r"HS2FOL-RESULT: (.*)", c); res["result"] = m.group(1)[:200] if m else None
    with lock:
        with open(RES, "a") as fh:
            fh.write(json.dumps(res) + "\n")
        done[(suite, ident, conf, limit)] = res
        print("%-4s %-40s %-18s %3ds %6.2fs %-12s %s" % (suite, ident, conf, limit, res["time"],
              res["status"], res["verified"] or ""), flush=True)
    return res

def solved(r):
    return r is not None and (r["verified"] == "VERIFIED" if CONFIGS[r["config"]][2]
                              else r["status"] in ("Theorem", "Unsatisfiable"))

def go(jobs):
    jobs = [j for j in jobs if (j[0], j[1], j[4], j[5]) not in done]
    print("== %d jobs" % len(jobs), flush=True)
    with cf.ThreadPoolExecutor(a.jobs) as ex:
        list(ex.map(run, jobs))

F = [p for p in pairs if p[4]]
if a.phase in ("all", "falsifiable"):
    go([p[:4] + (c, a.short) for p in F for c in configs])
    go([p[:4] + (c, a.long) for p in F for c in configs if c in LONG_CONFIGS
        and not solved(done.get((p[0], p[1], c, a.short)))])
if a.phase in ("all", "sound"):
    go([p[:4] + (c, a.sound) for p in pairs if not p[4] for c in SOUND_CONFIGS if c in configs])
print("done", flush=True)
