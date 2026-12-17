#!/usr/bin/env python3
"""Re-check, with the current hs2fol checker, every answer of the runs that
matrix_import.py imported from earlier experiments.  The saved prover output
of each run is mapped back against the current translation of the same
problem (its axioms are identical to the one the prover saw; only comments
differ) and run in GHC, partial and total.  Results are appended to
results/matrix/reverify.jsonl, which matrix_report.py applies on top of
results.jsonl.

usage: matrix_reverify_imported.py [--jobs 2]
"""
import concurrent.futures as cf, gzip, json, os, re, subprocess, sys, tempfile, threading
H = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
OUT = os.path.join(H, "results", "matrix")
HS2FOL = os.path.join(H, "bin", "hs2fol")
JOBS = int(sys.argv[sys.argv.index("--jobs") + 1]) if "--jobs" in sys.argv else 2

tipprops = {}
for l in open(os.path.join(H, "benchmarks", "tip", "PROPS")):
    x = l.split("#")[0].split()
    if x:
        tipprops[x[0]] = (x[1], x[2])

def first(*paths):
    for p in paths:
        for q in (p, p + ".gz"):
            if os.path.exists(q):
                return q
    return None

def locate(r):
    """(source file, matrix rel dir, property, saved output) of an imported run."""
    b, i, c, g, src = r["bench"], r["id"], r["config"], r["guards"], r["source"]
    R = os.path.join(H, "results")
    if b == "isabelle":
        prop, rel, hs = i, "isabelle", os.path.join(H, "benchmarks", "isabelle", "Isabelle.hs")
    elif b in ("hts", "hts_int"):
        v, prop = i.split(".", 1); rel = os.path.join(b, v)
        hs = os.path.join(H, "benchmarks", b, v, "Spec.hs")
    else:
        f, prop = tipprops[i]; rel = os.path.join("tip", os.path.splitext(f)[0])
        hs = os.path.join(H, "benchmarks", "tip", f)
    if src == "isabelle/provers.json":
        o = first(os.path.join(R, "isabelle", "outputs", "%s.%s.out" % (prop, c)))
    elif src == "hts/provers.json":
        o = first(os.path.join(R, "hts", v, "outputs", "%s.%s.out" % (prop, c)))
    elif src == "hts_guards/guards.json":
        o = first(os.path.join(R, "hts_guards", "conditional", v, "outputs", "%s.%s.out" % (prop, c)))
    elif src == "hts_analysis/lpo/lpo.json":
        o = first(os.path.join(R, "hts_analysis", "lpo", "exist.%s.%s.vampire_lpo.out" % (v, prop)))
    elif src == "e_precedence.json":
        o = first(os.path.join(R, "e_precedence", "outputs", "%s.%s.%s.out" % (b, i, c)))
    elif src == "proof_only.json":
        o = first(os.path.join(R, "proof_only", "outputs", "%s.%s.%s.out" % (b, i, c)))
    elif src == "int_axioms/results.jsonl":
        sub = "hts" if b == "hts_int" else "tip"
        d = os.path.join(R, "int_axioms", g, sub, rel.split(os.sep, 1)[1], "outputs")
        cc = c + ("_cond" if g == "cond" else "")
        o = first(os.path.join(d, "%s.%s.%d.out" % (prop, cc, r["limit"])))
    else:
        o = None
    return hs, rel, prop, o

FLAGS = {"-": [], "axioms": ["--int-axioms"], "builtin": ["--int-builtin"]}
tlock = threading.Lock()
def problem(hs, rel, intenc, guards, prop):
    d = os.path.join(OUT, rel, intenc, guards, "problems")
    with tlock:
        if not os.path.isdir(d) or not os.listdir(d):
            os.makedirs(d, exist_ok=True)
            subprocess.run([HS2FOL, "translate", hs, "-o", d] + FLAGS[intenc]
                           + (["--guards", "conditional"] if guards == "cond" else []),
                           stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    return os.path.join(d, prop + ".p")

RV = os.path.join(OUT, "reverify.jsonl")
done = set()
if os.path.exists(RV):
    for l in open(RV):
        x = json.loads(l)
        if x.get("reverified_imported"):
            done.add((x["bench"], x["intenc"], x["guards"], x["config"], x["id"]))
recs = [json.loads(l) for l in open(os.path.join(OUT, "results.jsonl"))]
todo = [r for r in recs if r.get("source") and r["config"] not in ("vampire_noqa", "E_noq")
        and r["status"] in ("Theorem", "Unsatisfiable")
        and (r["bench"], r["intenc"], r["guards"], r["config"], r["id"]) not in done]
print("== %d imported answers to re-check" % len(todo), flush=True)
wlock = threading.Lock()

def one(r):
    hs, rel, prop, o = locate(r)
    r = dict(r); r["reverified_imported"] = True; r["old_verified"] = r.get("verified")
    if o is None:
        r["verified"] = "NO-OUTPUT"
    else:
        f = problem(hs, rel, r["intenc"], r["guards"], prop)
        fam = "vampire" if r["config"].startswith("vampire") else "twee" if r["config"].startswith("twee") else "E"
        with tempfile.NamedTemporaryFile("w", suffix=".out", delete=False) as t:
            t.write((gzip.open(o, "rt", errors="replace") if o.endswith(".gz") else open(o, errors="replace")).read())
        try:
            c = subprocess.run([HS2FOL, "cex", f, t.name, "--prover", fam], stdout=subprocess.PIPE,
                               stderr=subprocess.STDOUT, timeout=600).stdout.decode("utf-8", "replace")
        except subprocess.TimeoutExpired:
            c = ""
        os.unlink(t.name)
        m = re.search(r"HS2FOL-VERIFY: (\S+)", c); r["verified"] = m.group(1) if m else None
        m = re.search(r"HS2FOL-RESULT: (.*)", c); r["result"] = m.group(1)[:200] if m else None
        m = re.search(r"HS2FOL-CEX: (.*)", c); r["cex"] = m.group(1)[:400] if m else r.get("cex")
        r["output_file"] = os.path.relpath(o, H)
    with wlock:
        with open(RV, "a") as fh:
            fh.write(json.dumps(r) + "\n")
        print("%-8s %-7s %-4s %-40s %-14s old=%-9s new=%s" % (r["bench"], r["intenc"], r["guards"], r["id"],
              r["config"], r["old_verified"], r["verified"]), flush=True)

with cf.ThreadPoolExecutor(JOBS) as ex:
    list(ex.map(one, todo))
print("done", flush=True)
