#!/usr/bin/env python3
"""Re-verify the answers whose GHC check ended in ERROR (verifier bugs fixed
since: Prelude imports in the harness).  Writes OUTDIR/reverify.jsonl,
which matrix_report.py applies on top of results.jsonl."""
import json, os, re, subprocess, sys
OUT = sys.argv[1] if len(sys.argv) > 1 else "results/matrix"
H = os.path.abspath(os.path.join(os.path.dirname(__file__), ".."))
props = {}
for l in open(os.path.join(H, "benchmarks", "tip", "PROPS")):
    x = l.split("#")[0].split()
    if x:
        props[x[0]] = ("tip/" + os.path.splitext(x[1])[0], x[2])
seen = set()
RV = os.path.join(OUT, "reverify.jsonl")
if os.path.exists(RV):
    for l in open(RV):
        r = json.loads(l); seen.add((r["bench"], r["intenc"], r["guards"], r["config"], r["id"]))
for l in open(os.path.join(OUT, "results.jsonl")):
    r = json.loads(l)
    k = (r["bench"], r["intenc"], r["guards"], r["config"], r["id"])
    if r.get("verified") in (None, "VERIFIED") or k in seen or r.get("source"):
        continue
    if r["bench"] == "tip":
        rel, prop = props[r["id"]]
    elif r["bench"] == "isabelle":
        rel, prop = "isabelle", r["id"]
    else:
        v, prop = r["id"].split(".", 1); rel = r["bench"] + "/" + v
    d = os.path.join(OUT, rel, r["intenc"], r["guards"])
    f = os.path.join(d, "problems", prop + ".p"); o = os.path.join(d, "outputs", "%s.%s.out" % (prop, r["config"]))
    fam = "vampire" if r["config"].startswith("vampire") else "twee" if r["config"].startswith("twee") else "E"
    c = subprocess.run([os.path.join(H, "bin", "hs2fol"), "cex", f, o, "--prover", fam],
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT).stdout.decode("utf-8", "replace")
    m = re.search(r"HS2FOL-VERIFY: (\S+)", c)
    r["verified"] = m.group(1) if m else None; r["reverified"] = True
    m = re.search(r"HS2FOL-CEX: (.*)", c); r["cex"] = m.group(1)[:400] if m else None
    with open(RV, "a") as fh:
        fh.write(json.dumps(r) + "\n")
    print(r["id"], r["intenc"], r["guards"], r["config"], r["verified"], flush=True)
