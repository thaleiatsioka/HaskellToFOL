#!/usr/bin/env python3
"""Map every stored prover output back to Haskell again (and re-verify),
without rerunning the provers.  usage: reverify.py RESULTDIR"""
import json, os, re, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__))
HS2FOL = os.path.join(HERE, "..", "bin", "hs2fol")
rdir = sys.argv[1]
path = os.path.join(rdir, "provers.json")
R = json.load(open(path))
for r in R:
    tag = "" if r.get("order", "default") == "default" else "." + r["order"]
    out = os.path.join(rdir, "outputs", "%s%s.%s.out" % (r["prop"], tag, r["prover"]))
    prob = os.path.join(rdir, "problems", r["prop"] + ".p") if not tag else \
        os.path.join(rdir, "problems", "shuffled", "%s%s.p" % (r["prop"], tag))
    tmp = False
    if not os.path.exists(out):
        if os.path.exists(out + ".gz"):
            tmp = True
            import gzip
            open(out, "w").write(gzip.open(out + ".gz", "rt", errors="replace").read())
        else:
            continue
    c = subprocess.run([HS2FOL, "cex", prob, out, "--prover", r["prover"]], stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT, timeout=600).stdout.decode("utf-8", "replace")
    if tmp:
        os.remove(out)
    for key, pat in [("counterexample", r"HS2FOL-CEX: (.*)"), ("counterexample_total", r"HS2FOL-CEX-TOTAL: (.*)"),
                     ("no_answer", r"HS2FOL-RESULT: NO-ANSWER (.*)"), ("ill_typed", r"HS2FOL-RESULT: ILL-TYPED (.*)")]:
        m = re.search(pat, c)
        r[key] = m.group(1) if m else None
    m = re.search(r"HS2FOL-VERIFY: (\S+)(.*)", c)
    r["verified"] = m.group(1) if m else None
    r["verify_detail"] = m.group(2).strip()[:300] if m else None
    r["bindings"] = re.findall(r"^  (\S+) = (.*)$", c, re.M)
json.dump(R, open(path, "w"), indent=1)
print("answers %d, verified %d, ill-typed %d, other %d" % (
    sum(1 for r in R if r["counterexample"] or r.get("ill_typed")),
    sum(1 for r in R if r["verified"] == "VERIFIED"),
    sum(1 for r in R if r.get("ill_typed")),
    sum(1 for r in R if r["counterexample"] and r["verified"] != "VERIFIED")))
