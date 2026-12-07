#!/usr/bin/env python3
"""Literal type check of every stored prover answer (hs2fol check), next to
the result of the repair (from provers.json).

usage: literal_check.py RESULTDIR   -> RESULTDIR/literal.json
"""
import gzip
import json
import os
import re
import subprocess
import sys
import tempfile

HERE = os.path.dirname(os.path.abspath(__file__))
HS2FOL = os.path.join(HERE, "..", "bin", "hs2fol")
rdir = sys.argv[1]
R = json.load(open(os.path.join(rdir, "provers.json")))
out = []
for r in R:
    tag = "" if r.get("order", "default") == "default" else "." + r["order"]
    o = os.path.join(rdir, "outputs", "%s%s.%s.out" % (r["prop"], tag, r["prover"]))
    prob = os.path.join(rdir, "problems", r["prop"] + ".p") if not tag else \
        os.path.join(rdir, "problems", "shuffled", "%s%s.p" % (r["prop"], tag))
    tmp = None
    if not os.path.exists(o):
        if not os.path.exists(o + ".gz"):
            continue
        tmp = tempfile.NamedTemporaryFile("w", delete=False, suffix=".out")
        tmp.write(gzip.open(o + ".gz", "rt", errors="replace").read())
        tmp.close()
        o = tmp.name
    c = subprocess.run([HS2FOL, "check", prob, o], stdout=subprocess.PIPE,
                       stderr=subprocess.STDOUT).stdout.decode("utf-8", "replace")
    if tmp:
        os.remove(tmp.name)
    if "HS2FOL-RESULT: NO-ANSWER" in c or "HS2FOL-LITERAL" not in c:
        continue
    out.append({
        "prop": r["prop"], "prover": r["prover"], "order": r.get("order", "default"),
        "answer": re.findall(r"^HS2FOL-ANSWER: (.*)$", c, re.M),
        "literal": re.search(r"HS2FOL-LITERAL: (\S+)", c).group(1),
        "type_errors": re.findall(r"^HS2FOL-TYPE-ERROR: (.*)$", c, re.M),
        "shared": re.findall(r"^HS2FOL-SHARED: (.*)$", c, re.M),
        "shared_conflicts": re.findall(r"^HS2FOL-SHARED-CONFLICT: (.*)$", c, re.M),
        "shared_across_types": re.findall(r"^HS2FOL-SHARED-ACROSS-TYPES: (.*)$", c, re.M),
        "alternatives": r.get("alternatives", 1),
        "unchecked": re.findall(r"^HS2FOL-UNCHECKED: (.*)$", c, re.M),
        "repaired": r.get("counterexample"),
        "verified": r.get("verified"),
        "ill_typed_after_repair": r.get("ill_typed"),
    })
json.dump(out, open(os.path.join(rdir, "literal.json"), "w"), indent=1)
n = len(out)
print("answers %d, literally ill-typed %d (type errors %d, shared-variable conflicts %d), "
      "shared variables %d (across arguments of different types %d), unchecked symbols %d, verified after repair %d" % (
          n, sum(x["literal"] == "ILL-TYPED" for x in out), sum(bool(x["type_errors"]) for x in out),
          sum(bool(x["shared_conflicts"]) for x in out), sum(bool(x["shared"]) for x in out),
          sum(bool(x["shared_across_types"]) for x in out),
          sum(bool(x["unchecked"]) for x in out), sum(x["verified"] == "VERIFIED" for x in out)))
