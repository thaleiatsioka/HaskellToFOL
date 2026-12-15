#!/usr/bin/env python3
"""Tables from results/matrix/results.jsonl (matrix_run.py, matrix_import.py).

usage: matrix_report.py [RESULTS] [--json OUT]
Prints markdown tables: per benchmark set, configuration x encoding, number
of pairs with a counterexample found (verified in GHC; proof-only
configurations: proof of the existential conjecture, no witness).
"""
import json, sys, collections, statistics
R = sys.argv[1] if len(sys.argv) > 1 and not sys.argv[1].startswith("--") else "results/matrix/results.jsonl"
CONFIGS = ["twee", "vampire", "vampire_lpo", "E", "E_lpo", "E_lpo_haskell", "vampire_noqa", "E_noq"]
NAMES = {"twee": "Twee", "vampire": "Vampire (KBO)", "vampire_lpo": "Vampire (LPO)", "E": "E (--auto)",
         "E_lpo": "E LPO (E's precedence)", "E_lpo_haskell": "E LPO (Haskell precedence)",
         "vampire_noqa": "Vampire, no witness extraction*", "E_noq": "E, no witness extraction*"}
NOQA = {"vampire_noqa", "E_noq"}

recs = {}
for l in open(R):
    r = json.loads(l)
    recs[(r["bench"], r["intenc"], r["guards"], r["config"], r["id"])] = r
import os
_rv = os.path.join(os.path.dirname(R), "reverify.jsonl")
if os.path.exists(_rv):
    for l in open(_rv):
        r = json.loads(l)
        recs[(r["bench"], r["intenc"], r["guards"], r["config"], r["id"])] = r

def ok(r):
    if r is None:
        return None
    if r["config"] in NOQA:
        return r["status"] in ("Theorem", "Unsatisfiable")
    return r.get("verified") == "VERIFIED"

# the falsifiable ids per (bench, intenc)
ids = collections.defaultdict(set)
FALS = {"isabelle": 40, "hts": 92, "hts_int": 92}
fals_hts = {"%s.%s" % tuple(x) for x in json.load(open("results/hts_analysis/falsifiable.json"))}
import re
_l = open("benchmarks/isabelle/Isabelle.hs").read().splitlines()
fals_isa = set()
for _i, _x in enumerate(_l):
    _m = re.match(r"--\s*@expect\s+(\S+)\s*$", _x.strip())
    if _m and _m.group(1) == "counterexample":
        fals_isa.add(next(re.match(r"(prop_\w+)\s*::", y).group(1) for y in _l[_i + 1:] if re.match(r"prop_\w+\s*::", y)))
for (b, ie, g, c, i) in recs:
    if b in ("hts", "hts_int") and i not in fals_hts:
        continue
    if b == "isabelle" and i not in fals_isa:
        continue
    ids[(b, ie)].add(i)

def cell(b, ie, g, c, subset=None):
    s = [i for i in ids[(b, ie)] if subset is None or i in subset]
    rs = [recs.get((b, ie, g, c, i)) for i in s]
    run = [r for r in rs if r is not None]
    if not run:
        return None
    n = sum(1 for r in run if ok(r))
    return n, len(run), len(s)

def fmt(x):
    if x is None:
        return "–"
    n, run, tot = x
    return "%d" % n if run == tot else "%d (%d/%d run)" % (n, run, tot)

def table(title, b, ie, subset=None, total=None):
    tot = total or len([i for i in ids[(b, ie)] if subset is None or i in subset])
    out = ["#### %s (%d properties with a counterexample)" % (title, tot), "",
           "| configuration | helper functions (aux) | conditional equations |", "|---|---|---|"]
    for c in CONFIGS:
        if ie == "builtin" and not c.startswith("vampire"):
            continue
        out.append("| %s | %s | %s |" % (NAMES[c], fmt(cell(b, ie, "aux", c, subset)), fmt(cell(b, ie, "cond", c, subset))))
    wit = set(); allp = set()
    for (bb, iee, g, c, i), r in recs.items():
        if bb == b and iee == ie and i in ids[(b, ie)] and (subset is None or i in subset) and ok(r):
            allp.add(i)
            if c not in NOQA:
                wit.add(i)
    out.append("| **any configuration, witness** | **%d** | |" % len(wit))
    out.append("| any configuration incl. proof only | %d | |" % len(allp))
    return "\n".join(out), wit, allp

if __name__ == "__main__":
    intip = {l.split()[0] for l in open("benchmarks/tip_int/PROPS") if l.strip() and not l.startswith("#")}
    alltip = ids[("tip", "-")] | ids[("tip", "axioms")] | ids[("tip", "builtin")]
    print(table("Isabelle", "isabelle", "-")[0], "\n")
    print(table("Hughes' BST, Nat keys/values", "hts", "-")[0], "\n")
    print(table("Hughes' BST, Int keys/values, Int axioms", "hts_int", "axioms")[0], "\n")
    print(table("Hughes' BST, Int keys/values, Vampire built-in arithmetic", "hts_int", "builtin")[0], "\n")
    print(table("TIP, properties without Int", "tip", "-")[0], "\n")
    print(table("TIP, Int properties, Int axioms", "tip", "axioms")[0], "\n")
    print(table("TIP, Int properties, Vampire built-in arithmetic", "tip", "builtin")[0], "\n")
