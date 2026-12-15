#!/usr/bin/env python3
"""Seed results/matrix/results.jsonl with the earlier runs whose problems are
the ones matrix_run.py produces (checked: the TPTP axioms of the Nat
benchmarks are identical to the current translation, only comments differ;
the Int-axiom runs were made with the current translator), so that
matrix_run.py only runs what is missing.

Imported (all 60 s unless noted, same prover commands as matrix_run.py):
  results/isabelle/provers.json        isabelle aux vampire, E, twee
  results/hts/provers.json             hts aux vampire, E, twee
  results/hts_guards/guards.json       hts cond vampire, E, twee
  results/hts_analysis/lpo/lpo.json    hts aux vampire_lpo
  results/e_precedence/e_precedence.json   isabelle/hts aux E_lpo, E_lpo_haskell
  results/proof_only/proof_only.json   isabelle/hts aux vampire_noqa, E_noq; isabelle aux vampire_lpo
  results/int_axioms/results.jsonl     hts_int/tip (Int axioms) aux and cond: 60 s runs, and
                                       10 s runs that ended with a proof (the others are rerun)
usage: matrix_import.py OUTDIR
"""
import json, os, sys
OUT = sys.argv[1]
os.makedirs(OUT, exist_ok=True)
res = {}
def put(bench, ident, intenc, guards, config, status, verified, time, source, limit=60, cex=None):
    k = (bench, intenc, guards, config, ident)
    res[k] = {"bench": bench, "id": ident, "intenc": intenc, "guards": guards, "config": config,
              "limit": limit, "status": status, "verified": verified, "time": float(time or 0),
              "source": source, **({"cex": cex} if cex else {})}

def st(r):
    if r.get("status"):
        return r["status"]
    return "Theorem" if (r.get("counterexample") or r.get("verified")) else "none"

for r in json.load(open("results/isabelle/provers.json")):
    if r.get("order", "default") == "default":
        put("isabelle", r["prop"], "-", "aux", r["prover"], st(r), r.get("verified"), r["time"], "isabelle/provers.json", cex=r.get("counterexample"))
for r in json.load(open("results/hts/provers.json")):
    if r["order"] == "default":
        put("hts", "%s.%s" % (r["variant"], r["prop"]), "-", "aux", r["prover"], st(r), r.get("verified"), r["time"], "hts/provers.json", cex=r.get("counterexample"))
for r in json.load(open("results/hts_guards/guards.json")):
    if r["encoding"] == "conditional":
        v = None if r["verified"] in (None, "None") else r["verified"]
        put("hts", "%s.%s" % (r["variant"], r["prop"]), "-", "cond", r["prover"],
            "Theorem" if r["counterexample"] not in (None, "None") else "none", v, r["time"], "hts_guards/guards.json", cex=r.get("counterexample"))
for r in json.load(open("results/hts_analysis/lpo/lpo.json")):
    if r["kind"] == "exist":
        put("hts", "%s.%s" % (r["variant"], r["prop"]), "-", "aux", "vampire_lpo",
            "Theorem" if r["theorem"] else "none", r.get("verified"), r["time"], "hts_analysis/lpo/lpo.json", cex=r.get("cex"))
for r in json.load(open("results/e_precedence/e_precedence.json")):
    put(r["suite"], r["id"], "-", "aux", r["config"], r["status"], r.get("verified"), r["time"], "e_precedence.json", cex=r.get("counterexample"))
for r in json.load(open("results/proof_only/proof_only.json")):
    if r["config"] in ("vampire_noqa", "E_noq", "vampire_lpo"):
        put(r["suite"], r["id"], "-", "aux", r["config"], r["status"], r.get("verified"), r["time"], "proof_only.json")
ia = {}
for l in open("results/int_axioms/results.jsonl"):
    r = json.loads(l)
    ia.setdefault((r["suite"], r["id"], r["config"]), []).append(r)
for (suite, ident, conf), rs in ia.items():
    g = "cond" if conf.endswith("_cond") else "aux"
    c = conf[:-5] if g == "cond" else conf
    if c in ("E_sched", "E_lpo_haskell_noq"):
        continue
    noqa = c in ("vampire_noqa", "E_noq")
    solved = [r for r in rs if (r["status"] in ("Theorem", "Unsatisfiable") if noqa else r["verified"] == "VERIFIED")]
    r60 = [r for r in rs if r["limit"] == 60]
    r = min(solved, key=lambda r: r["time"]) if solved else (r60[0] if r60 else None)
    if r is None:
        continue          # unsolved at 10 s only: rerun at 60 s
    put("hts_int" if suite == "hts" else "tip", ident, "axioms", g, c, r["status"], r["verified"], r["time"],
        "int_axioms/results.jsonl", limit=r["limit"], cex=r.get("cex"))
with open(os.path.join(OUT, "results.jsonl"), "w") as fh:
    for r in res.values():
        fh.write(json.dumps(r) + "\n")
import collections
print(len(res)); print(collections.Counter((k[0], k[1], k[2], k[3]) for k in res))
