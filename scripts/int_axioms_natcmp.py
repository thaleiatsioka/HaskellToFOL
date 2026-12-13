#!/usr/bin/env python3
"""Nat (results of earlier runs on benchmarks/hts) per configuration, solved
within 10 s and within 60 s, on the 92 falsifiable pairs: the baseline for
results/INT_AXIOMS.md."""
import json, collections
F = {tuple(x) for x in json.load(open("results/hts_analysis/falsifiable.json"))}
best = collections.defaultdict(dict)   # config -> pair -> min time
def add(c, pair, t):
    if pair in F:
        best[c][pair] = min(t, best[c].get(pair, 1e9))
for r in json.load(open("results/hts/provers.json")):
    if r["order"] == "default" and r["verified"] == "VERIFIED":
        add(r["prover"], (r["variant"], r["prop"]), r["time"])
for f, suf in [("results/hts_guards/guards.json", ""), ("results/hts_guards_esched/guards.json", "")]:
    for r in json.load(open(f)):
        if r["verified"] == "VERIFIED":
            c = r["prover"] + ("_cond" if r["encoding"] == "conditional" else "")
            if r["encoding"] in ("aux", "conditional"):
                add(c + ".guards", (r["variant"], r["prop"]), r["time"])
for r in json.load(open("results/e_precedence/e_precedence.json")):
    if r["suite"] == "hts" and r["verified"] == "VERIFIED":
        add(r["config"], tuple(r["id"].split(".", 1)), r["time"])
for r in json.load(open("results/proof_only/proof_only.json")):
    if r["suite"] == "hts" and r["status"] in ("Theorem", "Unsatisfiable"):
        add(r["config"], tuple(r["id"].split(".", 1)), r["time"])
for c in sorted(best):
    ts = best[c].values()
    print("%-22s <=10s %3d   <=60s %3d" % (c, sum(t <= 10.5 for t in ts), len(ts)))
