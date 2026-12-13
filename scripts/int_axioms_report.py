#!/usr/bin/env python3
"""Summary tables for results/int_axioms/results.jsonl (see int_axioms_run.py)."""
import json, statistics, sys, collections
R = sys.argv[1] if len(sys.argv) > 1 else "results/int_axioms/results.jsonl"
NOQA = ("vampire_noqa", "E_noq", "E_lpo_haskell_noq")
ORDER = ["vampire", "vampire_lpo", "E", "E_sched", "E_lpo", "E_lpo_haskell", "twee",
         "vampire_cond", "E_cond", "E_sched_cond", "twee_cond",
         "vampire_noqa", "E_noq", "E_lpo_haskell_noq"]

recs = {}
for l in open(R):
    r = json.loads(l)
    recs[(r["suite"], r["id"], r["config"], r["limit"])] = r

def ok(r):
    return r["verified"] == "VERIFIED" if r["config"] not in NOQA else r["status"] in ("Theorem", "Unsatisfiable")

fals_hts = {tuple(x) for x in json.load(open("results/hts_analysis/falsifiable.json"))}
best = {}      # (suite, id, config) -> solved record (any limit) or None
for (s, i, c, lim), r in recs.items():
    if s == "hts" and tuple(i.split(".", 1)) not in fals_hts:
        continue
    k = (s, i, c)
    if ok(r):
        if k not in best or best[k] is None or r["time"] < best[k]["time"]:
            best[k] = r
    else:
        best.setdefault(k, None)

hts_ids = sorted({"%s.%s" % p for p in fals_hts})
tip_ids = sorted({i for (s, i, c) in best if s == "tip"})
print("| configuration | BST found / 92 | v1..v8 | TIP found / 32 | median time (s) |")
print("|---|---|---|---|---|")
any_hts, any_tip, any_wit_hts, any_wit_tip = set(), set(), set(), set()
for c in ORDER:
    h = [i for i in hts_ids if best.get(("hts", i, c))]
    t = [i for i in tip_ids if best.get(("tip", i, c))]
    per = [sum(1 for i in h if i.startswith("v%d." % v)) for v in range(1, 9)]
    tm = [best[("hts", i, c)]["time"] for i in h] + [best[("tip", i, c)]["time"] for i in t]
    n_h = len([i for i in hts_ids if ("hts", i, c) in best])
    print("| %s | %d%s | %s | %d | %s |" % (c, len(h), "" if n_h == 92 else " (of %d run)" % n_h,
          "/".join(map(str, per)), len(t), "%.2f" % statistics.median(tm) if tm else "-"))
    any_hts |= set(h); any_tip |= set(t)
    if c not in NOQA:
        any_wit_hts |= set(h); any_wit_tip |= set(t)
print()
print("any configuration with a verified counterexample: BST %d, TIP %d" % (len(any_wit_hts), len(any_wit_tip)))
print("any configuration incl. proof-only:              BST %d, TIP %d" % (len(any_hts), len(any_tip)))
print("TIP solved:", sorted(any_tip))

# soundness on pairs without counterexample
snd = collections.Counter(); bad = []
for (s, i, c, lim), r in recs.items():
    if s == "hts" and tuple(i.split(".", 1)) not in fals_hts:
        snd[c] += 1
        if r["status"] in ("Theorem", "Unsatisfiable") or r.get("verified"):
            bad.append(r)
print("\nnon-falsifiable runs:", dict(snd), "answers:", len(bad))
for r in bad[:10]:
    print("  ", r)
# answers that failed verification on falsifiable pairs
fail = [r for r in recs.values() if r["config"] not in NOQA and r["status"] in ("Theorem", "Unsatisfiable") and r["verified"] != "VERIFIED"]
print("answers not verified:", len(fail))
for r in fail[:10]:
    print("  ", r)
json.dump({"%s|%s|%s" % k: (v["time"] if v else None) for k, v in best.items()},
          open(R.replace("results.jsonl", "best.json"), "w"), indent=0)
