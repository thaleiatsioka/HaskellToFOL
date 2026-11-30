#!/usr/bin/env python3
"""Report for the "How to Specify It!" benchmarks.

usage: hts_report.py RESULTDIR > REPORT.md
expects RESULTDIR/provers.json (from hts_run.py), RESULTDIR/quickcheck_100.jsonl,
optionally RESULTDIR/quickcheck_10000.jsonl, and benchmarks/hts/paper_mttf.json
"""
import json, os, sys

rdir = sys.argv[1]
baseline = sys.argv[sys.argv.index("--baseline") + 1] if "--baseline" in sys.argv else None
title = sys.argv[sys.argv.index("--title") + 1] if "--title" in sys.argv else None
HERE = os.path.dirname(os.path.abspath(__file__))
paper = json.load(open(os.path.join(HERE, "..", "benchmarks", "hts", "paper_mttf.json")))
provers = json.load(open(os.path.join(rdir, "provers.json")))
qc = {}
budgets = []
qcdir = sys.argv[sys.argv.index("--qcdir") + 1] if "--qcdir" in sys.argv else rdir
for b in (100, 10000):
    f = os.path.join(qcdir, "quickcheck_%d.jsonl" % b)
    if os.path.exists(f):
        budgets.append(b)
        for line in open(f):
            r = json.loads(line)
            qc[(r["variant"], r["prop"], r["generator"], b)] = r

PV = ["E", "vampire", "twee"]
VARIANTS = ["v%d" % i for i in range(9)]
BUGS = {
    "v0": "correct implementation",
    "v1": "insert discards the existing tree",
    "v2": "insert duplicates a key instead of replacing it",
    "v3": "insert does not update the value of an existing key",
    "v4": "delete drops the part of the tree above the deleted key",
    "v5": "delete searches the wrong subtree (comparisons reversed)",
    "v6": "union (also used by delete) joins trees ignoring the key order",
    "v7": "union combines overlapping trees incorrectly",
    "v8": "union swaps its arguments in one case (second tree's value can win)",
}
res = {(r["variant"], r["prop"], r["prover"]): r for r in provers}
props = []
for r in provers:
    if r["prop"] not in props:
        props.append(r["prop"])

def found(v, p, pv):
    r = res.get((v, p, pv))
    return r is not None and r["verified"] == "VERIFIED"

def anyp(v, p):
    return any(found(v, p, pv) for pv in PV)

def qrate(v, p, g, b):
    r = qc.get((v, p, g, b))
    if r is None and b == 10000:
        # pairs found in every run at 100 tests were not rerun at 10,000
        r100 = qc.get((v, p, g, 100))
        if r100 is not None and r100["cex"] == r100["runs"]:
            return 1.0
    return None if r is None else r["cex"] / r["runs"]

def paper_fails(v, p):
    return (paper.get(p, {}).get(v, 0) or 0) > 0

pairs = [(v, p) for v in VARIANTS for p in props]
# falsifiable = a genuine counterexample was found here (by a prover, verified
# in GHC, or by QuickCheck); the paper's failures alone do not count, because
# the paper also tests invalid trees (its generator inserts with the buggy insert)
falsifiable = [(v, p) for v, p in pairs
               if anyp(v, p) or any((qrate(v, p, g, b) or 0) > 0 for g in ("basic", "custom") for b in budgets)]
F = set(falsifiable)
wrong = [r for r in provers if r["counterexample"] and r["verified"] != "VERIFIED"]

out = []
w = out.append
w("# " + (title or "hs2fol on the \"How to Specify It!\" benchmarks") + "\n")
w("John Hughes, *How to Specify It! A Guide to Writing Properties of Pure Functions* (TFP 2019): "
  "a binary search tree implementation with 8 bugs, and properties of five kinds (invariants, "
  "postconditions, metamorphic, preservation of equivalence, model-based).  Code and properties from "
  "[rjmh/how-to-specify-it](https://github.com/rjmh/how-to-specify-it) (commit 4cb45ea), adapted in "
  "`benchmarks/hts/` (see the header of `Spec.hs`): keys and values are `Nat`, every tree argument has "
  "the precondition `valid t ==>`, and the equivalence properties take two trees with the precondition "
  "`toList t == toList t'`.  44 properties × 9 versions (correct + 8 bugs) = %d problems.\n" % len(pairs))
w("Provers: E 3.5.12, Vampire 5.1.2, Twee; every run first with a 10 s limit, then every prover that gave "
  "no answer on a pair known to be falsifiable again with 60 s.  Answers count only if GHC verifies them.  "
  "QuickCheck: *basic* = type-directed generators (random tree shapes and keys; mostly invalid trees, "
  "discarded by the preconditions), *custom* = the paper's generators (trees built by insertion, the "
  "`Equivs` generator for equivalent pairs); %s.\n" % (
      "100 runs × 100 tests" + (" and 20 runs × 10,000 tests" if 10000 in budgets else "")))

w("## Summary\n")
w("A pair (version, property) counts as *falsifiable* if some method found a genuine counterexample "
  "(a prover answer verified in GHC, or a QuickCheck failure): %d of the %d pairs (none for the correct version).  "
  "%d pairs fail in the paper's measurements but have no counterexample here (see the end of the report)." % (
      len(F), len(pairs), sum(1 for x in pairs if paper_fails(*x) and x not in F)))
w("")
w("| method | falsifiable pairs found (of %d) |" % len(F))
w("|---|---|")
for pv in PV:
    w("| %s | %d |" % (pv, sum(1 for x in F if found(x[0], x[1], pv))))
w("| any prover | %d |" % sum(1 for x in F if anyp(*x)))
for g in ("basic", "custom"):
    for b in budgets:
        some = sum(1 for (v, p) in F if (qrate(v, p, g, b) or 0) > 0)
        half = sum(1 for (v, p) in F if (qrate(v, p, g, b) or 0) >= 0.5)
        allr = sum(1 for (v, p) in F if (qrate(v, p, g, b) or 0) == 1.0)
        w("| QuickCheck %s, %d tests: in some run / >= 50%% of runs / all runs | %d / %d / %d |" % (g, b, some, half, allr))
w("| the paper's measurements (QuickCheck, up to 10^6 tests, paper's generator) | %d |" % sum(1 for x in F if paper_fails(*x)))
w("")
w("Prover answers on pairs not known to be falsifiable (incl. all 44 for the correct version): %d.  "
  "Answers that did not verify: %d.\n" % (
      sum(1 for (v, p, pv), r in res.items() if (v, p) not in F and r["counterexample"]), len(wrong)))

disc = os.path.join(os.path.dirname(os.path.abspath(rdir)), "HTS_GEN_DISCUSSION.md" if baseline else "HTS_DISCUSSION.md")
if os.path.exists(disc):
    w(open(disc).read())

if baseline:
    base = {(r["variant"], r["prop"], r["prover"]): r for r in json.load(open(os.path.join(baseline, "provers.json")))}
    def bfound(v, p, pv):
        r = base.get((v, p, pv))
        return r is not None and r["verified"] == "VERIFIED"
    w("## Generator style vs precondition style\n")
    w("Precondition style: `benchmarks/hts/Spec.hs` (`valid t ==>` on every tree), results in `results/hts`.  "
      "Generator style: `benchmarks/hts/SpecGen.hs` (trees built from insertion lists), results here.  "
      "Same provers, limits and falsifiable pairs.\n")
    w("| version | falsifiable | " + " | ".join("%s (prec → gen)" % pv for pv in PV) + " | any prover (prec → gen) |")
    w("|---|---|---|---|---|---|")
    for v in VARIANTS[1:]:
        fv = [p for p in props if (v, p) in F]
        cells = ["%d → %d" % (sum(1 for p in fv if bfound(v, p, pv)), sum(1 for p in fv if found(v, p, pv))) for pv in PV]
        anyb = sum(1 for p in fv if any(bfound(v, p, pv) for pv in PV))
        w("| %s | %d | %s | %d → %d |" % (v, len(fv), " | ".join(cells), anyb, sum(1 for p in fv if anyp(v, p))))
    tot = ["%d → %d" % (sum(1 for x in F if bfound(x[0], x[1], pv)), sum(1 for x in F if found(x[0], x[1], pv))) for pv in PV]
    w("| total | %d | %s | %d → %d |" % (len(F), " | ".join(tot), sum(1 for x in F if any(bfound(x[0], x[1], pv) for pv in PV)),
                                        sum(1 for x in F if anyp(*x))))
    w("")
    gained = [(v, p) for v, p in sorted(F) if anyp(v, p) and not any(bfound(v, p, pv) for pv in PV)]
    lost = [(v, p) for v, p in sorted(F) if not anyp(v, p) and any(bfound(v, p, pv) for pv in PV)]
    w("Found only in generator style (%d): %s.\n" % (len(gained), ", ".join("%s `%s`" % x for x in gained) or "none"))
    w("Found only in precondition style (%d): %s.\n" % (len(lost), ", ".join("%s `%s`" % x for x in lost) or "none"))

w("## Per bug\n")
w("| version | bug | falsifiable | E | Vampire | Twee | any prover | QC basic 100 (≥50%) | QC custom 100 (≥50%) | paper |")
w("|---|---|---|---|---|---|---|---|---|---|")
for v in VARIANTS:
    fv = [p for p in props if (v, p) in F]
    w("| %s | %s | %d | %d | %d | %d | %d | %d | %d | %d |" % (
        v, BUGS[v], len(fv), *[sum(1 for p in fv if found(v, p, pv)) for pv in PV],
        sum(1 for p in fv if anyp(v, p)),
        sum(1 for p in fv if (qrate(v, p, "basic", 100) or 0) >= 0.5),
        sum(1 for p in fv if (qrate(v, p, "custom", 100) or 0) >= 0.5),
        sum(1 for p in fv if paper_fails(v, p))))
w("")

def qcell(v, p, g, b):
    r = qc.get((v, p, g, b))
    if r is None and qrate(v, p, g, b) == 1.0:
        return "100%"
    if r is None:
        return "?"
    s = "%d%%" % round(100 * r["cex"] / r["runs"])
    if r["gaveup"]:
        s += " (gave up %d%%)" % round(100 * r["gaveup"] / r["runs"])
    return s

def pcell(v, p):
    xs = []
    for pv in PV:
        r = res.get((v, p, pv))
        if r and r["verified"] == "VERIFIED":
            xs.append("%s %.1fs" % (pv, r["time"]))
    return ", ".join(xs) if xs else "–"

w("## Falsifiable pairs QuickCheck does not find reliably (custom generator, 100 tests, < 100% of runs)\n")
w("| version | property | provers | QC basic 100 | QC custom 100 |" + (" QC basic 10k | QC custom 10k |" if 10000 in budgets else "") + " paper MTTF |")
w("|---|---|---|---|---|" + ("---|---|" if 10000 in budgets else "") + "---|")
for v, p in sorted(F, key=lambda x: (x[0], props.index(x[1]))):
    if (qrate(v, p, "custom", 100) or 0) >= 1.0:
        continue
    row = "| %s | `%s` | %s | %s | %s |" % (v, p, pcell(v, p), qcell(v, p, "basic", 100), qcell(v, p, "custom", 100))
    if 10000 in budgets:
        row += " %s | %s |" % (qcell(v, p, "basic", 10000), qcell(v, p, "custom", 10000))
    m = paper.get(p, {}).get(v, 0) or 0
    row += " %s |" % ("%.0f" % m if m else "never")
    w(row)
w("")

w("## Falsifiable pairs the provers miss\n")
w("| version | property | QC basic 100 | QC custom 100 | paper MTTF |")
w("|---|---|---|---|---|")
for v, p in sorted(F, key=lambda x: (x[0], props.index(x[1]))):
    if anyp(v, p):
        continue
    m = paper.get(p, {}).get(v, 0) or 0
    w("| %s | `%s` | %s | %s | %s |" % (v, p, qcell(v, p, "basic", 100), qcell(v, p, "custom", 100), "%.0f" % m if m else "never"))
w("")

w("## Pairs that fail in the paper but not here\n")
w("The paper's generators build trees with the variant's own `insert`.  Under bug 2 (duplicate keys) these "
  "trees are not valid BSTs, and properties of `delete`, `find` or `union` then fail on them; under bug 1 "
  "(insert discards the tree) the `Equivs` generator produces pairs of trees that are *not* equivalent.  Here "
  "every tree argument must be valid and the equivalence is a precondition, so these failures disappear "
  "(they are failures of the generator, not of the operation under test).\n")
w("| version | property | paper MTTF | QC custom 10k |")
w("|---|---|---|---|")
for v, p in pairs:
    if paper_fails(v, p) and (v, p) not in F:
        w("| %s | `%s` | %.0f | %s |" % (v, p, paper[p][v], qcell(v, p, "custom", 10000)))
w("")

w("## All pairs\n")
w("Cell: provers that found a verified counterexample (E, V, T), `/`, QuickCheck at 100 tests with "
  "basic (b) / custom (c) generators in ≥ 50% of runs; `p` = fails in the paper's measurements; "
  "`·` = no counterexample found by anything.\n")
w("| property | " + " | ".join(VARIANTS[1:]) + " |")
w("|---|" + "---|" * 8)
for p in props:
    cells = []
    for v in VARIANTS[1:]:
        s = "".join(x for x, pv in zip("EVT", PV) if found(v, p, pv))
        q = ("b" if (qrate(v, p, "basic", 100) or 0) >= 0.5 else "") + ("c" if (qrate(v, p, "custom", 100) or 0) >= 0.5 else "")
        c = (s or "–") + "/" + (q or "–") + (" p" if paper_fails(v, p) else "")
        cells.append(c if (v, p) in F else "·")
    w("| `%s` | %s |" % (p, " | ".join(cells)))
w("")

w("## Example counterexamples (first verified prover answer per pair)\n")
w("| version | property | counterexample |")
w("|---|---|---|")
for v, p in sorted(F, key=lambda x: (x[0], props.index(x[1]))):
    for pv in PV:
        r = res.get((v, p, pv))
        if r and r["verified"] == "VERIFIED":
            w("| %s | `%s` | `%s` |" % (v, p, r["counterexample"].replace("|", "\\|")))
            break
w("")
print("\n".join(out))
