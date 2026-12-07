#!/usr/bin/env python3
"""Summarise OUTDIR/timing.json (from timing.py) as Markdown.
usage: timing_report.py OUTDIR > TIMING.md"""
import json
import math
import os
import statistics as st
import sys

rdir = sys.argv[1]
R = json.load(open(os.path.join(rdir, "timing.json")))
provers = ["vampire", "twee", "E"]
props = []
for r in R:
    if r["prop"] not in props:
        props.append(r["prop"])
T = R[0]["wall"] if False else 60


def runs(prop, prover, enc):
    return [r for r in R if r["prop"] == prop and r["prover"] == prover and r["encoding"] == enc]


def solved(r):
    return r["verified"] == "VERIFIED" and not r["timeout"]


def med(xs):
    return st.median(xs) if xs else None


def fmt(x):
    if x is None:
        return "–"
    return "%.2f" % x if x < 10 else "%.1f" % x


def cell(rs):
    """median wall time over the repetitions; a failed repetition counts as the limit."""
    if not rs:
        return None, 0, 0
    ok = sum(1 for r in rs if solved(r))
    ts = [r["wall"] if solved(r) else float("inf") for r in rs]
    return med(ts), ok, len(rs)


w = sys.stdout.write
w("# Typed vs untyped encoding: prover time on the Isabelle suite\n\n")
w("Same properties, same prover commands, same 60 s limit, same (bottom-up) axiom order; "
  "only the encoding of function arguments differs (`hs2fol translate` with and without "
  "`--typed-functions`).  The typed and untyped problem of each (property, prover, repetition) "
  "ran simultaneously, each pinned to its own core of a 2-core machine, with the cores swapped "
  "between repetitions.  Up to 5 repetitions (only 1 if both encodings hit the limit in the first).  "
  "A run counts as solved only if `hs2fol cex` maps the answer back and GHC verifies it.  "
  "Times are wall-clock seconds of the prover process, median over the repetitions "
  "(an unsolved repetition counts as ∞).  Raw data: `results/timing/timing.json`; "
  "script: `scripts/timing.py`.\n\n")

same = {p: all(r["same_problem"] for r in R if r["prop"] == p) for p in props}
diffp = [p for p in props if not same[p]]
w("%d of the %d properties have function-typed arguments, so their typed and untyped problems "
  "differ.  For the other %d the two problems are byte-for-byte identical: their timings "
  "measure only noise and serve as a control.\n\n" % (len(diffp), len(props), len(props) - len(diffp)))

# summary per prover
w("## Summary\n\n")
w("| prover | problems | solved untyped | solved typed | total median time untyped | typed | "
  "geometric mean ratio typed/untyped (both solved) | faster: untyped / typed / tie |\n|---|---|---|---|---|---|---|---|\n")
for group, ps in [("with function arguments", diffp), ("identical (control)", [p for p in props if same[p]])]:
    for pv in provers:
        su = st_ = 0
        tu = tt = 0.0
        ratios = []
        fu = ft = tie = 0
        for p in ps:
            mu, oku, nu = cell(runs(p, pv, "untyped"))
            mt, okt, nt = cell(runs(p, pv, "typed"))
            su += mu is not None and mu != float("inf")
            st_ += mt is not None and mt != float("inf")
            if mu not in (None, float("inf")) and mt not in (None, float("inf")):
                tu += mu
                tt += mt
                ratios.append(max(mt, 0.005) / max(mu, 0.005))
                d = mt - mu
                if abs(d) <= max(0.05, 0.1 * min(mu, mt)):
                    tie += 1
                elif d > 0:
                    fu += 1
                else:
                    ft += 1
        gm = math.exp(sum(map(math.log, ratios)) / len(ratios)) if ratios else None
        w("| %s (%s) | %d | %d | %d | %s | %s | %s | %d / %d / %d |\n" % (
            pv, group, len(ps), su, st_, fmt(tu), fmt(tt), ("%.2f" % gm) if gm else "–", fu, ft, tie))
w("\nTotal median time: sum over the properties solved by both encodings.  "
  "Ratio > 1 means the typed encoding is slower.  Tie: difference ≤ max(0.05 s, 10%).\n\n")

for title, ps in [("Properties with function arguments", diffp),
                  ("Properties without function arguments (identical problems, control)",
                   [p for p in props if same[p]])]:
    w("## %s\n\n" % title)
    w("| property | expect | " + " | ".join("%s untyped | %s typed" % (pv, pv) for pv in provers) + " |\n")
    w("|---|---|" + "---|---|" * len(provers) + "\n")
    for p in ps:
        e = next(r["expect"] for r in R if r["prop"] == p)
        cells = []
        for pv in provers:
            for enc in ["untyped", "typed"]:
                m, ok, n = cell(runs(p, pv, enc))
                if m is None:
                    cells.append("")
                elif m == float("inf"):
                    cells.append("– (%d/%d)" % (ok, n) if ok else "–")
                else:
                    cells.append(fmt(m) + ("" if ok == n else " (%d/%d)" % (ok, n)))
        w("| `%s` | %s | %s |\n" % (p, e or "", " | ".join(cells)))
    w("\n– = not solved within 60 s (in more than half of the repetitions); (k/n) = solved in k of n "
      "repetitions.\n\n")
