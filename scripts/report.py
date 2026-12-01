#!/usr/bin/env python3
"""Merge prover and QuickCheck results into a Markdown report.

usage: report.py BENCH.hs RESULTDIR > REPORT.md
expects RESULTDIR/provers.json, RESULTDIR/quickcheck_100.jsonl, RESULTDIR/quickcheck_10000.jsonl
"""
import json
import os
import re
import sys

bench, rdir = sys.argv[1], sys.argv[2]
provers = json.load(open(os.path.join(rdir, "provers.json")))
qc = {}
for budget in (100, 10000):
    path = os.path.join(rdir, "quickcheck_%d.jsonl" % budget)
    if os.path.exists(path):
        for line in open(path):
            r = json.loads(line)
            qc[(r["prop"], r["generator"], budget)] = r

src = open(bench).read()
props, expect, isa, has_ante = [], {}, {}, {}
cur_e, cur_i = None, None
lines = src.splitlines()
for i, line in enumerate(lines):
    m = re.match(r"--\s*@expect\s+(\S+)", line)
    if m:
        cur_e = m.group(1)
    m = re.match(r"--\s*@isabelle\s+(.*)", line)
    if m:
        cur_i = m.group(1).strip()
    m = re.match(r"(prop\w*)\s*::", line)
    if m:
        p = m.group(1)
        props.append(p)
        expect[p], isa[p] = cur_e, cur_i
        body = []
        for l2 in lines[i + 1:]:
            if not l2.strip() or l2.startswith("--"):
                break
            body.append(l2)
        has_ante[p] = "==>" in "\n".join(body)
        cur_e, cur_i = None, None

PV = ["E", "vampire", "twee"]
res = {(r["prop"], r["prover"]): r for r in provers if r.get("order", "default") == "default"}
orders = {}
for r in provers:
    orders.setdefault((r["prop"], r["prover"]), []).append(r)


def found(p, pv):
    r = res.get((p, pv))
    return r is not None and r["verified"] == "VERIFIED"


def pcell(p, pv):
    r = res.get((p, pv))
    if r is None:
        return "?"
    if r["verified"] == "VERIFIED":
        return "**%.1fs**" % r["time"]
    if r["counterexample"]:
        return "wrong (%s)" % r["verified"]
    if r.get("ill_typed"):
        return "ill-typed"
    return "–"


def qrate(p, g, b):
    r = qc.get((p, g, b))
    if r is None:
        return None
    return r["cex"] / r["runs"]


def qcell(p, g, b):
    r = qc.get((p, g, b))
    if r is None:
        return "?"
    s = "%d%%" % round(100 * r["cex"] / r["runs"])
    extra = []
    if r["gaveup"]:
        extra.append("gave up %d%%" % round(100 * r["gaveup"] / r["runs"]))
    if r["exception"]:
        extra.append("exception %d%%" % round(100 * r["exception"] / r["runs"]))
    if extra:
        s += " (" + ", ".join(extra) + ")"
    return s


def example(p):
    for pv in PV:
        r = res.get((p, pv))
        if r and r["verified"] == "VERIFIED":
            return r["counterexample"]
    return ""


cex_props = [p for p in props if expect[p] == "counterexample"]
none_props = [p for p in props if expect[p] == "none"]
out = []
w = out.append

w("# hs2fol on the Isabelle Quickcheck examples\n")
w("Benchmarks: `benchmarks/isabelle/Isabelle.hs` (Haskell versions of the lemmas of "
  "Isabelle2025 `HOL/Quickcheck_Examples/Quickcheck_Examples.thy`).  "
  "Provers: E %s, Vampire %s, Twee (git HEAD), 60 s wall-clock each.  "
  "A prover answer counts only if hs2fol maps it back to Haskell values and GHC confirms that "
  "the property evaluates to `False` (no exception, antecedent true).\n" % ("3.5.12", "5.1.2"))
w("QuickCheck 2.14.3: success rate = fraction of independent runs (different seeds) that report a "
  "genuine counterexample; 100 runs with the default budget of 100 tests, 20 runs with 10,000 tests "
  "(default `maxDiscardRatio` 10).  *basic* = type-directed generators, *custom* = property-aware "
  "generators (see `benchmarks/isabelle/QC.hs`).\n")

# summary
w("## Summary\n")
n = len(cex_props)
any_found = [p for p in cex_props if any(found(p, pv) for pv in PV)]
w("| | properties with a counterexample (%d) | of which with `==>` (%d) |" % (n, sum(has_ante[p] for p in cex_props)))
w("|---|---|---|")
for pv in PV:
    f = [p for p in cex_props if found(p, pv)]
    w("| %s | %d | %d |" % (pv, len(f), sum(has_ante[p] for p in f)))
w("| any prover | %d | %d |" % (len(any_found), sum(has_ante[p] for p in any_found)))
for g in ("basic", "custom"):
    for b in (100, 10000):
        rel = [p for p in cex_props if (qrate(p, g, b) or 0) >= 0.5]
        alw = [p for p in cex_props if (qrate(p, g, b) or 0) == 1.0]
        w("| QuickCheck %s, %d tests: found in >= 50%% of runs (in all runs) | %d (%d) | %d (%d) |" % (
            g, b, len(rel), len(alw), sum(has_ante[p] for p in rel), sum(has_ante[p] for p in alw)))
w("")
w("Prover answers from which no well-typed counterexample could be built (default order): %d.  "
  "Answers that did not verify in GHC: %d.\n" % (
      sum(1 for r in res.values() if r.get("ill_typed")),
      sum(1 for r in res.values() if r["counterexample"] and r["verified"] != "VERIFIED")))
w("Properties without a counterexample (%d): number of prover answers = %d (expected 0)." % (
    len(none_props), sum(1 for p in none_props for pv in PV if res.get((p, pv), {}).get("counterexample"))))
w("")

disc = os.path.join(os.path.dirname(os.path.abspath(rdir)), "DISCUSSION.md")
if os.path.exists(disc):
    w(open(disc).read())

# provers beat QC
w("## Where the provers find a counterexample and QuickCheck does not (reliably)\n")
w("| property | `==>` | provers | QC basic 100 | QC basic 10k | QC custom 100 | QC custom 10k |")
w("|---|---|---|---|---|---|---|")
for p in cex_props:
    if not any(found(p, pv) for pv in PV):
        continue
    rates = [qrate(p, g, b) for g in ("basic", "custom") for b in (100, 10000)]
    if all(r is not None and r == 1.0 for r in rates):
        continue
    w("| `%s` | %s | %s | %s | %s | %s | %s |" % (
        p, "yes" if has_ante[p] else "", ", ".join(pv for pv in PV if found(p, pv)),
        qcell(p, "basic", 100), qcell(p, "basic", 10000), qcell(p, "custom", 100), qcell(p, "custom", 10000)))
w("")

# full table
w("## All properties\n")
w("Prover columns: time to a verified counterexample, `–` = no answer within 60 s.\n")
w("| property | expect | `==>` | E | Vampire | Twee | QC basic 100 | QC basic 10k | QC custom 100 | QC custom 10k |")
w("|---|---|---|---|---|---|---|---|---|---|")
for p in props:
    w("| `%s` | %s | %s | %s | %s | %s | %s | %s | %s | %s |" % (
        p, "cex" if expect[p] == "counterexample" else "none", "yes" if has_ante[p] else "",
        pcell(p, "E"), pcell(p, "vampire"), pcell(p, "twee"),
        qcell(p, "basic", 100), qcell(p, "basic", 10000), qcell(p, "custom", 100), qcell(p, "custom", 10000)))
w("")

# order sensitivity
if any(r.get("order", "default") != "default" for r in provers):
    w("## Sensitivity to the order of the axioms\n")
    w("Every falsifiable property was also run with its axioms in 3 random orders (conjecture last). "
      "Cells: number of the 4 orders (default + 3 shuffles) that gave a verified counterexample, "
      "and the range of solving times.  Only properties where some prover is not 4/4 are listed.\n")
    w("| property | E | Vampire | Twee |")
    w("|---|---|---|---|")
    def ocell(p, pv):
        rs = orders.get((p, pv), [])
        ok = [r for r in rs if r["verified"] == "VERIFIED"]
        s = "%d/%d" % (len(ok), len(rs))
        if ok:
            ts = [r["time"] for r in ok]
            s += " (%.1f–%.1fs)" % (min(ts), max(ts)) if len(ts) > 1 else " (%.1fs)" % ts[0]
        return s
    for p in cex_props:
        cells = [ocell(p, pv) for pv in PV]
        if all(c.startswith("4/4") for c in cells):
            continue
        w("| `%s` | %s |" % (p, " | ".join(cells)))
    tot = {pv: sum(1 for p in cex_props for r in orders.get((p, pv), []) if r["verified"] == "VERIFIED") for pv in PV}
    n_runs = {pv: sum(len(orders.get((p, pv), [])) for p in cex_props) for pv in PV}
    w("")
    w("Verified answers over all orders: " + ", ".join("%s %d/%d" % (pv, tot[pv], n_runs[pv]) for pv in PV) +
      "; properties solved by some prover in at least one order: %d/%d.\n" % (
          sum(1 for p in cex_props if any(r["verified"] == "VERIFIED" for pv in PV for r in orders.get((p, pv), []))), len(cex_props)))
    wrong = [r for r in provers if r["counterexample"] and r["verified"] != "VERIFIED"]
    w("Answers that did not verify (any order): %d.  Answers from which no well-typed counterexample "
      "could be built (any order): %d.\n" % (len(wrong), sum(1 for r in provers if r.get("ill_typed"))))

w("## Counterexamples found by the provers (as Haskell)\n")
w("| property | Isabelle lemma | counterexample (first verified answer) |")
w("|---|---|---|")
for p in cex_props:
    e = example(p)
    w("| `%s` | %s | %s |" % (p, (isa[p] or "").replace("|", "\\|"), ("`" + e.replace("|", "\\|") + "`") if e else "–"))
w("")
print("\n".join(out))
