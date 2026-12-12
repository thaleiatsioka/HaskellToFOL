#!/usr/bin/env python3
"""A symbol precedence for E's LPO that follows the Haskell program:
a function is above the functions it calls, defined functions are above
constructors.

usage: precedence.py PROBLEM.p   -> prints  f1>f2>...>fn

The call graph is read from the axioms: for an equation (or conditional
equation) whose left-hand side has head f, every symbol in its right-hand
side, its conditions and the arguments of its left-hand side is "called" by
f.  Strongly connected components (recursion, also through auxiliary case
functions or `app`) are ordered so that callers come first; inside a
component the symbols keep the order in which their first equation appears
in the file.  Symbols without equations (constructors, closures, builders)
come last.  The property comes first.
"""
import re
import sys

src = open(sys.argv[1]).read()
lines = [l for l in src.split("\n") if l.startswith("fof(") or l.startswith("tff(")]
ident = re.compile(r"(?<![A-Za-z0-9_$])\$?[a-z][A-Za-z0-9_]*")


def syms(t):
    return [s for s in ident.findall(t) if not s.startswith("$")]


def split_eq(body):
    """lhs, rest  for  [![..]:] [(cond => ] lhs = rhs"""
    body = re.sub(r"^!\[[^\]]*\]:\s*", "", body.strip())
    cond = ""
    if body.startswith("(") and "=>" in body:
        cond, body = body.split("=>", 1)
        body = body.strip()
        if body.endswith(")"):
            body = body[:-1]
    m = re.match(r"(\$?[a-z][A-Za-z0-9_]*)(\(.*?\))?\s*=\s*(.*)$", body)
    if not m:
        return None
    # find the top-level '=' of the conclusion
    depth = 0
    for i, ch in enumerate(body):
        if ch == "(":
            depth += 1
        elif ch == ")":
            depth -= 1
        elif ch == "=" and depth == 0 and body[i - 1:i] != "!" and body[i + 1:i + 2] != ">":
            return body[:i].strip(), body[i + 1:].strip(), cond
    return None


order, calls, prop = [], {}, None
for l in lines:
    m = re.match(r"(?:fof|tff)\(([^,]+), (axiom|conjecture), (.*)\)\.\s*$", l)
    if not m:
        continue
    kind, body = m.group(2), m.group(3)
    if kind == "conjecture":
        b = re.sub(r"^\?\[[^\]]*\]:\s*", "", body)
        h = ident.match(b.lstrip("~( "))
        prop = h.group(0) if h else None
        continue
    e = split_eq(body)
    if not e:
        continue
    lhs, rhs, cond = e
    hm = ident.match(lhs)
    if not hm:
        continue
    h = hm.group(0)
    if h not in calls:
        calls[h] = set()
        order.append(h)
    calls[h] |= set(syms(lhs[len(h):]) + syms(rhs) + syms(cond)) - {h}

defined = set(calls)
allsyms = []
for l in lines:
    body = re.sub(r"^(?:fof|tff)\([^,]+, \w+, ", "", l)
    for s in syms(body):
        if s not in allsyms:
            allsyms.append(s)

# Tarjan's SCCs over defined symbols
index, low, onstack, stack, comps, cnt = {}, {}, set(), [], [], [0]
sys.setrecursionlimit(100000)


def strong(v):
    index[v] = low[v] = cnt[0]
    cnt[0] += 1
    stack.append(v)
    onstack.add(v)
    for w in calls.get(v, ()):
        if w not in defined:
            continue
        if w not in index:
            strong(w)
            low[v] = min(low[v], low[w])
        elif w in onstack:
            low[v] = min(low[v], index[w])
    if low[v] == index[v]:
        comp = []
        while True:
            w = stack.pop()
            onstack.discard(w)
            comp.append(w)
            if w == v:
                break
        comps.append(comp)


for v in order:
    if v not in index:
        strong(v)
# Tarjan emits components callees-first; reverse for callers-first
pos = {s: i for i, s in enumerate(order)}
ranked = []
for comp in reversed(comps):
    ranked += sorted(comp, key=lambda s: pos[s])
if prop and prop in ranked:
    ranked.remove(prop)
    ranked.insert(0, prop)
rest = [s for s in allsyms if s not in defined]
print(">".join(ranked + rest))
