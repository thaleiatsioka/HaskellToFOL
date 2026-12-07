#!/usr/bin/env python3
"""Time E, Vampire and Twee on the typed and the untyped encoding of every
property of a benchmark file, everything else equal (default bottom-up order,
same prover commands, same time limit).

usage: timing.py BENCH.hs OUTDIR [--timeout 60] [--reps 3] [--provers vampire,twee,E]

The typed and the untyped problem of the same (property, prover, repetition)
run at the same time, each pinned to its own CPU core (taskset), so both see
the same machine conditions; the cores are swapped between repetitions.
Repetition 0 runs everything; repetitions 1.. only the (property, prover)
pairs where at least one encoding finished before the time limit.
After all prover runs, every output is mapped back with `hs2fol cex`
(including the GHC check), so only verified counterexamples count.
Results: OUTDIR/timing.json, raw outputs in OUTDIR/outputs/.
"""
import argparse
import concurrent.futures as cf
import json
import os
import signal
import subprocess
import sys
import threading
import time

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
from run_provers import PROVERS, expectations  # noqa: E402

HS2FOL = os.path.join(HERE, "..", "bin", "hs2fol")
ENCODINGS = {"untyped": [], "typed": ["--typed-functions"]}


def run_prover(cmd, core, timeout, out_path):
    """Run cmd pinned to one core; return (wall seconds, cpu seconds, timed_out)."""
    t0 = time.time()
    with open(out_path, "w") as out:
        p = subprocess.Popen(["taskset", "-c", str(core)] + cmd, stdout=out, stderr=subprocess.STDOUT,
                             start_new_session=True)
        timed_out = False
        timer = threading.Timer(timeout + 2, lambda: (os.killpg(p.pid, signal.SIGKILL)))
        timer.start()
        _, status, ru = os.wait4(p.pid, 0)
        timer.cancel()
        p.returncode = status
    wall = time.time() - t0
    if wall >= timeout - 1:
        timed_out = True
    return round(wall, 3), round(ru.ru_utime + ru.ru_stime, 3), timed_out


def pair(prop, prover, rep, a):
    """Run the untyped and the typed problem concurrently on cores 0 and 1."""
    res = {}
    cores = {"untyped": rep % 2, "typed": 1 - rep % 2}

    def one(enc):
        prob = os.path.join(a.outdir, "problems", enc, prop + ".p")
        out = os.path.join(a.outdir, "outputs", "%s.%s.%s.r%d.out" % (prop, prover, enc, rep))
        wall, cpu, to = run_prover(PROVERS[prover](prob, a.timeout), cores[enc], a.timeout, out)
        res[enc] = {"prop": prop, "prover": prover, "encoding": enc, "rep": rep, "core": cores[enc],
                    "wall": wall, "cpu": cpu, "timeout": to, "output": out, "problem": prob}

    ts = [threading.Thread(target=one, args=(e,)) for e in ENCODINGS]
    for t in ts:
        t.start()
    for t in ts:
        t.join()
    return [res["untyped"], res["typed"]]


def map_back(r):
    c = subprocess.run([HS2FOL, "cex", r["problem"], r["output"], "--prover", r["prover"]],
                       stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=600)
    out = c.stdout.decode("utf-8", "replace")
    import re
    m = re.search(r"HS2FOL-CEX: (.*)", out)
    r["counterexample"] = m.group(1) if m else None
    m = re.search(r"HS2FOL-VERIFY: (\S+)", out)
    r["verified"] = m.group(1) if m else None
    r["ill_typed"] = bool(re.search(r"HS2FOL-RESULT: ILL-TYPED", out))
    return r


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("bench")
    ap.add_argument("outdir")
    ap.add_argument("--timeout", type=int, default=60)
    ap.add_argument("--reps", type=int, default=3)
    ap.add_argument("--provers", default="vampire,twee,E")
    ap.add_argument("--only", default="")
    a = ap.parse_args()
    os.makedirs(os.path.join(a.outdir, "outputs"), exist_ok=True)
    for enc, flags in ENCODINGS.items():
        d = os.path.join(a.outdir, "problems", enc)
        os.makedirs(d, exist_ok=True)
        subprocess.run([HS2FOL, "translate", a.bench, "-o", d] + flags, check=True,
                       stdout=subprocess.DEVNULL)
    exp, _ = expectations(a.bench)
    props = [p for p in exp if os.path.exists(os.path.join(a.outdir, "problems", "untyped", p + ".p"))]
    if a.only:
        props = [p for p in props if p in a.only.split(",")]
    provers = a.provers.split(",")
    log = open(os.path.join(a.outdir, "timing.log"), "a")
    results = []
    for rep in range(a.reps):
        for prop in props:
            for prover in provers:
                if rep > 0:
                    prev = [r for r in results if r["prop"] == prop and r["prover"] == prover and r["rep"] == 0]
                    if all(r["timeout"] for r in prev):
                        continue
                rs = pair(prop, prover, rep, a)
                results += rs
                line = "r%d %-28s %-8s untyped %7.2fs%s  typed %7.2fs%s" % (
                    rep, prop, prover, rs[0]["wall"], " T" if rs[0]["timeout"] else "  ",
                    rs[1]["wall"], " T" if rs[1]["timeout"] else "  ")
                print(line, flush=True)
                log.write(line + "\n")
                log.flush()
                json.dump(results, open(os.path.join(a.outdir, "timing.json"), "w"), indent=1)
    # map back and verify (after all timed runs, so it does not disturb them)
    with cf.ThreadPoolExecutor(max_workers=2) as ex:
        results = list(ex.map(map_back, results))
    for r in results:
        r["expect"] = exp.get(r["prop"])
        r["same_problem"] = open(os.path.join(a.outdir, "problems", "untyped", r["prop"] + ".p")).read() == \
            open(os.path.join(a.outdir, "problems", "typed", r["prop"] + ".p")).read()
    json.dump(results, open(os.path.join(a.outdir, "timing.json"), "w"), indent=1)
    print("done", flush=True)


if __name__ == "__main__":
    main()
