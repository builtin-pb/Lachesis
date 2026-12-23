#!/usr/bin/env python3
"""A line per row and CTA of out.txt: stale cells in the question rows, and the calibration in the question's own offset bin.

usage: summary.py out.txt

`scaleA`, `first`, `second` are the stale cells of scale_A, of the first four columns of scale_B (or of A) and of the
second four. The question rows (at-once, clocked, at-once-again) are summed. The calibration (other-warp) is given in the
offset bin that holds most of the clocked question's trials (`at`), and in all bins at or past the last copy's issue (`past`).
"""
import re, sys
from collections import defaultdict

row, bins = defaultdict(dict), defaultdict(dict)
for l in open(sys.argv[1]):
    if l.startswith(("DEVICE", "CUDA_ERROR", "exit", "DONE")): print(l.strip())
    if m := re.match(r"(ROW|BIN) (\S+) (\S+) rank=(\d)(?: off=(\S+)\s+)? ?trials=(\d+) new=(\d+) staleA=(\d+) stale1=(\d+) stale2=(\d+) other=(\d+)", l):
        k, name, mode, r, off, *n = m.groups(); n = list(map(int, n))
        (row if k == "ROW" else bins)[name, int(r)][mode if k == "ROW" else (mode, off)] = n

def add(xs): return [sum(c) for c in zip(*xs)] if xs else [0] * 6
def show(n): return f"trials={n[0]} new={n[1]} scaleA={n[2]} first={n[3]} second={n[4]}" + (f" OTHER={n[5]}" if n[5] else "")

for key, r in row.items():
    b = bins[key]; name = f"{key[0]} cta{key[1]}"
    w, d = r["waited"], r["mma-first"]
    # every cell a copy was to change is new when the copies are waited for and old when the MMA is first
    half = "/B+4/" in key[0]   # copies [sfb+4] alone: the first half has no new value to wait for
    ctl = "ok" if sum(w[2:]) == 0 and (d[1] == d[4] if half else d[1] == 0) else "FAIL"
    p = r.get("probe-ld")
    print(f"{name} control={ctl}" + (f" pending_at_ld={p[4]}/{p[1] + p[4] + p[5]}" if p else ""))
    print("   question ", show(add([r[m] for m in ("at-once", "clocked", "at-once-again")])),
          "clocked_bins=" + ",".join(f"{o}:{v[0]}" for (m, o), v in b.items() if m == "clocked"))
    q = {o: v[0] for (m, o), v in b.items() if m == "clocked"}
    at = max(q, key=q.get)
    c = {o: v for (m, o), v in b.items() if m == "other-warp" and o != "<0"}
    print(f"   cal at {at:7} (the question's in {100 * q[at] / sum(q.values()):.1f}% of trials) ", show(c.get(at, [0] * 6)))
    print("   cal past", show(add(list(c.values()))), "stale in bins " + ",".join(o for o, v in c.items() if sum(v[2:])))
