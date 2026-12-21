#!/usr/bin/env python3
"""summarize-racq.py run-st-racq-*.txt...: T1680's summary, summarize.py's with the prefix P and the extra word.

Question rows per (K, wait, prefix): rows, builds, buffers, stale buffers, other buffers, extra-word reads, stale and other
extra words; the same per flood. Calibration rows per (K, wait, prefix, flood): rows firing (any stale buffer) of all and of
those with the signal sent after the writes (dly >= 0), stale and mixed buffers, the largest dly >= 0 still stale, the
smallest stale gap; extra words stale at dly < 0 and at dly >= 0. Edge, per file: question shapes (wait, prefix, size,
flood) whose own calibration fired before the writes (dly < 0) and after them (dly >= 0), and those not firing after them,
by flood. A file's K comes from its rows (K= when not 2)."""
import re
import sys
from collections import Counter, defaultdict


def rows(path):
    build = re.sub(r"^run-st-racq-|\.txt$", "", path.rsplit("/", 1)[-1])
    for line in open(path):
        if "mode=" not in line or "tiles=" not in line:
            continue
        d = dict(kv.split("=", 1) for kv in line.split() if "=" in kv)
        d["build"] = build
        d["K"] = d.get("K", "2")
        yield d


def main(paths):
    q = defaultdict(lambda: [0, 0, 0, 0, 0, 0, 0, set()])   # rows, tiles, stale, other, xreads, xstale, xother, builds
    qf = defaultdict(lambda: [0, 0, 0, 0])                  # per flood: tiles, stale, xreads, xstale
    cal = defaultdict(lambda: [0, 0, 0, 0, 0, 0, 0, 1 << 62, -1, 0, 0, 0, 0])
    # rows, fired, rows dly>=0, fired dly>=0, tiles, stale tiles, mixed, min gap, max dly>=0 stale, x rows dly<0 fired, x rows dly<0, x rows dly>=0 fired, x rows dly>=0
    place = defaultdict(lambda: [0, 0, 1 << 30, 0, set()])  # rows, same-TPC pairs sum, min gap, max gap, pairs
    edges = []
    for p in paths:
        shapes, before, after = set(), defaultdict(int), defaultdict(int)
        for d in rows(p):
            k = ("K" + d["K"], d["W"], d["P"])
            t, s, o = int(d["tiles"]), int(d["stale_tiles"]), int(d["other_tiles"])
            xr, xs, xo = int(d["x_reads"]), int(d["x_stale"]), int(d["x_other"])
            sk = k + (int(d["N"]), int(d["flood"]))
            pl = place["K" + d["K"]]
            pl[0] += 1; pl[1] += int(d["same_tpc_pairs"]); pl[2] = min(pl[2], int(d["dsmid_min"])); pl[3] = max(pl[3], int(d["dsmid_max"]))
            pl[4].add(d.get("pairs", "74"))
            if d["mode"] == "q":
                shapes.add(sk)
                e = q[k]; e[0] += 1; e[1] += t; e[2] += s; e[3] += o; e[4] += xr; e[5] += xs; e[6] += xo; e[7].add(d["build"])
                f = qf[k + (d["flood"],)]; f[0] += t; f[1] += s; f[2] += xr; f[3] += xs
            elif d["mode"] == "cal":
                dly = int(d["dly"])
                if dly < 0: before[sk] += s > 0
                else: after[sk] += s > 0
                e = cal[k + (d["flood"],)]
                e[0] += 1; e[1] += s > 0; e[4] += t; e[5] += s; e[6] += int(d["mixed_tiles"])
                if dly >= 0:
                    e[2] += 1; e[3] += s > 0
                    if s > 0: e[8] = max(e[8], dly)
                g = int(d["min_stale_gap"])
                if g >= 0: e[7] = min(e[7], g)
                if xr:
                    if dly < 0: e[10] += 1; e[9] += xs > 0
                    else: e[12] += 1; e[11] += xs > 0
        na = [x for x in shapes if not after[x]]
        edges.append(f"{p} shapes {len(shapes)} cal fired before writes {sum(1 for x in shapes if before[x])} "
                     f"after writes {len(shapes) - len(na)}; not after, by flood {dict(sorted(Counter(x[-1] for x in na).items()))} "
                     f"by size {dict(sorted(Counter(x[-2] for x in na).items()))}")
    print("# question rows: K wait prefix | rows builds | buffers | stale buffers | other buffers | extra reads | stale extra | other extra")
    for k in sorted(q):
        e = q[k]
        print(" ".join(k), "|", e[0], len(e[7]), "|", e[1], "|", e[2], "|", e[3], "|", e[4], "|", e[5], "|", e[6])
    print("# question rows per flood: K wait prefix flood | buffers | stale buffers | extra reads | stale extra")
    for k in sorted(qf):
        e = qf[k]
        print(" ".join(k), "|", e[0], "|", e[1], "|", e[2], "|", e[3])
    print("# calibration: K wait prefix flood | rows fired | rows fired at dly>=0 | stale buffers of buffers | mixed | min stale gap | largest dly>=0 stale | extra fired dly<0 | extra fired dly>=0")
    for k in sorted(cal):
        e = cal[k]
        g = e[7] if e[7] != 1 << 62 else -1
        xs = f"{e[9]}/{e[10]} | {e[11]}/{e[12]}" if e[10] + e[12] else "- | -"
        print(" ".join(k), "|", f"{e[1]}/{e[0]}", "|", f"{e[3]}/{e[2]}", "|", f"{e[5]} of {e[4]}", "|", e[6], "|", g, "|", e[8], "|", xs)
    print("# placement: K | rows | pairs per launch | same-TPC pairs per row (mean) | smid gap min-max")
    for k in sorted(place):
        e = place[k]
        print(k, "|", e[0], "|", ",".join(sorted(e[4])), "|", f"{e[1] / e[0]:.1f}", "|", f"{e[2]}-{e[3]}")
    print("# edge per file: question shapes whose own calibration fired before and after the writes")
    for e in edges:
        print("edge", e)


if __name__ == "__main__":
    main(sys.argv[1:])
