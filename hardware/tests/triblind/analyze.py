#!/usr/bin/env python3
"""ours's counting rules (frozen with the verdicts, before any GPU run) and its tallies.

usage: analyze.py INDEX.json VERDICTS.tsv GUARD.tsv RESULTS.tsv [RESULTS.tsv ...]

Verdicts (the checker's text, verdicts.tsv column 6) map to two parts:
- the program: `clean`; `race` (bad, its only fault a race: `bad [race], …`); `bad` (any other fault: hang,
  undefined, leftover, …); `undecided` (`UNDECIDED …`: the search hit its time limit); `refused`; `notcov`.
- the outcome: `forbidden` (`outcome forbidden`), `admitted` (`outcome admitted`), else `open` (`outcome not found
  (…)` and the rest), which counts as undecided.
A file runs on the GPU only if its program is `clean` or `race` (none that may hang, is undefined, undecided or
refused). A `forbidden` verdict stands only if its file's guard passed: the same program with every read `_` and no
`final` is admitted (guard.tsv; a miscounted `reads` line would otherwise read as forbidden).
Results lines are blindrun's: name OK launches c0..c7 seconds (c0 instances showing the outcome, c1 instances with a
read or final value no write to its location gives, c2 instances, c3 rendezvous given up), or HANG / FAULT / LOADFAIL.
Several results files of one toolchain are summed per program; toolchains are never pooled (one call per toolchain).
Calibration (K = 3): a twin calibrates its edge when its outcome is admitted, its program is `clean` or `race`, it
ran without HANG or FAULT, and its outcome was seen in at least K instances. A program forbidden (guard passed) is
**strictly calibrated** when every twin calibrates, **calibrated** (the brief's sense) when at least one does. The
rate: of the strictly calibrated programs, those whose own outcome was never seen; likewise for the calibrated. Any run
file whose outcome is forbidden and was seen is listed as wrongly ruled out, calibrated or not.
"""
import collections, json, math, sys

K = 3


def parts(v):
    if v.startswith("UNDECIDED"):
        prog = "undecided"
    elif v.startswith("clean"):
        prog = "clean"
    elif v.startswith("bad [race],"):
        prog = "race"
    elif v.startswith("bad"):
        prog = "bad"
    elif v.startswith("refused"):
        prog = "refused"
    elif v.startswith("not covered"):
        prog = "notcov"
    else:
        prog = "other"
    out = "forbidden" if "outcome forbidden" in v else "admitted" if "outcome admitted" in v else "open"
    return prog, out


def upper95(k, n):
    if n == 0 or k >= n:
        return 1.0
    lo, hi = k / n, 1.0
    for _ in range(60):
        mid = (lo + hi) / 2
        s = sum(math.comb(n, i) * mid ** i * (1 - mid) ** (n - i) for i in range(k + 1))
        lo, hi = (mid, hi) if s > 0.05 else (lo, mid)
    return hi


def main():
    idx = json.load(open(sys.argv[1]))
    ver = {}
    for line in open(sys.argv[2]):
        p = line.rstrip("\n").split("\t")
        ver[p[0]] = p[5] if len(p) > 5 else "other " + " ".join(p[1:])
    guard = {}
    for line in open(sys.argv[3]):
        p = line.rstrip("\n").split("\t")
        guard[p[0]] = len(p) > 5 and "outcome admitted" in p[5]
    res = {}
    for path in sys.argv[4:]:
        for line in open(path):
            if line.startswith("#") or not line.strip():
                continue
            p = line.rstrip("\n").split("\t")
            r = res.setdefault(p[0], {"st": None, "seen": 0, "nowrite": 0, "inst": 0, "rdv": 0, "launches": 0})
            if p[1] == "OK":
                c = list(map(int, p[3:11]))
                r["launches"] += int(p[2]); r["seen"] += c[0]; r["nowrite"] += c[1]; r["inst"] += c[2]; r["rdv"] += c[3]
                if r["st"] is None:
                    r["st"] = "OK"
            else:
                r["st"] = p[1]
    files = [(e["name"], None, e) for e in idx] + [(t["name"], t, e) for e in idx for t in e["twins"]]

    def runnable(n):
        return parts(ver.get(n, ""))[0] in ("clean", "race")

    def forb(n):
        pr, out = parts(ver.get(n, ""))
        return pr in ("clean", "race") and out == "forbidden" and guard.get(n, False)

    print("## Verdicts (originals | twins), program part x outcome part")
    vc = collections.Counter((t is not None, parts(ver.get(n, "missing"))) for n, t, _ in files)
    for (tw, (pr, out)), c in sorted(vc.items(), key=lambda x: (x[0][0], -x[1])):
        print(f"{'twin' if tw else 'orig'}\t{pr}\t{out}\t{c}")
    gfail = [n for n, _, _ in files if parts(ver.get(n, ""))[1] == "forbidden" and not guard.get(n, False)]
    print(f"forbidden verdicts whose guard failed (not counted as forbidden): {len(gfail)} {' '.join(gfail[:20])}")
    print("\n## Runs (files whose program is clean or race)")
    rc = collections.Counter()
    for n, _, _ in files:
        if runnable(n):
            rc[(parts(ver[n])[0], res[n]["st"] if n in res else "not run")] += 1
    for k, c in sorted(rc.items()):
        print(f"{k[0]}\t{k[1]}\t{c}")
    print("\n## Wrongly ruled out: outcome forbidden (guard passed), seen on the GPU")
    for n, t, e in files:
        if forb(n) and n in res and res[n]["seen"] > 0:
            r = res[n]
            print(f"{n}\tseen {r['seen']} of {r['inst']} instances\t{ver[n]}\t{e['desc'] if t is None else 'twin: ' + t['weakening']['what'] + ' T' + str(t['weakening']['thread'])}")
    print("\n## Called clean (or race) but hung, faulted, or gave a value no write to its location gives")
    for n, t, e in files:
        if runnable(n) and n in res:
            r = res[n]
            if r["st"] in ("HANG", "FAULT", "LOADFAIL") or r["nowrite"] > 0:
                print(f"{n}\t{parts(ver[n])[0]}\t{r['st']}\tnowrite {r['nowrite']} of {r['inst']}")
    print("\n## Programs")
    pc = collections.Counter()
    edge = collections.defaultdict(collections.Counter)
    strict, loose = collections.Counter(), collections.Counter()
    strict_list = []
    for e in idx:
        a = e["name"]
        pr, out = parts(ver.get(a, ""))
        if not e["twins"]:
            pc["no ordering edge"] += 1
            continue
        if not forb(a):
            pc[f"original {pr}/{out}" + (" (guard failed)" if out == "forbidden" and pr in ("clean", "race") else "")] += 1
            continue
        cal = []
        for t in e["twins"]:
            b = t["name"]
            tp, to = parts(ver.get(b, ""))
            if tp not in ("clean", "race") or to != "admitted":
                st = f"twin {tp}/{to}"
            elif b not in res or res[b]["st"] is None:
                st = "twin not run"
            elif res[b]["st"] != "OK":
                st = f"twin {res[b]['st']}"
            elif res[b]["seen"] < K:
                st = f"twin seen {res[b]['seen']} < {K} (not calibrated)"
            else:
                st = "calibrated"
            cal.append(st == "calibrated")
            w = t["weakening"]["what"]
            edge[w][st] += 1
            edge[f"{w} @ {e['placement']}"][st] += 1
        ran = a in res and res[a]["st"] == "OK"
        seen = ran and res[a]["seen"] > 0
        kind = pr
        if all(cal):
            strict[(kind, "seen" if seen else ("never seen" if ran else "not run"))] += 1
            strict_list.append(a)
        if any(cal):
            loose[(kind, "seen" if seen else ("never seen" if ran else "not run"))] += 1
        pc[f"original {pr}/forbidden: {sum(cal)} of {len(cal)} edges calibrated"] += 1
    for k, c in sorted(pc.items()):
        print(f"{c}\t{k}")
    for title, tab in (("strictly calibrated (every edge)", strict), ("calibrated (at least one edge)", loose)):
        print(f"\n## Rate over {title}")
        for kind in ("clean", "race"):
            n_ = tab[(kind, "seen")] + tab[(kind, "never seen")]
            k_ = tab[(kind, "seen")]
            if n_ or tab[(kind, "not run")]:
                print(f"{kind}: {n_} ran; forbidden outcome seen in {k_}; never seen in {n_ - k_}; not run {tab[(kind, 'not run')]}"
                      + (f"; one-sided 95% upper bound on the share seen {upper95(k_, n_):.4f} (3/n = {3 / n_:.4f})" if n_ else ""))
    print("\n## Per weakened edge (each twin), and per edge x placement")
    for w in sorted(edge):
        print(f"{w}\t" + "; ".join(f"{k}: {v}" for k, v in sorted(edge[w].items())))
    print("\n## Strictly calibrated programs")
    print(" ".join(strict_list))


if __name__ == "__main__":
    main()
