#!/usr/bin/env python3
"""ours's counting rules (frozen with the verdicts, before any GPU run) and its tallies: ours's analyze.py
with gen2's index (twins carry `kind`, `role`, `desc`; `late` names the shape calibration).

usage: analyze.py INDEX.json VERDICTS.tsv GUARD.tsv RESULTS.tsv [RESULTS.tsv ...]

Verdicts (the checker's text, verdicts.tsv column 6) map to two parts:
- the program: `clean`; `race` (bad, its only fault a race: `bad [race], …`); `race?` (`UNDECIDED bad [race], …`: a
  race witness found, the rest of the search stopped at its time limit); `bad` (any other fault: hang, undefined,
  leftover, …); `undecided` (any other `UNDECIDED …`, and every verdict saying `stall search undecided` or starting
  `no fault found`: the hang search did not finish, so the program may hang); `refused`; `notcov`.
- the outcome: `forbidden` (`outcome forbidden`), `admitted` (`outcome admitted`), else `open` (`outcome not found
  (…)` and the rest), which counts as undecided.
A file runs on the GPU only if its program is `clean`, `race` or `race?` (a `race?` file only when its outcome is
admitted; none the model says may hang, is undefined or refused, and none whose hang search did not finish). A
`forbidden` verdict stands only if its file's guard passed (guard2.sh: the same program with its `final` set to the
value the ordered run gives, v for mp and 0 for war, is admitted, so a final that cannot be reached at all never
counts as forbidden).
Results lines are blindrun's: name OK launches c0..c7 seconds (c0 instances showing the outcome, c1 instances with a
final value no write to its location gives, the run's sentinel initial value included, c2 instances, c3 rendezvous
given up), or HANG / FAULT / LOADFAIL. Counting uses one pass per toolchain, launches per file fixed before the run:
one results file per call; a rerun is reported apart, never summed into the count. Toolchains are never pooled.
Calibration (K = 3): a twin calibrates its edge when its outcome is admitted, it ran without HANG or FAULT, and its
outcome was seen in at least K instances. A forbidden original's **ordering edges** are those whose twin the model
does not forbid (outcome admitted or open: removing the edge may let the outcome happen); a twin the model still forbids marks an edge the model calls
redundant, is itself a forbidden test (listed if seen) and is not one of the program's ordering edges. The program is
**calibrated** (the brief's sense) when at least one ordering edge's twin calibrates, **strictly calibrated** when
every ordering edge's twin does (and it has at least one). Per edge kind: the forbidden originals with that edge as an
ordering edge, those whose twin on that edge calibrated, of those how many showed their own forbidden outcome, and
the one-sided 95% upper bound; likewise per edge group. The `L` twin (the signaller's access moved after its signal)
is no edge's twin: it calibrates the shape (can this harness show the stale or overwritten value at all), is
reported on its own and never counted in "calibrated".
Edge groups: async completion (complete:bload, complete:bstore, complete:bstore.read, complete:cpa, done:noinc), tcgen05
completion (complete:tst, complete:tld), proxy fence (proxy:P, proxy:C, proxy:src, proxy:gsrc), tcgen05 fence
(tcfence:before, tcfence:after), thread release/acquire/fence (rel, acq, fence, rel:cbar). The
rate: of the (strictly) calibrated programs, those whose own outcome was seen. Any run file whose outcome is
forbidden and was seen is listed as wrongly ruled out, calibrated or not.
"""
import collections, json, math, sys

K = 3
GROUP = {"complete:bload": "async completion", "complete:bstore": "async completion",
         "complete:bstore.read": "async completion", "complete:cpa": "async completion", "done:noinc": "async completion",
         "complete:tst": "tcgen05 completion", "complete:tld": "tcgen05 completion",
         "proxy:P": "proxy fence", "proxy:C": "proxy fence", "proxy:src": "proxy fence", "proxy:gsrc": "proxy fence",
         "tcfence:before": "tcgen05 fence", "tcfence:after": "tcgen05 fence",
         "rel": "thread release/acquire/fence", "acq": "thread release/acquire/fence",
         "fence": "thread release/acquire/fence", "rel:cbar": "thread release/acquire/fence"}


def parts(v):
    if "stall search undecided" in v or v.startswith("no fault found"):
        prog = "undecided"
    elif v.startswith("UNDECIDED bad [race],"):
        prog = "race?"
    elif v.startswith("UNDECIDED"):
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


def run_ok(v):
    """The GPU may run this file (run2.py's selection)."""
    pr, out = parts(v)
    return pr in ("clean", "race") or (pr == "race?" and out == "admitted")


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
    files = [(e["name"], None, e) for e in idx] + [(t["name"], t, e) for e in idx for t in e["twins"]] + \
        [(e["late"], {"kind": "late", "role": "", "desc": "shape calibration"}, e) for e in idx if e.get("late")]

    def runnable(n):
        return run_ok(ver.get(n, ""))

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
            print(f"{n}\tseen {r['seen']} of {r['inst']} instances\t{ver[n]}\t{e['desc'] if t is None else 'twin: ' + t['kind'] + ' on ' + t['role']}")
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
    per = collections.defaultdict(collections.Counter)   # edge kind or group -> programs / calibrated / seen
    strict_list = []

    def tstat(b):
        tp, to = parts(ver.get(b, ""))
        if to == "forbidden" and tp in ("clean", "race", "race?"):
            return "twin forbidden by the model (edge redundant)"
        if not run_ok(ver.get(b, "")) or to != "admitted":
            return f"twin {tp}/{to}"
        if b not in res or res[b]["st"] is None:
            return "twin not run"
        if res[b]["st"] != "OK":
            return f"twin {res[b]['st']}"
        if res[b]["seen"] < K:
            return f"twin seen {res[b]['seen']} < {K} (not calibrated)"
        return "calibrated"

    for e in idx:
        a = e["name"]
        pr, out = parts(ver.get(a, ""))
        if not e["twins"]:
            pc["no ordering edge"] += 1
            continue
        if not forb(a):
            pc[f"original {pr}/{out}" + (" (guard failed)" if out == "forbidden" and pr in ("clean", "race") else "")] += 1
            continue
        ran = a in res and res[a]["st"] == "OK"
        seen = ran and res[a]["seen"] > 0
        ostat = "seen" if seen else ("never seen" if ran else "not run")
        cal = []
        kinds_here = {}   # edge kind or group -> one of its ordering edges calibrated (a program counts once per kind)
        for t in e["twins"]:
            st = tstat(t["name"])
            w = t["kind"]
            edge[w][st] += 1
            edge[f"group {GROUP.get(w, w)}"][st] += 1
            edge[f"{w} @ {e['placement']}"][st] += 1
            if st.startswith("twin forbidden by the model"):
                continue
            cal.append(st == "calibrated")
            for key in ((w, "group " + GROUP.get(w, w)) if pr == "clean" else ()):
                kinds_here.setdefault(key, False)
                kinds_here[key] |= st == "calibrated"
        for key, c in kinds_here.items():
            per[key]["programs"] += 1
            if c:
                per[key]["calibrated " + ostat] += 1
            if cal and all(cal):
                per[key]["strict " + ostat] += 1
        L = e.get("late")
        if L:
            lp, lo = parts(ver.get(L, ""))
            lst = (f"L {lp}/{lo}" if not run_ok(ver.get(L, "")) or lo != "admitted" else
                   "L not run" if L not in res or res[L]["st"] is None else
                   f"L {res[L]['st']}" if res[L]["st"] != "OK" else
                   "L shape shows" if res[L]["seen"] >= K else "L shape never shows")
            edge["late (shape) of forbidden originals"][lst] += 1
            edge[f"late (shape) {e['home']} {e['pw']}->{e['cr']}"][lst] += 1
        if cal and all(cal):
            strict[(pr, ostat)] += 1
            strict_list.append(a)
        if any(cal):
            loose[(pr, ostat)] += 1
        pc[f"original {pr}/forbidden: {sum(cal)} of {len(cal)} ordering edges calibrated"] += 1
    for k, c in sorted(pc.items()):
        print(f"{c}\t{k}")
    for title, tab in (("strictly calibrated (every ordering edge)", strict), ("calibrated (at least one ordering edge)", loose)):
        print(f"\n## Rate over {title}")
        for kind in ("clean", "race"):
            n_ = tab[(kind, "seen")] + tab[(kind, "never seen")]
            k_ = tab[(kind, "seen")]
            if n_ or tab[(kind, "not run")]:
                print(f"{kind}: {n_} ran; forbidden outcome seen in {k_}; never seen in {n_ - k_}; not run {tab[(kind, 'not run')]}"
                      + (f"; one-sided 95% upper bound on the share seen {upper95(k_, n_):.4f} (3/n = {3 / n_:.4f})" if n_ else ""))
    print("\n## Per edge kind and group (clean forbidden originals with the edge as an ordering edge)")
    print("edge\tprograms\tcalibrated on this edge (ran)\tforbidden outcome seen\t95% upper bound\tcalibrated, original not run"
          "\tstrictly calibrated (ran)\tseen among them")
    for w in sorted(per, key=lambda x: (x.startswith("group"), x)):
        c = per[w]
        n_ = c["calibrated seen"] + c["calibrated never seen"]
        k_ = c["calibrated seen"]
        print(f"{w}\t{c['programs']}\t{n_}\t{k_}\t{upper95(k_, n_):.4f}\t{c['calibrated not run']}"
              f"\t{c['strict seen'] + c['strict never seen']}\t{c['strict seen']}")
    print("\n## Per weakened edge (each twin), and per edge x placement")
    for w in sorted(edge):
        print(f"{w}\t" + "; ".join(f"{k}: {v}" for k, v in sorted(edge[w].items())))
    print("\n## Strictly calibrated programs")
    print(" ".join(strict_list))

if __name__ == "__main__":
    main()
