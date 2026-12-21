#!/usr/bin/env python3
"""fistat.py GENDIR RUNDIR... : the reuse question over gentc.py's stasync reuse programs and FlashInfer's unrolled exchange.
For each reuse program (original or twin) in GENDIR with a histogram in a RUNDIR: instances, and instances whose load of
the reused word (o0) returned the peer's later st.async value (its `values` other than the original `want`).
For fi3/fi3t<k> (fiexchange.py): instances in which an iteration-0 load returned the peer's iteration-2 value, by
CTA and warp, and instances with any load returning neither the peer's same-iteration value nor that."""
import json, os, re, sys, collections

G, R = sys.argv[1], sys.argv[2:]

def hist(n):
    for d in R:
        p = os.path.join(d, n + ".hist")
        if os.path.exists(p):
            return [(int(l.split()[0]), [int(x) for x in l.split()[1:]]) for l in open(p) if l.strip()]
    return None

rows = collections.defaultdict(lambda: [0, 0, 0])
for fn in sorted(os.listdir(os.path.join(G, "progs"))):
    if not fn.endswith(".json"):
        continue
    n = fn[:-5]
    sc = json.load(open(os.path.join(G, "progs", fn)))
    h = hist(n)
    if h is None:
        continue
    if n.startswith("fi3"):
        val = lambda c, it: 0x0A0A0000 + 16 * c + it
        # outs in creation order: iteration 0's loads (two words each) by CTA 0 warp 0, CTA 0 warp 1, CTA 1 warp 0,
        # CTA 1 warp 1 (o0-o7), then iteration 2's in the same order (o8-o15)
        roles = [(0, 0), (0, 1), (1, 0), (1, 1)]
        tot = hit = other = 0
        per = [0] * 4
        for c, v in h:
            tot += c
            late = [val(1 - cta, 2) in (v[2 * k], v[2 * k + 1]) for k, (cta, w) in enumerate(roles)]
            for k in range(4):
                per[k] += c * late[k]
            hit += c * any(late)
            other += c * any(v[2 * k + j] != val(1 - cta, 0) and v[2 * k + j] != val(1 - cta, 2) or v[8 + 2 * k + j] != val(1 - cta, 2)
                             for k, (cta, w) in enumerate(roles) for j in (0, 1))
        print(f"{n}\tinstances {tot}\tan iteration-0 load read the peer's iteration-2 value in {hit} "
              f"(CTA 0 warp 0, CTA 0 warp 1, CTA 1 warp 0, CTA 1 warp 1: {', '.join(map(str, per))}); any other value in {other}")
        continue
    if "reuse" not in sc["desc"]:
        continue
    m = re.search(r"t\d+$", n)
    kind = "orig"
    if m:
        idx = json.load(open(os.path.join(G, "index.json")))
        kind = next(t["kind"] for p in idx for t in p["twins"] if t["name"] == n)
    want = sc["finals"][0]["want"]
    later = [x for x in sc["locvals"]["o0"] if x != want]
    loader = "other" if "warp 1 loads" in sc["desc"] else "issuer"
    wait = re.search(r"waits(\.\w+\.\w+| \(default\))", sc["desc"]).group(1)
    racq = any("sync_restrict::shared::cluster" in l for t in sc["threads"] for l in t["body"])
    key = (kind, loader, wait.strip(), "racq" if racq else "no racq")
    r = rows[key]
    r[0] += 1
    r[1] += sum(c for c, v in h)
    r[2] += sum(c for c, v in h if v[0] in later)
print("kind\tloader\twait\tfence\tprograms\tinstances\tload read the later st.async")
for k in sorted(rows):
    print("\t".join(k) + "\t" + "\t".join(map(str, rows[k])))
