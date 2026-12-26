#!/usr/bin/env python3
"""ours's generator: random critical cycles (diy style) over the central kernels' ordering instructions.

usage: gen.py --seed S --count N --out DIR

Each program is a cycle: threads joined by communication edges (rf, fr, co) on distinct locations, each thread's two
accesses joined by an ordering edge; the outcome is the one that closes the cycle. Every program with an ordering edge
has one twin per such edge (`<name>t<j>`), with that one edge weakened; both are written as litmus files with a JSON sidecar giving the
harness what it needs (thread bodies, the registers each counted read lands in, the outcome). The distribution is
`DIST` below, printed into DIR/distribution.json; nothing is dropped for its verdict.
"""
import argparse, json, os, random

# ---------------------------------------------------------------- the written distribution
DIST = {
    "placement": {"grid": 0.38, "cluster": 0.28, "cta": 0.26, "warp": 0.08},
    "threads": {2: 0.65, 3: 0.35},
    "com": {"rf": 0.45, "fr": 0.40, "co": 0.15},
    "single_access_thread0_if_3": 0.3,      # WRC-like: thread 0 a lone write
    # space of a location (by placement; co edges and multi-write chains force global, finals are read there)
    "space": {"grid": {"global": 1.0},
              "cluster": {"global": 0.5, "dsmem": 0.3, "mbar": 0.2},
              "cta": {"global": 0.4, "shared": 0.4, "mbar": 0.2},
              "warp": {"global": 0.4, "shared": 0.4, "mbar": 0.2}},
    # write and read implementations (renormalised over those the location allows)
    "write_impl": {"st": 0.72, "atomx": 0.12, "red": 0.10, "bstore": 0.06},
    "read_impl": {"ld": 0.78, "atoma": 0.12, "bload": 0.06, "cpa": 0.04},
    # strength of a cycle access that no rel/acq edge fixes
    "sem": {"relaxed": 0.93, "volatile": 0.05, "weak": 0.02},
    "scope_covering": 0.80, "scope_wider": 0.18, "scope_narrower": 0.02,
    # the program's one collective kind, if any (by placement)
    "collective": {"grid": {"none": 1.0},
                   "cluster": {"none": 0.6, "clusterbar": 0.4},
                   "cta": {"none": 0.55, "ctabar": 0.45},
                   "warp": {"none": 0.4, "ctabar": 0.2, "bws": 0.12, "shfl": 0.12, "elect": 0.10, "vote": 0.06}},
    # a two-access thread's ordering edge (renormalised over those that apply)
    # (plain program order is never drawn: every two-access thread's accesses are joined by an ordering edge; the twin
    # weakens one of them)
    "edge": {"fence": 0.40, "rel": 0.18, "acq": 0.18, "coll": 0.24},
    "fence_kind": {"fence.acq_rel": 0.45, "fence.sc": 0.30, "membar": 0.25},
    "fence_scope": {"grid": {"cta": 0.10, "cluster": 0.10, "gpu": 0.60, "sys": 0.20},
                    "cluster": {"cta": 0.15, "cluster": 0.45, "gpu": 0.30, "sys": 0.10},
                    "cta": {"cta": 0.50, "cluster": 0.10, "gpu": 0.30, "sys": 0.10},
                    "warp": {"cta": 0.50, "cluster": 0.10, "gpu": 0.30, "sys": 0.10}},
    "proxy_fence_if_async": 0.45,           # a thread of a program with an asynchronous access adds fence.proxy.async
    "mbar_phases": {0: 0.6, 1: 0.25, 2: 0.15},  # phases completed in setup before the cycle's phase
    "bstore_wait": {"wait_group 0": 0.7, "wait_group.read 0": 0.3},
    "bload_arm": {"arrive.expect_tx": 0.7, "expect_tx+arrive": 0.3},
    "bload_dst": {"shared::cta": 0.6, "shared::cluster": 0.4},
    "cpa_done": {"mbarrier": 0.5, "group": 0.5},
    "shared_spelling": {".shared": 0.7, ".shared::cta": 0.3},
    "ctabar_spelling": {"bar": 0.7, "barrier": 0.3},
    "aligned_cluster_barrier": 0.5,
    "ctabar_post_arrive": 0.5,              # cta placement: a thread whose accesses all precede the barrier arrives

    "mbar_sem": {"": 0.5, "relaxed": 0.5},  # an arrive or wait no rel/acq edge fixes (default: release, acquire)
    "mbar_scope": {"": 0.4, "cta": 0.3, "cluster": 0.3},
}
SCOPES = ["cta", "cluster", "gpu", "sys"]
COVER = {"warp": "cta", "cta": "cta", "cluster": "cluster", "grid": "gpu"}


def pick(rng, d):
    ks = list(d.keys()); ws = [d[k] for k in ks]
    return rng.choices(ks, weights=ws, k=1)[0]


class Regs:
    def __init__(self):
        self.r, self.rd, self.p = 1, 1, 1

    def R(self):
        self.r += 1; assert self.r <= 31; return f"%r{self.r - 1}"

    def RD(self):
        self.rd += 1; assert self.rd <= 31; return f"%rd{self.rd - 1}"

    def P(self):
        self.p += 1; assert self.p <= 15; return f"%p{self.p - 1}"


# ---------------------------------------------------------------- abstract programs
def gen_spec(rng, idx):
    pl = pick(rng, DIST["placement"])
    n = pick(rng, DIST["threads"])
    com = [pick(rng, DIST["com"]) for _ in range(n)]
    # com[i] joins thread i's last access to thread (i+1)%n's first
    src_dir = {"rf": "W", "fr": "R", "co": "W"}
    dst_dir = {"rf": "R", "fr": "W", "co": "W"}
    nacc = [2] * n
    if n == 3 and rng.random() < DIST["single_access_thread0_if_3"]:
        cin, cout = com[n - 1], com[0]
        if dst_dir[cin] == src_dir[cout] and not (cin == "rf" and cout == "rf"):
            nacc[0] = 1
    # locations: com edge i on location L[i]; a lone-access thread merges its two edges' locations
    loc_of = list(range(n))
    for i in range(n):
        if nacc[i] == 1:
            loc_of[i] = loc_of[(i - 1) % n]
    names = {}
    for l in loc_of:
        if l not in names:
            names[l] = "xyzw"[len(names)]
    locs = {}
    threads = []
    for i in range(n):
        if pl in ("warp",):
            cta, tid = 0, i
        elif pl == "cta":
            cta, tid = 0, 32 * i
        else:
            cta, tid = i, 0
        threads.append({"cta": cta, "tid": tid, "acc": []})
    # accesses
    for i in range(n):
        a_in = {"dir": dst_dir[com[(i - 1) % n]], "loc": names[loc_of[(i - 1) % n]]}
        a_out = {"dir": src_dir[com[i]], "loc": names[loc_of[i]]}
        threads[i]["acc"] = [a_in] if nacc[i] == 1 else [a_in, a_out]
    # chains per location, in cycle order, to assign values and spaces
    chain = {}
    for i in range(n):
        for k, a in enumerate(threads[i]["acc"]):
            a["thread"] = i
            chain.setdefault(a["loc"], []).append(a)
    # the cycle order of a location's chain: start after the edge entering it from another location
    for i in range(n):
        if nacc[i] == 1:
            pass
    for L, accs in chain.items():
        # order accesses along the cycle: each com edge goes from thread i (last access) to thread i+1 (first)
        # a chain of two: [src of edge, dst of edge]; of three (lone-access thread j): [src j-1, j, dst j+1]
        accs_sorted = order_chain(threads, L, n)
        chain[L] = accs_sorted
    for L, accs in chain.items():
        nW = sum(a["dir"] == "W" for a in accs)
        if pl == "grid":
            sp = "global"
        else:
            sp = pick(rng, DIST["space"][pl])
        # mbar: only a two-access chain W -> R (rf); readers of mbar must be in the owner's CTA
        if sp == "mbar" and not (len(accs) == 2 and accs[0]["dir"] == "W" and accs[1]["dir"] == "R"):
            sp = "global"
        if nW >= 2:
            sp = "global"
        locs[L] = {"space": sp}
        if sp == "mbar":
            locs[L]["owner"] = threads[accs[1]["thread"]]["cta"]
            locs[L]["phases"] = pick(rng, DIST["mbar_phases"])
        if sp == "dsmem":
            locs[L]["owner"] = rng.choice([threads[a["thread"]]["cta"] for a in accs])
        v = 0
        for a in accs:
            if a["dir"] == "W":
                v += 1; a["val"] = v
        # reads: rf -> value of the preceding write in the chain; fr -> value before the next write
        for j, a in enumerate(accs):
            if a["dir"] == "R":
                prevW = [b for b in accs[:j] if b["dir"] == "W"]
                nextW = [b for b in accs[j + 1:] if b["dir"] == "W"]
                if prevW:
                    a["want"] = prevW[-1]["val"]
                else:
                    a["want"] = nextW[0]["val"] - 1 if nextW else 0
        locs[L]["final"] = v if nW >= 2 else None
        locs[L]["nW"] = nW
    # implementations
    cover = COVER[pl]
    for i, th in enumerate(threads):
        for a in th["acc"]:
            sp = locs[a["loc"]]["space"]
            if sp == "mbar":
                a["impl"] = "arrive" if a["dir"] == "W" else "wait"
                continue
            if a["dir"] == "W":
                opts = dict(DIST["write_impl"])
                if sp != "global":
                    opts.pop("bstore")
                if sp == "dsmem":
                    opts.pop("atomx"); opts.pop("red")
                if locs[a["loc"]]["nW"] != 1:
                    opts.pop("red", None)
            else:
                opts = dict(DIST["read_impl"])
                if sp != "global":
                    opts.pop("bload"); opts.pop("cpa")
                if sp == "dsmem":
                    opts.pop("atoma")
            a["impl"] = pick(rng, opts)
            if a["impl"] in ("st", "ld", "atomx", "atoma", "red"):
                s = pick(rng, DIST["sem"]) if a["impl"] in ("st", "ld") else "relaxed"
                a["sem"] = s
                u = rng.random()
                ci = SCOPES.index(cover)
                if u < DIST["scope_covering"]:
                    sc = cover
                elif u < DIST["scope_covering"] + DIST["scope_wider"]:
                    sc = rng.choice(SCOPES[ci:]) if ci < 3 else cover
                    sc = SCOPES[min(3, ci + rng.randint(1, 3 - ci))] if ci < 3 else cover
                else:
                    sc = SCOPES[ci - 1] if ci > 0 else cover
                if sp == "dsmem" and sc == "cta":
                    sc = "cluster" if rng.random() < 0.8 else "cta"
                a["scope"] = sc
            if sp in ("shared",):
                a["spell"] = pick(rng, DIST["shared_spelling"])
    # collective
    coll = pick(rng, DIST["collective"][pl])
    coll = None if coll == "none" else coll
    has_async = any(a["impl"] in ("bstore", "bload", "cpa") for th in threads for a in th["acc"])
    for i, th in enumerate(threads):
        th["coll_pos"] = None
        if len(th["acc"]) == 2:
            a1, a2 = th["acc"]
            opts = dict(DIST["edge"])
            if not (a2["dir"] == "W" and a2["impl"] in ("st", "atomx", "red", "arrive")):
                opts.pop("rel")
            if not (a1["dir"] == "R" and a1["impl"] in ("ld", "atoma", "wait")):
                opts.pop("acq")
            if coll is None:
                opts.pop("coll")
            kind = pick(rng, opts)
            e = {"kind": kind}
            if kind == "fence":
                fk = pick(rng, DIST["fence_kind"])
                sc = pick(rng, DIST["fence_scope"][pl])
                if fk == "membar" and sc == "cluster":
                    sc = "gpu"
                e.update(fence=fk, scope=sc)
            elif kind == "rel":
                if a2["impl"] == "arrive":
                    a2["sem"] = "release"
                else:
                    a2["sem"] = "release" if a2["impl"] != "atomx" or rng.random() < 0.5 else "acq_rel"
                    if a2["impl"] == "red":
                        a2["sem"] = "release"
            elif kind == "acq":
                if a1["impl"] == "wait":
                    a1["sem"] = "acquire"
                else:
                    a1["sem"] = "acquire"
            elif kind == "coll":
                th["coll_pos"] = "mid"
            e["proxy"] = has_async and rng.random() < DIST["proxy_fence_if_async"]
            if e["proxy"]:
                e["proxy_space"] = rng.choice([".global", "", ".shared::cta"])
            th["edge"] = e
        else:
            th["edge"] = None
    if coll is not None:
        if not any(th["coll_pos"] == "mid" for th in threads):
            coll = None
    if coll is not None:
        for th in threads:
            if th["coll_pos"] is None:
                th["coll_pos"] = rng.choice(["pre", "post"])
            th["arrive_only"] = (coll == "ctabar" and pl == "cta" and th["coll_pos"] == "post"
                                 and rng.random() < DIST["ctabar_post_arrive"])
    # mbar and arrive/wait default sems and scopes
    for th in threads:
        for a in th["acc"]:
            if a["impl"] in ("arrive", "wait") and "sem" not in a:
                a["sem"] = pick(rng, DIST["mbar_sem"])
            if a["impl"] in ("arrive", "wait"):
                a["scope"] = pick(rng, DIST["mbar_scope"])
                if a["sem"] and not a["scope"]:
                    a["scope"] = "cta" if pl != "cluster" else "cluster"
            if a["impl"] == "bstore":
                a["wait"] = pick(rng, DIST["bstore_wait"])
            if a["impl"] == "bload":
                a["arm"] = pick(rng, DIST["bload_arm"]); a["dst"] = pick(rng, DIST["bload_dst"])
            if a["impl"] == "cpa":
                a["done"] = pick(rng, DIST["cpa_done"])
    spec = {"idx": idx, "placement": pl, "n": n, "com": com, "threads": threads, "locs": locs, "coll": coll,
            "ctabar_spell": pick(rng, DIST["ctabar_spelling"]),
            "cbar_aligned": rng.random() < DIST["aligned_cluster_barrier"]}
    return spec


def order_chain(threads, L, n):
    """A location's accesses in cycle order: the chain starts at the access whose cycle predecessor is on another
    location."""
    seq = [(i, k) for i in range(n) for k in range(len(threads[i]["acc"]))]
    m = len(seq)
    on = [threads[i]["acc"][k]["loc"] == L for (i, k) in seq]
    start = None
    for j in range(m):
        if on[j] and not on[(j - 1) % m]:
            start = j; break
    assert start is not None
    out = []
    j = start
    while on[j % m] and len(out) < m:
        i, k = seq[j % m]; out.append(threads[i]["acc"][k]); j += 1
    return out


def edges_of(spec):
    """The ordering edges a twin may weaken: (thread, what)."""
    out = []
    for i, th in enumerate(spec["threads"]):
        e = th["edge"]
        if not e:
            continue
        if e["kind"] in ("fence", "rel", "acq"):
            out.append((i, e["kind"]))
        if e["kind"] == "coll" and spec["coll"]:
            out.append((i, "coll"))
        if e.get("proxy"):
            out.append((i, "proxy"))
    return out


def weakening(spec, rng, edge):
    i, what = edge
    th = spec["threads"][i]
    pl = spec["placement"]
    if what == "fence":
        e = th["edge"]
        ci = SCOPES.index(COVER[pl])
        sc = e["scope"]
        lower = [s for s in SCOPES[:ci] if SCOPES.index(s) < SCOPES.index(sc)] if e["fence"] != "membar" else \
            [s for s in ["cta"] if SCOPES.index(s) < ci and sc != "cta"]
        if lower and rng.random() < 0.5:
            return {"thread": i, "what": "fence-scope", "to": lower[-1]}
        return {"thread": i, "what": "fence-drop"}
    if what == "rel":
        return {"thread": i, "what": "release-relaxed"}
    if what == "acq":
        return {"thread": i, "what": "acquire-relaxed"}
    if what == "coll":
        c = spec["coll"]
        if c == "ctabar" and pl != "warp":
            return {"thread": i, "what": "bar-sync-arrive"}
        if c == "clusterbar":
            return {"thread": i, "what": "cluster-arrive-relaxed"}
        return {"thread": i, "what": "collective-drop"}
    if what == "proxy":
        return {"thread": i, "what": "proxy-fence-drop"}
    raise ValueError(what)


# ---------------------------------------------------------------- rendering a spec (with at most one weakening)
def sem_str(sem, sc):
    if sem in ("weak", "", None):
        return ""
    if sem == "volatile":
        return ".volatile"
    return f".{sem}.{sc}"


def space_str(a, locs):
    sp = locs[a["loc"]]["space"]
    return {"global": ".global", "dsmem": ".shared::cluster"}.get(sp, a.get("spell", ".shared"))


def render(spec, weak=None):
    pl, n, locs, threads = spec["placement"], spec["n"], spec["locs"], spec["threads"]
    W = weak or {}
    nwarps = n if pl == "cta" else 1
    N = 32 * nwarps
    lanes_mask = "0xffffffff"  # D-WARP: a warp collective's mask is every lane the launch holds (block n)
    shared_decls, globals_ = [], []
    for L, d in locs.items():
        if d["space"] == "global":
            bulk = any(a["loc"] == L and a.get("impl") in ("bstore", "bload", "cpa") for th in threads for a in th["acc"])
            globals_.append({"name": L, "decl": f".global .align 16 .b32 {L}[4];" if bulk else f".global .align 4 .u32 {L};"})
        elif d["space"] in ("shared", "dsmem"):
            shared_decls.append(f".shared .align 4 .u32 {L};")
        elif d["space"] == "mbar":
            shared_decls.append(f".shared .align 8 .b64 {L};")
    cross_setup = any(d["space"] in ("shared", "dsmem", "mbar") for d in locs.values())
    out_threads = []
    pieces = []
    Rw = Regs()
    for i, th in enumerate(threads):
        R = Rw if pl == "warp" else Regs()
        addr, setup, body, reads, keep = [], [], [], [], []
        gaddr, daddr = {}, {}
        lab = [0]

        def label():
            lab[0] += 1
            return f"L{i}_{lab[0]}"

        # address lines and remote addresses
        for a in th["acc"]:
            d = locs[a["loc"]]
            if d["space"] == "global" and a["loc"] not in gaddr:
                rd = R.RD(); gaddr[a["loc"]] = rd; addr.append(f"mov.u64 {rd}, {a['loc']};")
            if d["space"] in ("dsmem",) or (d["space"] == "mbar" and a["impl"] == "arrive" and d["owner"] != th["cta"]):
                if a["loc"] not in daddr:
                    ra, rb = R.R(), R.R()
                    setup_line = [f"mov.u32 {ra}, {a['loc']};", f"mapa.shared::cluster.u32 {rb}, {ra}, {d['owner']};"]
                    addr.extend(setup_line); daddr[a["loc"]] = rb
        # setup: this thread's own async resources, then the CTA's shared locations (by its first thread)
        res = {}
        inits = []
        for k, a in enumerate(th["acc"]):
            if a.get("impl") == "bload":
                res[k] = (f"D{'abc'[i]}{'pq'[k]}", f"M{'abc'[i]}{'pq'[k]}")
                shared_decls.append(f".shared .align 16 .b8 D{'abc'[i]}{'pq'[k]}[16];")
                shared_decls.append(f".shared .align 8 .b64 M{'abc'[i]}{'pq'[k]};")
                inits.append(f"mbarrier.init.shared::cta.b64 [M{'abc'[i]}{'pq'[k]}], 1;")
            if a.get("impl") == "cpa":
                res[k] = (f"C{'abc'[i]}{'pq'[k]}", f"Q{'abc'[i]}{'pq'[k]}" if a["done"] == "mbarrier" else None)
                shared_decls.append(f".shared .align 4 .b32 C{'abc'[i]}{'pq'[k]};")
                if a["done"] == "mbarrier":
                    shared_decls.append(f".shared .align 8 .b64 Q{'abc'[i]}{'pq'[k]};")
                    inits.append(f"mbarrier.init.shared::cta.b64 [Q{'abc'[i]}{'pq'[k]}], 1;")
            if a.get("impl") == "bstore":
                res[k] = (f"S{'abc'[i]}{'pq'[k]}", None)
                shared_decls.append(f".shared .align 16 .b8 S{'abc'[i]}{'pq'[k]}[16];")
        first_in_cta = all(t2["cta"] != th["cta"] for t2 in threads[:i])
        if first_in_cta:
            for L, d in locs.items():
                if d["space"] == "shared" or (d["space"] == "dsmem" and d["owner"] == th["cta"]):
                    setup.append(f"st.shared.u32 [{L}], 0;")
                if d["space"] == "mbar" and d["owner"] == th["cta"]:
                    inits.append(f"mbarrier.init.shared::cta.b64 [{L}], 1;")
        setup = inits + setup
        if first_in_cta:
            for L, d in locs.items():
                if d["space"] == "mbar" and d["owner"] == th["cta"]:
                    for j in range(d["phases"]):
                        lb = label(); p = R.P()
                        setup += [f"mbarrier.arrive.shared::cta.b64 _, [{L}];", f"{lb}:",
                                  f"mbarrier.try_wait.parity.shared::cta.b64 {p}, [{L}], {j % 2};", f"@!{p} bra {lb};"]
        if inits and (pl == "cluster" or any(a.get("impl") == "bload" for a in th["acc"])):
            setup.append("fence.mbarrier_init.release.cluster;")
        if cross_setup and pl != "warp":
            if pl == "cta":
                setup.append(f"bar.sync 0, {N};")
            elif pl == "cluster":
                setup += ["barrier.cluster.arrive;", "barrier.cluster.wait;"]

        def coll_lines(weakened):
            c = spec["coll"]
            if c is None or (W.get("what") == "collective-drop"):
                return []
            if c == "ctabar":
                if pl == "warp":
                    return ["barrier.sync 1;"]
                kw = "barrier" if spec["ctabar_spell"] == "barrier" else "bar"
                return [f"{kw}.arrive 1, {N};" if weakened else f"{kw}.sync 1, {N};"]
            if c == "clusterbar":
                al = ".aligned" if spec["cbar_aligned"] else ""
                return [f"barrier.cluster.arrive.relaxed{al};" if weakened else f"barrier.cluster.arrive.release{al};",
                        f"barrier.cluster.wait.acquire{al};"]
            if c == "bws":
                return [f"bar.warp.sync {lanes_mask};"]
            if c == "shfl":
                rt, rs = R.R(), R.R(); keep.append(rs)
                return [f"mov.u32 {rt}, %tid.x;", f"shfl.sync.idx.b32 {rs}, {rt}, 0, 31, {lanes_mask};"]
            if c == "elect":
                rs, ps = R.R(), R.P(); keep.append(rs)
                return [f"elect.sync {rs}|{ps}, {lanes_mask};"]
            if c == "vote":
                rt, pt, rs = R.R(), R.P(), R.R(); keep.append(rs)
                return [f"mov.u32 {rt}, 1;", f"setp.ne.u32 {pt}, {rt}, 0;", f"vote.sync.ballot.b32 {rs}, {pt}, {lanes_mask};"]
            raise ValueError(c)

        coll_weak = (W.get("thread") == i and W.get("what") in ("bar-sync-arrive", "cluster-arrive-relaxed")) \
            or th.get("arrive_only", False)

        def access(k, a):
            d = locs[a["loc"]]
            sem = a.get("sem")
            if W.get("thread") == i and W.get("what") == "release-relaxed" and k == 1:
                sem = "relaxed"
            if W.get("thread") == i and W.get("what") == "acquire-relaxed" and k == 0:
                sem = "relaxed"
            impl = a["impl"]
            if d["space"] == "global":
                op = f"[{gaddr[a['loc']]}]"
            elif d["space"] == "dsmem":
                op = f"[{daddr[a['loc']]}]"
            else:
                op = f"[{a['loc']}]"
            sp = space_str(a, locs) if d["space"] != "mbar" else None
            if impl == "st":
                return [f"st{sem_str(sem, a['scope'])}{sp}.u32 {op}, {a['val']};"]
            if impl == "ld":
                r = R.R(); reads.append([r, a["want"], a["loc"]])
                return [f"ld{sem_str(sem, a['scope'])}{sp}.u32 {r}, {op};"]
            if impl == "atomx":
                r = R.R(); reads.append([r, None, a["loc"]])
                return [f"atom{sem_str(sem, a['scope'])}{sp}.exch.b32 {r}, {op}, {a['val']};"]
            if impl == "atoma":
                r = R.R(); reads.append([r, a["want"], a["loc"]])
                return [f"atom{sem_str(sem, a['scope'])}{sp}.add.u32 {r}, {op}, 0;"]
            if impl == "red":
                reads.append([None, None, a["loc"]])  # an atomic: `reads` answers it too (Search.outcome), `_`
                return [f"red{sem_str(sem, a['scope'])}{sp}.add.u32 {op}, {a['val']};"]
            if impl == "bstore":
                S = res[k][0]; rv, rz = R.R(), R.R()
                return [f"mov.u32 {rv}, {a['val']};", f"mov.u32 {rz}, 0;",
                        f"st.shared.v4.u32 [{S}], {{{rv}, {rz}, {rz}, {rz}}};", "fence.proxy.async.shared::cta;",
                        f"cp.async.bulk.global.shared::cta.bulk_group {op}, [{S}], 16;", "cp.async.bulk.commit_group;",
                        f"cp.async.bulk.{a['wait']};"]
            if impl == "bload":
                D, M = res[k]; lb = label(); p = R.P(); r = R.R(); reads.append([r, a["want"], a["loc"]])
                cp = f"cp.async.bulk.{a['dst']}.global.mbarrier::complete_tx::bytes [{D}], {op}, 16, [{M}];"
                if a["arm"] == "arrive.expect_tx":
                    arm = [f"mbarrier.arrive.expect_tx.shared::cta.b64 _, [{M}], 16;", cp]
                else:
                    arm = [f"mbarrier.expect_tx.relaxed.cta.shared::cta.b64 [{M}], 16;", cp,
                           f"mbarrier.arrive.shared::cta.b64 _, [{M}];"]
                return arm + [f"{lb}:", f"mbarrier.try_wait.parity.shared::cta.b64 {p}, [{M}], 0;", f"@!{p} bra {lb};",
                              f"ld.shared.u32 {r}, [{D}];"]
            if impl == "cpa":
                C, Q = res[k]; r = R.R(); reads.append([r, a["want"], a["loc"]])
                ls = [f"cp.async.ca.shared.global [{C}], {op}, 4;"]
                if Q:
                    lb = label(); p = R.P()
                    ls += [f"cp.async.mbarrier.arrive.noinc.shared::cta.b64 [{Q}];", f"{lb}:",
                           f"mbarrier.try_wait.parity.shared::cta.b64 {p}, [{Q}], 0;", f"@!{p} bra {lb};"]
                else:
                    ls += ["cp.async.commit_group;", "cp.async.wait_group 0;"]
                return ls + [f"ld.shared.u32 {r}, [{C}];"]
            if impl == "arrive":
                remote = d["owner"] != th["cta"]
                s = f".{sem}" if sem else ""
                sc = f".{a['scope']}" if sem and a["scope"] else ""
                if remote:
                    return [f"mbarrier.arrive{s}{sc}.shared::cluster.b64 _, [{daddr[a['loc']]}];"]
                return [f"mbarrier.arrive{s}{sc}.shared::cta.b64 _, [{a['loc']}];"]
            if impl == "wait":
                lb = label(); p = R.P()
                s = f".{sem}" if sem else ""
                sc = f".{a['scope']}" if sem and a["scope"] else ""
                return [f"{lb}:", f"mbarrier.try_wait.parity{s}{sc}.shared::cta.b64 {p}, [{a['loc']}], {d['phases'] % 2};",
                        f"@!{p} bra {lb};"]
            raise ValueError(impl)

        pre, post = [], []
        body = pre
        if th["coll_pos"] == "pre":
            body = post
        body += access(0, th["acc"][0])
        if len(th["acc"]) == 2:
            e = th["edge"]
            if e.get("proxy") and not (W.get("thread") == i and W.get("what") == "proxy-fence-drop"):
                body.append(f"fence.proxy.async{e['proxy_space']};")
            if e["kind"] == "fence" and not (W.get("thread") == i and W.get("what") == "fence-drop"):
                sc = W["to"] if (W.get("thread") == i and W.get("what") == "fence-scope") else e["scope"]
                if e["fence"] == "membar":
                    body.append({"cta": "membar.cta;", "gpu": "membar.gl;", "sys": "membar.sys;"}[sc])
                else:
                    body.append(f"{e['fence']}.{sc};")
            if e["kind"] == "coll":
                body = post
            body += access(1, th["acc"][1])
        cl = coll_lines(coll_weak) if (pl != "warp" or i == 0) else []
        tail = ["barrier.cluster.arrive;", "barrier.cluster.wait;"] if (pl == "cluster" and cross_setup) else []
        pieces.append({"addr": addr, "setup": setup, "pre": pre, "coll": cl, "post": post, "keep": keep})
        out_threads.append({"cta": th["cta"], "tid": th["tid"], "addr": addr,
                            "body": addr + setup + pre + cl + post + tail, "reads": reads, "keep": keep})
    if pl == "warp":
        # D-WARP: the lanes of a warp run one body and meet at one line; lane 0 sets up, each lane takes its branch
        allkeep = [k for p in pieces for k in p["keep"]]
        body = ["ENTRY:", "mov.u32 %r0, %tid.x;"] + [l for p in pieces for l in p["addr"]]
        setup = []
        for p in pieces:
            for l in p["setup"]:
                if not (l.startswith("fence.mbarrier_init") and l in setup):
                    setup.append(l)
        if setup:
            body += ["setp.ne.u32 %p0, %r0, 0;", "@%p0 bra SETUP_END;"] + setup + ["SETUP_END:"]
        if cross_setup:
            body += ["barrier.sync 0;"]

        def dispatch(part, tag):
            if not any(p[part] for p in pieces):
                return []
            out = []
            for j in range(1, n):
                out += [f"setp.eq.u32 %p0, %r0, {j};", f"@%p0 bra {tag}{j};"]
            for j in range(n):
                if j:
                    out.append(f"{tag}{j}:")
                out += pieces[j][part]
                if j < n - 1:
                    out.append(f"bra {tag}_END;")
            return out + [f"{tag}_END:"]
        body += dispatch("pre", "PA") + pieces[0]["coll"] + dispatch("post", "PB")
        for j, t in enumerate(out_threads):
            t["body"] = body if j == 0 else ["bra ENTRY;"]
            t["keep"] = allkeep
            t["addr"] = [l for p in pieces for l in p["addr"]] if j == 0 else []
    finals = [{"name": L, "want": d["final"]} for L, d in locs.items() if d.get("final") is not None]
    values = sorted({0} | {a["val"] for th in threads for a in th["acc"] if "val" in a})
    locvals = {L: sorted({0} | {a["val"] for th in threads for a in th["acc"] if a["loc"] == L and "val" in a})
               for L in locs}
    grid = n if pl in ("grid", "cluster") else 1
    block = 1 if pl in ("grid", "cluster") else (32 * n if pl == "cta" else n)
    cluster = n if pl == "cluster" else 1
    seen = set(); sd = []
    for s in shared_decls:
        if s not in seen:
            seen.add(s); sd.append(s)
    return {"placement": pl, "grid": grid, "block": block, "cluster": cluster, "threads": out_threads,
            "globals": globals_, "shared": sd, "finals": finals, "values": values, "locvals": locvals}


def describe(spec):
    t = []
    for i, th in enumerate(spec["threads"]):
        acc = [f"{a['dir']}{a['loc']}:{a['impl']}" + (f".{a['sem']}" if a.get("sem") else "") +
               (f".{a['scope']}" if a.get("scope") else "") for a in th["acc"]]
        e = th["edge"]
        es = ""
        if e:
            es = e["kind"] + (f"({e['fence']}.{e['scope']})" if e["kind"] == "fence" else "") + ("+proxy" if e.get("proxy") else "")
        t.append(f"T{i}[{(' -' + es + '- ').join(acc)}]")
    return f"{spec['placement']} {'+'.join(spec['com'])} coll={spec['coll']} " + " ".join(t)


def litmus_text(name, spec, r, weak, twin_of=None):
    L = [f"name {name}: generated cycle {describe(spec)}" + (f"; twin of {twin_of} with {weak['what']} on T{weak['thread']}" if weak else "")]
    L.append("records ours (generated, seed and distribution in hardware/tests/triblind/; verdict recorded before any GPU run)")
    L.append("status generated; no hardware run before its verdict")
    L.append("note Generated by hardware/tests/triblind/gen.py; the outcome is the one closing the cycle.")
    L.append("expect unseen")
    if r["grid"] > 1:
        L.append(f"grid {r['grid']}")
    if r["cluster"] > 1:
        L.append(f"cluster {r['cluster']}")
    if r["block"] > 1:
        L.append(f"block {r['block']}")
    for g in r["globals"]:
        L.append(f"decl {g['decl']}")
    for s in r["shared"]:
        L.append(f"local {s}")
    for th in r["threads"]:
        L.append(f"thread {th['cta']} {th['tid']}")
        for b in th["body"]:
            L.append("  " + b)
    for i, th in enumerate(r["threads"]):
        if th["reads"]:
            L.append(f"reads {i} " + " ".join("_" if rd[1] is None else str(rd[1]) for rd in th["reads"]))
    for f in r["finals"]:
        L.append(f"final {f['name']} = {f['want']}")
    return "\n".join(L) + "\n"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", type=int, required=True)
    ap.add_argument("--count", type=int, required=True)
    ap.add_argument("--out", required=True)
    a = ap.parse_args()
    rng = random.Random(a.seed)
    os.makedirs(os.path.join(a.out, "progs"), exist_ok=True)
    index = []
    for idx in range(a.count):
        spec = gen_spec(rng, idx)
        name = f"b{idx:04d}"
        r = render(spec)
        es = edges_of(spec)
        entry = {"name": name, "desc": describe(spec), "placement": spec["placement"], "n": spec["n"],
                 "com": spec["com"], "coll": spec["coll"], "edges": [list(e) for e in es], "twins": []}
        progs = [(name, r, None)]
        # one twin per ordering edge, each with that one edge weakened
        for j, e in enumerate(es):
            w = weakening(spec, rng, e)
            rt = render(spec, w)
            entry["twins"].append({"name": f"{name}t{j}", "edge": list(e), "weakening": w})
            progs.append((f"{name}t{j}", rt, w))
        for nm, rr, w in progs:
            with open(os.path.join(a.out, "progs", nm + ".litmus"), "w") as f:
                f.write(litmus_text(nm, spec, rr, w, name if w else None))
            with open(os.path.join(a.out, "progs", nm + ".json"), "w") as f:
                json.dump(dict(rr, name=nm), f, indent=1)
        index.append(entry)
    with open(os.path.join(a.out, "index.json"), "w") as f:
        json.dump(index, f, indent=1)
    with open(os.path.join(a.out, "distribution.json"), "w") as f:
        json.dump({"seed": a.seed, "count": a.count, "DIST": {k: ({str(kk): vv for kk, vv in v.items()} if isinstance(v, dict) else v) for k, v in DIST.items()}}, f, indent=1)


if __name__ == "__main__":
    main()
