#!/usr/bin/env python3
"""TRIFUZZ1's generator: small multi-thread memory programs for differential fuzzing (README.md).

usage: gen.py --seed S --count N --out DIR

Writes DIR/progs/<name>.litmus (the program alone: launch, declarations, threads; outcomes.py adds the `expect`,
`reads` and `final` lines), DIR/progs/<name>.json (the sidecar export.py takes, plus `kind`, `desc` and
`final_locs`, the globals whose final words the harness records), DIR/index.json and DIR/distribution.json (`DIST`).

Two kinds of program (`DIST["kind"]`). A *cycle* is diy's critical cycle (Alglave, Maranget) as in TRIBLIND1, here of
2-4 threads on as many locations: thread i's second access and thread i+1's first are joined by a communication edge
(rf, fr, co) on location i, and each thread's two accesses by an ordering edge (none, a fence, a release write or an
acquire read, the program's barrier between them); an rf edge may be an mbarrier arrive and its owner's
`try_wait.parity` loop. Its reads carry the cycle's outcome (`want`), which the harness counts as c0. A *random*
program gives each thread 1-4 accesses to random locations with random fences between, and optionally one barrier
round and one or two mbarrier arrive/wait pairs. Every instance's every counted read and every global's final word
is recorded either way; the cycle's outcome only steers the mix.

TRIBLIND1's `gen.py` is imported for `pick`, `Regs`, `sem_str` and `SCOPES`; the rest is new, because TRIBLIND1's
spec is fixed at two accesses a thread and three threads.
"""
import argparse, importlib.util, json, os, random, sys

HERE = os.path.dirname(os.path.abspath(__file__))
sys.dont_write_bytecode = True  # importing TRIBLIND1's modules leaves no cache beside them


def _load(name, path):
    s = importlib.util.spec_from_file_location(name, path)
    m = importlib.util.module_from_spec(s)
    s.loader.exec_module(m)
    return m


tb = _load("triblind_gen", os.path.join(HERE, "..", "triblind", "gen.py"))
pick, Regs, sem_str, SCOPES = tb.pick, tb.Regs, tb.sem_str, tb.SCOPES

# ---------------------------------------------------------------- the written distribution
DIST = {
    "kind": {"cycle": 0.6, "random": 0.4},
    # cta: warps of one CTA (lane 0 of each); cluster: warps of the two CTAs of one cluster, each CTA at least one;
    # grid: one CTA per thread, no cluster
    "placement": {"cta": 0.35, "cluster": 0.35, "grid": 0.30},
    "cluster_bar": {"cta": 0.4, "cluster": 0.6},  # the kind of a cluster placement's barrier round
    "threads": {2: 0.45, 3: 0.35, 4: 0.20},
    "random_locations": {2: 0.45, 3: 0.35, 4: 0.20},
    "random_accesses": {1: 0.15, 2: 0.40, 3: 0.30, 4: 0.15},
    "random_dir": {"W": 0.40, "R": 0.45, "RMW": 0.15},
    "random_fence_between": 0.30,
    "random_barrier": 0.30,                 # cta and cluster placements: one barrier round
    "random_mbar_pairs": {0: 0.75, 1: 0.18, 2: 0.07},  # cta and cluster placements
    "com": {"rf": 0.45, "fr": 0.40, "co": 0.15},
    "rf_by_mbar": 0.15,                     # cta and cluster cycles without a barrier
    "edge": {"po": 0.10, "fence": 0.40, "rel": 0.16, "acq": 0.16, "bar": 0.18},
    # a location's space (by placement); a location written twice or more stays in a space whose final word is read
    "space": {"grid": {"global": 1.0}, "cluster": {"global": 0.5, "dsmem": 0.5}, "cta": {"global": 0.5, "shared": 0.5}},
    "dsmem_owner_direct": 0.5,              # the owner CTA's thread reads its own word as `.shared::cta`, not over mapa
    "multiwrite_global": 0.7,               # random programs: a location written twice or more is global (its final read)
    "write_impl": {"st": 0.65, "exch": 0.13, "add": 0.07, "red": 0.10, "cas": 0.05},
    "read_impl": {"ld": 0.80, "add0": 0.12, "cas": 0.08},
    "rmw_impl": {"add": 0.40, "exch": 0.35, "cas": 0.25},
    "ld_sem": {"weak": 0.15, "relaxed": 0.55, "acquire": 0.15, "volatile": 0.15},
    "st_sem": {"weak": 0.15, "relaxed": 0.55, "release": 0.15, "volatile": 0.15},
    "atom_sem": {"": 0.15, "relaxed": 0.45, "acquire": 0.13, "release": 0.13, "acq_rel": 0.14},
    "red_sem": {"": 0.20, "relaxed": 0.60, "release": 0.20},
    "scope_covering": 0.70, "scope_wider": 0.20, "scope_narrower": 0.10,
    "fence_kind": {"fence.acq_rel": 0.40, "fence.sc": 0.35, "membar": 0.25},
    "fence_scope": {"grid": {"cta": 0.10, "cluster": 0.10, "gpu": 0.60, "sys": 0.20},
                    "cluster": {"cta": 0.15, "cluster": 0.45, "gpu": 0.30, "sys": 0.10},
                    "cta": {"cta": 0.50, "cluster": 0.10, "gpu": 0.30, "sys": 0.10}},
    "shared_spelling": {".shared": 0.6, ".shared::cta": 0.4},
    "ctabar_spelling": {"bar": 0.7, "barrier": 0.3},
    "ctabar_arrive_if_nothing_after": 0.3,  # a CTA barrier: a thread with no access after it arrives
    "cbar_arrive_sem": {"": 0.3, "release": 0.5, "relaxed": 0.2},
    "cbar_wait_sem": {"": 0.4, "acquire": 0.6},
    "cbar_aligned": 0.5,
    "mbar_sem": {"": 0.4, "release": 0.4, "relaxed": 0.2},   # arrive; a wait takes acquire for release
    "mbar_scope": {"cta": 0.5, "cluster": 0.5},
}
COVER = {"cta": "cta", "cluster": "cluster", "grid": "gpu"}
LOCS = "xyzw"


def scope_for(rng, pl):
    ci = SCOPES.index(COVER[pl])
    u = rng.random()
    if u < DIST["scope_covering"]:
        sc = COVER[pl]
    elif u < DIST["scope_covering"] + DIST["scope_wider"]:
        sc = SCOPES[min(3, ci + rng.randint(1, 3 - ci))] if ci < 3 else COVER[pl]
    else:
        sc = SCOPES[ci - 1] if ci > 0 else COVER[pl]
    return sc


def access(rng, pl, d, loc):
    """An access of direction d (W, R, RMW) to loc, without values."""
    impl = pick(rng, {"W": DIST["write_impl"], "R": DIST["read_impl"], "RMW": DIST["rmw_impl"]}[d])
    a = {"op": "acc", "dir": d, "loc": loc, "impl": impl}
    a["sem"] = pick(rng, DIST["st_sem"] if impl == "st" else DIST["ld_sem"] if impl == "ld" else
                    DIST["red_sem"] if impl == "red" else DIST["atom_sem"])
    a["scope"] = scope_for(rng, pl)
    return a


def fence(rng, pl):
    fk = pick(rng, DIST["fence_kind"])
    sc = pick(rng, DIST["fence_scope"][pl])
    if fk == "membar" and sc == "cluster":
        sc = "gpu"
    return {"op": "fence", "kind": fk, "scope": sc}


def barrier_op(rng, spec, nothing_after=False):
    """The program's barrier: a CTA barrier (barrier 1, the CTA's warps), where a thread with nothing after it may
    only arrive, or a cluster barrier."""
    if spec["bar_kind"] == "cta":
        return {"op": "bar", "spell": spec["ctabar_spell"],
                "arrive": nothing_after and rng.random() < DIST["ctabar_arrive_if_nothing_after"]}
    return {"op": "cbar", "asem": spec["cbar_asem"], "wsem": spec["cbar_wsem"], "aligned": spec["cbar_aligned"]}


def place(rng, pl, n):
    """Each thread's CTA and %tid.x: warps of CTA 0, one CTA each, or warps of CTAs 0 and 1 (both used)."""
    if pl == "grid":
        return [(i, 0) for i in range(n)]
    ctas = [0] * n
    if pl == "cluster":
        k = rng.randint(1, n - 1)
        ctas = [0] * k + [1] * (n - k)
        rng.shuffle(ctas)
    return [(c, 32 * ctas[:i].count(c)) for i, c in enumerate(ctas)]


def new_spec(rng, idx, kind, pl, n):
    return {"idx": idx, "kind": kind, "placement": pl, "n": n, "locs": {}, "mbars": {},
            "threads": [{"cta": c, "tid": t, "ops": []} for c, t in place(rng, pl, n)],
            "bar_kind": "cta" if pl == "cta" else pick(rng, DIST["cluster_bar"]) if pl == "cluster" else None,
            "ctabar_spell": pick(rng, DIST["ctabar_spelling"]),
            "cbar_asem": pick(rng, DIST["cbar_arrive_sem"]), "cbar_wsem": pick(rng, DIST["cbar_wait_sem"]),
            "cbar_aligned": rng.random() < DIST["cbar_aligned"]}


def mbar_pair(rng, spec, M, a, b):
    """Thread a arrives once on M (count 1), owned by b's CTA, and b waits for phase 0."""
    th = spec["threads"]
    spec["mbars"][M] = {"owner": th[b]["cta"]}
    sem = pick(rng, DIST["mbar_sem"])
    sc = pick(rng, DIST["mbar_scope"]) if sem else ""
    if sem and th[a]["cta"] != th[b]["cta"]:
        sc = "cluster" if rng.random() < 0.8 else "cta"
    wsem = {"": "", "release": "acquire", "relaxed": "relaxed"}[sem]
    return ({"op": "marrive", "mbar": M, "sem": sem, "scope": sc},
            {"op": "mwait", "mbar": M, "sem": wsem, "scope": sc})


# ---------------------------------------------------------------- cycles
def gen_cycle(rng, idx, pl, n):
    spec = new_spec(rng, idx, "cycle", pl, n)
    com = [pick(rng, DIST["com"]) for _ in range(n)]
    src = {"rf": "W", "fr": "R", "co": "W"}
    dst = {"rf": "R", "fr": "W", "co": "W"}
    th = spec["threads"]
    edges = []
    for i in range(n):
        opts = dict(DIST["edge"])
        if pl == "grid":
            opts.pop("bar")
        edges.append(pick(rng, opts))
    has_bar = "bar" in edges
    # location i carries com edge i, from thread i's second access to thread i+1's first
    by_mbar = [com[i] == "rf" and pl != "grid" and not has_bar and rng.random() < DIST["rf_by_mbar"] for i in range(n)]
    for i in range(n):
        sp = "global" if com[i] == "co" else pick(rng, DIST["space"][pl])
        if not by_mbar[i]:
            spec["locs"][LOCS[i]] = {"space": sp, "owner": rng.choice([th[i]["cta"], th[(i + 1) % n]["cta"]])}
    accs = []
    for i in range(n):
        j = (i - 1) % n
        pair = []
        for d, li in ((dst[com[j]], j), (src[com[i]], i)):
            pair.append(None if by_mbar[li] else access(rng, pl, d, LOCS[li]))
        accs.append(pair)
    # values: write 1 (2 for a co edge's second); rf reads 1, fr reads 0
    for i in range(n):
        L = LOCS[i]
        s, d = accs[i][1], accs[(i + 1) % n][0]
        if by_mbar[i]:
            continue
        if com[i] == "rf":
            s["val"], d["want"] = 1, 1
        elif com[i] == "fr":
            s["want"], d["val"] = 0, 1
        else:
            s["val"], d["val"] = 1, 2
            spec["locs"][L]["final"] = 2
    # a cas: a read never writes (it compares with 7, never written); a write expects the value before it
    for i in range(n):
        for k, a in enumerate(accs[i]):
            if a is not None and a["impl"] == "cas":
                a["cmp"] = 7 if a["dir"] == "R" else (1 if (k == 0 and com[(i - 1) % n] == "co") else 0)
    # mbar edges
    marr = {}
    for i in range(n):
        if by_mbar[i]:
            marr[i] = mbar_pair(rng, spec, f"M{i}", i, (i + 1) % n)
    for i in range(n):
        first = accs[i][0] if accs[i][0] is not None else marr[(i - 1) % n][1]
        second = accs[i][1] if accs[i][1] is not None else marr[i][0]
        e = edges[i]
        mid = []
        if e == "fence":
            mid = [fence(rng, pl)]
        elif e == "rel":
            # a release write (an mbarrier arrive, st, red or atom); a read takes a fence instead
            if second["op"] == "marrive":
                second["sem"], second["scope"] = "release", second["scope"] or COVER[pl]
            elif second["impl"] in ("st", "red"):
                second["sem"] = "release"
            elif second["impl"] != "ld":
                second["sem"] = rng.choice(["release", "acq_rel"])
            else:
                mid = [fence(rng, pl)]
        elif e == "acq":
            # an acquire read (a wait, ld or atom); a write takes a fence instead
            if first["op"] == "mwait":
                first["sem"], first["scope"] = "acquire", first["scope"] or COVER[pl]
            elif first["impl"] == "ld":
                first["sem"] = "acquire"
            elif first["impl"] not in ("st", "red"):
                first["sem"] = rng.choice(["acquire", "acq_rel"])
            else:
                mid = [fence(rng, pl)]
        ops = [first] + mid + [second]
        if has_bar:
            if e == "bar":
                ops = [first, barrier_op(rng, spec), second]
            else:
                pos = rng.choice(["pre", "post"])
                b = barrier_op(rng, spec, pos == "post")
                ops = [b] + ops if pos == "pre" else ops + [b]
        th[i]["ops"] = ops
    spec["com"], spec["edges"] = com, edges
    spec["desc"] = f"cycle {'+'.join(c + ('(mbar)' if m else '') for c, m in zip(com, by_mbar))} edges {','.join(edges)}"
    return spec


# ---------------------------------------------------------------- random programs
def gen_random(rng, idx, pl, n):
    spec = new_spec(rng, idx, "random", pl, n)
    nl = pick(rng, DIST["random_locations"])
    th = spec["threads"]
    segs = [[[]] for _ in range(n)]
    has_bar = pl != "grid" and rng.random() < DIST["random_barrier"]
    if has_bar:
        segs = [[[], []] for _ in range(n)]
    for i in range(n):
        k = pick(rng, DIST["random_accesses"])
        for _ in range(k):
            a = access(rng, pl, pick(rng, DIST["random_dir"]), LOCS[rng.randrange(nl)])
            s = rng.randrange(len(segs[i]))
            if segs[i][s] and rng.random() < DIST["random_fence_between"]:
                segs[i][s].append(fence(rng, pl))
            segs[i][s].append(a)
    used = sorted({a["loc"] for sg in segs for s in sg for a in s if a["op"] == "acc"})
    writes = {L: sum(1 for sg in segs for s in sg for a in s if a["op"] == "acc" and a["loc"] == L and a["dir"] != "R")
              for L in used}
    for L in used:
        sp = pick(rng, DIST["space"][pl])
        if writes[L] >= 2 and rng.random() < DIST["multiwrite_global"]:
            sp = "global"
        spec["locs"][L] = {"space": sp, "owner": rng.choice([t["cta"] for t in th])}
    # mbarrier pairs: arriver a < waiter b (no wait cycle), both in the same barrier segment
    if pl != "grid" and n >= 2:
        for m in range(pick(rng, DIST["random_mbar_pairs"])):
            a, b = sorted(rng.sample(range(n), 2))
            s = rng.randrange(len(segs[a]))
            ar, wt = mbar_pair(rng, spec, f"M{m}", a, b)
            segs[a][s].insert(rng.randint(0, len(segs[a][s])), ar)
            segs[b][s].insert(rng.randint(0, len(segs[b][s])), wt)
    for i in range(n):
        ops = list(segs[i][0])
        if has_bar:
            ops += [barrier_op(rng, spec, not segs[i][1])] + segs[i][1]
        th[i]["ops"] = ops
    # values: each write to a location a distinct value 1, 2, ...; a cas compares with 0 or another write's value
    nxt = {}
    for t in th:
        for a in t["ops"]:
            if a["op"] == "acc" and a["impl"] in ("st", "exch", "add", "red", "cas"):
                nxt[a["loc"]] = nxt.get(a["loc"], 0) + 1
                a["val"] = nxt[a["loc"]]
    for t in th:
        for a in t["ops"]:
            if a["op"] == "acc" and a["impl"] == "cas":
                a["cmp"] = rng.choice([0] + [v for v in range(1, nxt[a["loc"]] + 1) if v != a["val"]])
    spec["desc"] = f"random {nl} locations" + (" barrier" if has_bar else "") + (f" {len(spec['mbars'])} mbarrier pairs" if spec["mbars"] else "")
    return spec


# ---------------------------------------------------------------- rendering
def render(spec):
    pl, n, locs, mbars, threads = spec["placement"], spec["n"], spec["locs"], spec["mbars"], spec["threads"]
    warps = {c: sum(t["cta"] == c for t in threads) for c in {t["cta"] for t in threads}}  # a CTA's program warps
    globals_ = [{"name": L, "decl": f".global .align 4 .u32 {L};"} for L, d in locs.items() if d["space"] == "global"]
    shared = [f".shared .align 4 .u32 {L};" for L, d in locs.items() if d["space"] != "global"]
    shared += [f".shared .align 8 .b64 {M};" for M in mbars]
    cross = any(d["space"] != "global" for d in locs.values()) or bool(mbars)
    spell = random.Random(spec["idx"])  # the spelling of shared accesses, and whether an owner goes over mapa
    out = []
    for i, th in enumerate(threads):
        R = Regs()
        addr, setup, body, reads = [], [], [], []
        gaddr, daddr, direct = {}, {}, set()
        lab = [0]

        def label():
            lab[0] += 1
            return f"L{i}_{lab[0]}"

        def remote(name, owner):
            if name not in daddr:
                ra, rb = R.R(), R.R()
                addr.extend([f"mov.u32 {ra}, {name};", f"mapa.shared::cluster.u32 {rb}, {ra}, {owner};"])
                daddr[name] = rb
            return daddr[name]

        for a in th["ops"]:
            if a["op"] == "acc":
                d = locs[a["loc"]]
                if d["space"] == "global" and a["loc"] not in gaddr:
                    rd = R.RD(); gaddr[a["loc"]] = rd; addr.append(f"mov.u64 {rd}, {a['loc']};")
                if d["space"] == "dsmem" and a["loc"] not in direct and a["loc"] not in daddr:
                    if d["owner"] == th["cta"] and spell.random() < DIST["dsmem_owner_direct"]:
                        direct.add(a["loc"])
                    else:
                        remote(a["loc"], d["owner"])
            if a["op"] == "marrive" and mbars[a["mbar"]]["owner"] != th["cta"]:
                remote(a["mbar"], mbars[a["mbar"]]["owner"])
        if all(t2["cta"] != th["cta"] for t2 in threads[:i]):
            inits = [f"mbarrier.init.shared::cta.b64 [{M}], 1;" for M, d in mbars.items() if d["owner"] == th["cta"]]
            setup += inits
            setup += [f"st.shared.u32 [{L}], 0;" for L, d in locs.items()
                      if d["space"] == "shared" or (d["space"] == "dsmem" and d["owner"] == th["cta"])]
            if inits and pl == "cluster":
                setup.append("fence.mbarrier_init.release.cluster;")
        if cross:
            setup += [f"bar.sync 0, {32 * n};"] if pl == "cta" else ["barrier.cluster.arrive;", "barrier.cluster.wait;"]
        for a in th["ops"]:
            o = a["op"]
            if o == "fence":
                if a["kind"] == "membar":
                    body.append({"cta": "membar.cta;", "gpu": "membar.gl;", "sys": "membar.sys;"}[a["scope"]])
                else:
                    body.append(f"{a['kind']}.{a['scope']};")
            elif o == "bar":
                kw = a["spell"]
                N = 32 * warps[th["cta"]]
                body.append(f"{kw}.arrive 1, {N};" if a["arrive"] else f"{kw}.sync 1, {N};")
            elif o == "cbar":
                al = ".aligned" if a["aligned"] else ""
                asem = f".{a['asem']}" if a["asem"] else ""
                # the wait is never spelled as the setup's plain `barrier.cluster.wait;` (export.py's v2 mark)
                wsem = ".acquire" if a["wsem"] or not a["aligned"] else ""
                body += [f"barrier.cluster.arrive{asem}{al};", f"barrier.cluster.wait{wsem}{al};"]
            elif o == "marrive":
                own = mbars[a["mbar"]]["owner"] == th["cta"]
                s = f".{a['sem']}" if a["sem"] else ""
                sc = f".{a['scope']}" if a["sem"] and a["scope"] else ""
                if own:
                    body.append(f"mbarrier.arrive{s}{sc}.shared::cta.b64 _, [{a['mbar']}];")
                else:
                    body.append(f"mbarrier.arrive{s}{sc}.shared::cluster.b64 _, [{daddr[a['mbar']]}];")
            elif o == "mwait":
                lb, p = label(), R.P()
                s = f".{a['sem']}" if a["sem"] else ""
                sc = f".{a['scope']}" if a["sem"] and a["scope"] else ""
                body += [f"{lb}:", f"mbarrier.try_wait.parity{s}{sc}.shared::cta.b64 {p}, [{a['mbar']}], 0;", f"@!{p} bra {lb};"]
            else:
                d = locs[a["loc"]]
                if d["space"] == "global":
                    sp, op = ".global", f"[{gaddr[a['loc']]}]"
                elif a["loc"] in daddr:
                    sp, op = ".shared::cluster", f"[{daddr[a['loc']]}]"
                else:
                    sp, op = pick(spell, DIST["shared_spelling"]), f"[{a['loc']}]"
                sem, sc, impl = a["sem"], a["scope"], a["impl"]
                ss = sem_str(sem, sc)
                if impl == "st":
                    body.append(f"st{ss}{sp}.u32 {op}, {a['val']};")
                elif impl == "red":
                    reads.append([None, None, a["loc"]])  # an atomic: `reads` answers it too, with `_`
                    body.append(f"red{ss}{sp}.add.u32 {op}, {a['val']};")
                else:
                    r = R.R()
                    reads.append([r, a.get("want"), a["loc"]])
                    if impl == "ld":
                        body.append(f"ld{ss}{sp}.u32 {r}, {op};")
                    elif impl == "add0":
                        body.append(f"atom{ss}{sp}.add.u32 {r}, {op}, 0;")
                    elif impl == "add":
                        body.append(f"atom{ss}{sp}.add.u32 {r}, {op}, {a['val']};")
                    elif impl == "exch":
                        body.append(f"atom{ss}{sp}.exch.b32 {r}, {op}, {a['val']};")
                    elif impl == "cas":
                        body.append(f"atom{ss}{sp}.cas.b32 {r}, {op}, {a['cmp']}, {a.get('val', a['cmp'])};")
                    else:
                        raise ValueError(impl)
        tail = ["barrier.cluster.arrive;", "barrier.cluster.wait;"] if (pl == "cluster" and cross) else []
        out.append({"cta": th["cta"], "tid": th["tid"], "body": addr + setup + body + tail, "reads": reads, "keep": []})
    # values each location can hold: 0 and its writes, closed under its adds (export.py's check counts others as c1)
    locvals = {}
    for L in locs:
        base, adds = {0}, []
        for th in threads:
            for a in th["ops"]:
                if a["op"] == "acc" and a["loc"] == L and "val" in a:
                    (adds.append if a["impl"] in ("add", "red") else base.add)(a["val"])
        for v in adds:
            base |= {b + v for b in base}
        locvals[L] = sorted(base)
    finals = [{"name": L, "want": d["final"]} for L, d in locs.items() if d.get("final") is not None]
    grid, block = len(warps), 32 * max(warps.values())
    if pl == "grid":
        block = 1
    return {"placement": pl, "grid": grid, "block": block, "cluster": 2 if pl == "cluster" else 1, "threads": out,
            "globals": globals_, "shared": shared, "finals": finals, "final_locs": [g["name"] for g in globals_],
            "values": sorted({v for vs in locvals.values() for v in vs}), "locvals": locvals}


def litmus_text(name, spec, r, seed):
    L = [f"name {name}: generated {spec['placement']} {spec['desc']}",
         f"note Generated by hardware/tests/fuzz-litmus/gen.py (seed {seed}); outcomes.py adds the outcome observed."]
    if r["grid"] > 1:
        L.append(f"grid {r['grid']}")
    if r["cluster"] > 1:
        L.append(f"cluster {r['cluster']}")
    if r["block"] > 1:
        L.append(f"block {r['block']}")
    L += [f"decl {g['decl']}" for g in r["globals"]]
    L += [f"local {s}" for s in r["shared"]]
    for th in r["threads"]:
        L.append(f"thread {th['cta']} {th['tid']}")
        L += ["  " + b for b in th["body"]]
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
        kind, pl, n = pick(rng, DIST["kind"]), pick(rng, DIST["placement"]), pick(rng, DIST["threads"])
        spec = (gen_cycle if kind == "cycle" else gen_random)(rng, idx, pl, n)
        name = f"f{a.seed}_{idx:04d}"
        r = dict(render(spec), name=name, kind=kind, desc=spec["desc"])
        with open(os.path.join(a.out, "progs", name + ".litmus"), "w") as f:
            f.write(litmus_text(name, spec, r, a.seed))
        with open(os.path.join(a.out, "progs", name + ".json"), "w") as f:
            json.dump(r, f, indent=1)
        index.append({"name": name, "kind": kind, "placement": pl, "n": n, "desc": spec["desc"]})
    with open(os.path.join(a.out, "index.json"), "w") as f:
        json.dump(index, f, indent=1)
    with open(os.path.join(a.out, "distribution.json"), "w") as f:
        json.dump({"seed": a.seed, "count": a.count,
                   "DIST": {k: ({str(kk): vv for kk, vv in v.items()} if isinstance(v, dict) else v) for k, v in DIST.items()}},
                  f, indent=1)


if __name__ == "__main__":
    main()
