#!/usr/bin/env python3
"""ours's generator: the second distribution, random small programs around the asynchronous-copy, proxy-fence and
Tensor Memory ordering edges.

usage: gen2.py --seed S --count N --out DIR [--floor F]

--floor F: after N programs, go on drawing until every edge kind drawn so far has a twin in F programs (at most 3N).

A program hands a datum D from a producer P to a consumer C (shape `mp`: P writes D, signals; C waits, reads D; the
outcome is C reading D's value from before P's write) or back (shape `war`: C reads D, signals; P waits, overwrites D;
the outcome is C's read returning the overwrite), directly or through a relay thread R (wait, signal). D lives in global
memory, in a CTA's shared memory (a cluster peer reaching it remotely) or in Tensor Memory; P's and C's accesses are
generic loads and stores, bulk copies in either direction (`cp.async.bulk`, completed on an mbarrier or a bulk group),
`cp.async` (completed by a group or an mbarrier arrive), or `tcgen05.st`/`ld` (not `tcgen05.cp` or `.mma`: the checker
ran out of 64 GB on the smallest `tcgen05.cp` program, the only shape it takes being 128x256b). The ordering between a thread's
access and its signal is built from components, each one ordering edge: the access's completion (a wait, moved after
the signal in the twin), a proxy fence, a tcgen05 fence (dropped in the twin), the signal's release or acquire or thread
fence (ours's weakenings), or a completion mechanism standing for the signal (cp.async.mbarrier.arrive, replaced by
a plain arrive in the twin; a copy's own complete-tx, read before the wait in the twin). Every program has one twin per
edge, and one more twin, `L`, a calibration of the shape rather than of an edge: the signaller's access moved after its
signal. The outcome is a `final` line on a word C stores its read to (or a bulk
store's destination word), so no `reads` line is counted.

Sizes: the model's program copies Sm bytes (16, 32 or 64; the checker's cost grows fast with bytes); the run's program
is the same text with every copy size, `expect_tx` count, tile and source array scaled to Sr bytes (4, 8 or 16 KiB) and
the checked words moved to the end (`§` tokens, `expand`). `cp.async` and tcgen05 are not scaled. Each lane-0
thread of a Tensor Memory warp stands for its whole warp: the run runs all 32 lanes of warps 0 and 4, the lane-0
predicate (`%p15`) guarding every single-thread step. The run may also queue harness-private bulk copies ahead of a
program's own (`pad`), never in the model. `render(spec, weak, mode)` builds both texts from one spec.

The distribution is `DIST` below, printed into DIR/distribution.json; nothing is dropped for its verdict.
"""
import argparse, collections, json, os, random

DIST = {
    "placement": {"cta": 0.20, "grid": 0.55, "cluster": 0.25},   # renormalised over those the hand-off allows; T1510's
    # calibrated programs were mostly grid-placed
    "relay": 0.25,
    # the hand-off drawn first: "shape home first second", first/second in signalling order (mp: P's write, C's read;
    # war: C's read, P's overwrite); "+done": the access's completion mechanism is P's signal to C (its copy completing on
    # C's barrier, or cp.async.mbarrier.arrive.noinc). Weights follow the table (ours table.md): edges shown broken
    # on a B300 weigh more; each edge kind keeps at least 20 programs at the blind set's size (checked before freezing).
    "combo": {"mp global st bload": 0.06, "mp global st cpa": 0.04, "mp global bstore ld": 0.07,
              "mp global bstore bload": 0.04, "mp global bstore cpa": 0.02, "mp shared st bstore": 0.07,
              "mp shared bload ld": 0.06, "mp shared bload+done ld": 0.06, "mp shared bload bstore": 0.03,
              "mp shared cpa ld": 0.03, "mp shared cpa+done ld": 0.08, "mp tmem tst tld": 0.09,
              "war shared bstore st": 0.07, "war shared ld bload": 0.07, "war shared ld cpa": 0.03,
              "war shared bstore bload": 0.04, "war global bload st": 0.05, "war global bload bstore": 0.03,
              "war global cpa st": 0.03, "war global ld bstore": 0.04, "war tmem tld tst": 0.09},
    # Tensor Memory weighs less than the table alone would give: the checker leaves the hang search of every Tensor
    # Memory hand-off tried so far undecided (`stall search undecided`), so those programs are counted, not run
    "signal": {"flag": 0.35, "mbar": 0.30, "bar": 0.15, "cbar": 0.60},  # renormalised over those allowed
    "flag_space": {"global": 0.6, "shared": 0.4},
    "release": {"rel": 0.55, "fence": 0.30, "red": 0.15},       # how a flag or arrive signal releases
    "acquire": {"acq": 0.65, "fence": 0.35},                    # how a spin or wait loop acquires
    "fence_kind": {"fence.acq_rel": 0.5, "fence.sc": 0.3, "membar": 0.2},
    "scope_wider": 0.2,                                         # a release/acquire/fence scope wider than covering
    "proxy_side": {"P": 0.35, "C": 0.35, "both": 0.30},         # where the proxy fence between generic and async goes
    "proxy_after_async_write": 0.6,                              # a proxy fence after an async write's completion
    "proxy_spelling": {"space": 0.75, "plain": 0.20, "other": 0.05},
    "arm": {"issuer": 0.6, "owner": 0.4},                       # who arms a copy's mbarrier with expect_tx
    "phases": {0: 0.6, 1: 0.25, 2: 0.15},                       # mbarrier phases completed in setup first
    "cpa_size": {4: 0.25, 8: 0.25, 16: 0.5},
    "cpa_done": {"group": 0.5, "mbar": 0.5},
    "width": {4: 0.5, 8: 0.2, 16: 0.3},                         # a generic store's width at D's checked end
    "Sm": {16: 0.6, 32: 0.25, 64: 0.15},                        # model copy size
    "Sr": {4096: 0.4, 8192: 0.3, 16384: 0.3},                   # run copy size
    "pad": {0: 0.4, 32768: 0.3, 131072: 0.3},                   # run only: bytes queued ahead of a bulk copy
    "shared_spelling": {".shared": 0.6, ".shared::cta": 0.4},
}
SCOPES = ["cta", "cluster", "gpu", "sys"]
COVER = {"cta": "cta", "cluster": "cluster", "grid": "gpu"}
ASYNC_W = {"bstore", "bload", "cpa", "tst"}
ASYNC_R = {"bstore", "bload", "cpa", "tld"}


def pick(rng, d):
    ks = list(d.keys())
    return rng.choices(ks, weights=[d[k] for k in ks], k=1)[0]


class Regs:
    def __init__(self):
        self.n = {"r": 0, "rd": 1, "p": 1}  # %rd0 kept for `_`-free state results, %p0 free

    def R(self):
        self.n["r"] += 1; assert self.n["r"] <= 27; return f"%r{self.n['r']}"   # %r28 zero, %r29 lane

    def RD(self):
        self.n["rd"] += 1; assert self.n["rd"] <= 28; return f"%rd{self.n['rd']}"

    def P(self):
        self.n["p"] += 1; assert self.n["p"] <= 12; return f"%p{self.n['p']}"   # %p13 setup, %p14 teardown, %p15 lane 0


# ---------------------------------------------------------------- abstract programs
def wider(rng, sc):
    i = SCOPES.index(sc)
    if i < 3 and rng.random() < DIST["scope_wider"]:
        return SCOPES[rng.randint(i + 1, 3)]
    return sc


def gen_spec(rng, idx):
    for _ in range(1000):
        s = try_spec(rng, idx)
        if s:
            return s
    raise RuntimeError("no spec")


def try_spec(rng, idx):
    combo = pick(rng, DIST["combo"]).split()
    shape, home, first, second = combo
    done = first.endswith("+done")
    first = first.replace("+done", "")
    pw, cr = (first, second) if shape == "mp" else (second, first)
    pls = dict(DIST["placement"])
    if home == "tmem" or (done and pw == "cpa"):
        pls = {"cta": 1.0}
    elif home == "shared":
        pls.pop("grid")
    pl = pick(rng, pls)
    relay = rng.random() < DIST["relay"] and not done
    n = 3 if relay else 2
    # roles: P, C, R; mp: chain P -> (R ->) C; war: chain C -> (R ->) P
    roles = ["P", "R", "C"] if relay else ["P", "C"]
    order = roles if shape == "mp" else roles[::-1]   # signalling order: order[0] signals first
    # placement of roles
    if pl == "cta":
        if home == "tmem":
            w = {"P": 0, "C": 4} if rng.random() < 0.5 else {"P": 4, "C": 0}
            w["R"] = rng.choice([1, 2])
        else:
            ws = rng.sample([0, 1, 2, 3], 3)
            w = {"P": ws[0], "C": ws[1], "R": ws[2]}
        where = {r: (0, 32 * w[r]) for r in roles}
    else:
        ranks = list(range(n))
        rng.shuffle(ranks)
        where = {r: (ranks[i], 0) for i, r in enumerate(roles)}
    spec = {"idx": idx, "placement": pl, "shape": shape, "home": home, "pw": pw, "cr": cr, "roles": roles,
            "order": order, "where": where, "n": n}
    # D's owner CTA (shared home): the CTA whose thread needs D local
    if home == "shared":
        need_local = []
        if pw in ("cpa", "bstore") or (pw == "bload" and shape == "war"):
            need_local.append("P")  # cp.async and bulk stores use shared::cta; a war refill by P targets its own tile
        if cr in ("cpa", "bstore"):
            need_local.append("C")
        if shape == "war" and cr == "bstore":
            need_local = ["C"] + [x for x in need_local if x != "C"]
        if shape == "mp" and pw == "bload":
            # the copy completes on its waiter's barrier, in the tile's CTA; a consumer reading by cp.async or a bulk
            # store still needs its own tile
            need_local = ["C"] if done else ["P"] + [x for x in need_local if x != "P"]
        if pl == "cluster" and len(need_local) == 2 and where["P"][0] != where["C"][0]:
            return None
        owner_role = need_local[0] if need_local else rng.choice(["P", "C"])
        spec["owner"] = where[owner_role][0]
    else:
        spec["owner"] = None
    # signals between consecutive roles of `order`
    sigs = []
    for a, b in zip(order, order[1:]):
        opts = dict(DIST["signal"])
        same_cta = where[a][0] == where[b][0]
        if pl != "cta":
            opts.pop("bar")
        if pl != "cluster" or n != 2:
            opts.pop("cbar")
        opts.pop("done", None)
        if done and a == "P":
            opts = {"done": 1.0}
        if pl == "grid":
            opts.pop("mbar", None)
        sig = pick(rng, opts)
        s = {"from": a, "to": b, "kind": sig}
        if sig == "flag":
            s["space"] = "global" if pl == "grid" else pick(rng, DIST["flag_space"])
        if sig in ("flag", "mbar"):
            cov = COVER[pl] if not same_cta else "cta"
            if pl == "cluster" and not same_cta:
                cov = "cluster"
            s["rel"] = pick(rng, DIST["release"]) if sig == "flag" else pick(rng, {"rel": 0.7, "fence": 0.3})
            s["acq"] = pick(rng, DIST["acquire"])
            s["rel_scope"] = wider(rng, cov); s["acq_scope"] = wider(rng, cov)
            if sig == "mbar":   # an mbarrier operation's scope is .cta or .cluster
                s["rel_scope"] = min(s["rel_scope"], "cluster", key=SCOPES.index)
                s["acq_scope"] = min(s["acq_scope"], "cluster", key=SCOPES.index)
            s["fence_rel"] = pick(rng, DIST["fence_kind"]); s["fence_acq"] = pick(rng, DIST["fence_kind"])
            s["fscope_rel"] = wider(rng, cov); s["fscope_acq"] = wider(rng, cov)
            s["cover"] = cov
            if sig == "mbar":
                s["phases"] = pick(rng, DIST["phases"])
                s["default"] = rng.random() < 0.4   # spelled without .release/.acquire (defaults), when its scope is cta
        sigs.append(s)
    spec["sigs"] = sigs
    # D's parameters
    spec["Sm"] = pick(rng, DIST["Sm"]); spec["Sr"] = pick(rng, DIST["Sr"])
    spec["v"] = rng.randint(1, 9)
    spec["width"] = pick(rng, DIST["width"])
    spec["cpa_size"] = pick(rng, DIST["cpa_size"]); spec["cpa_done"] = pick(rng, DIST["cpa_done"])
    spec["arm"] = pick(rng, DIST["arm"]); spec["copy_phases"] = pick(rng, DIST["phases"])
    spec["pad"] = pick(rng, DIST["pad"])
    spec["spell"] = pick(rng, DIST["shared_spelling"])
    spec["generic_sem"] = rng.choice(["", "", ".relaxed", ".volatile"])
    # proxy fences: generic and async proxies meeting on D across the hand-off
    pg = pw not in ASYNC_W   # P's access generic
    cg = cr not in ASYNC_R
    gen_async = {"global": ".global", "shared": ".shared::cta", "tmem": None}[home]
    spec["proxy"] = []
    if home != "tmem":
        if pg != cg and not (pw == "cpa" or cr == "cpa"):
            side = pick(rng, DIST["proxy_side"])
            if (shape == "mp" and not pg) or (shape == "war" and not cg):
                # an async access first, then the generic one: its completion may suffice; a fence sometimes
                if rng.random() >= DIST["proxy_after_async_write"]:
                    side = None
            if side:
                for sd in (["P", "C"] if side == "both" else [side]):
                    spec["proxy"].append({"side": sd, "sp": proxy_spelling(rng, gen_async)})
        elif pw == "cpa" or cr == "cpa":
            if rng.random() < 0.3:
                spec["proxy"].append({"side": rng.choice(["P", "C"]), "sp": proxy_spelling(rng, gen_async)})
    spec["proxy_src"] = proxy_spelling(rng, ".shared::cta")    # a bulk store's or tcgen05.cp's own source fence
    spec["proxy_gsrc"] = proxy_spelling(rng, ".global")        # a bulk load's own source fence (P writes it)
    spec["relay_fence"] = rng.random() < 0.3
    spec["lower"] = [rng.random() < 0.5 for _ in range(4)]   # a fence's weakening: a lower scope (if any) or dropped
    spec["relay_fk"] = pick(rng, DIST["fence_kind"]); spec["relay_fs"] = wider(rng, COVER[pl])
    return spec


def proxy_spelling(rng, sp):
    k = pick(rng, DIST["proxy_spelling"])
    if k == "plain" or sp is None:
        return ""
    if k == "other":
        return {".global": ".shared::cta", ".shared::cta": ".global"}[sp]
    return sp


# ---------------------------------------------------------------- bodies with weakenable components
def _render(items, wk, moved):
    out = []
    for it in items:
        if isinstance(it, str):
            out.append(it)
        elif it[0] == "A":
            out.append(("ANCHOR", it[1]))
        else:
            _, cid, sub, mode, alt, anc = it
            if cid != wk:
                out.extend(_render(sub, wk, moved))
            elif mode == "replace":
                out.extend(_render(alt, wk, moved))
            elif mode == "move":
                moved.setdefault(anc, []).extend(_render(sub, wk, moved))
    return out


def render_items(items, wk):
    moved = {}
    flat = _render(items, wk, moved)
    out = []
    for x in flat:
        if isinstance(x, tuple):
            out.extend(l for l in moved.get(x[1], []) if not isinstance(l, tuple))
        else:
            out.append(x)
    return out


class Prog:
    """One program under construction: its threads' items, declarations, edges and outcome."""

    def __init__(self, spec):
        self.spec = spec
        self.items = {r: [] for r in spec["roles"]}
        self.setup = {r: [] for r in spec["roles"]}
        self.edges = []          # (cid, kind, role, description)
        self.globals = {}        # name -> (bytes, scaled)
        self.shared = {}         # name -> decl (with § sizes)
        self.finals = []         # (name, offset token, value)
        self.values = {}         # location -> values written (for the harness's value-from-no-write check)
        self.regs = {r: Regs() for r in spec["roles"]}
        self.ncomp = 0

    def comp(self, role, kind, desc, sub, mode="drop", alt=None, anchor=None):
        cid = f"e{self.ncomp}"
        self.ncomp += 1
        self.edges.append((cid, kind, role, desc))
        return ("C", cid, sub, mode, alt or [], anchor)

    def glob(self, name, size_token):
        self.globals[name] = size_token




def build(spec):
    """The spec as a Prog: per-thread address lines, setup and body items (components, anchors), the outcome."""
    pl, shape, home, pw, cr = spec["placement"], spec["shape"], spec["home"], spec["pw"], spec["cr"]
    roles, where, v = spec["roles"], spec["where"], spec["v"]
    pr = Prog(spec)
    tm = home == "tmem"
    whole = {r: tm and where[r][1] in (0, 128) for r in roles}
    pr.whole = whole
    addr = {r: [] for r in roles}
    body = {r: [] for r in roles}
    cta = {r: where[r][0] for r in roles}
    remote, gaddr = {}, {}
    cover = COVER[pl]

    def R(r):
        return pr.regs[r]

    def sh(r, name, owner):
        """Operand for shared `name` of CTA `owner` seen from role r, and whether it is remote."""
        if owner == cta[r]:
            return name, False
        if (r, name) not in remote:
            ra, rb = R(r).R(), R(r).R()
            addr[r] += [f"mov.u32 {ra}, {name};", f"mapa.shared::cluster.u32 {rb}, {ra}, {owner};"]
            remote[(r, name)] = rb
        return remote[(r, name)], True

    def gp(r, name):
        if (r, name) not in gaddr:
            rd = R(r).RD()
            addr[r].append(f"mov.u64 {rd}, {name};")
            gaddr[(r, name)] = rd
        return gaddr[(r, name)]

    pred = {r: ("@%p15 " if whole[r] else "") for r in roles}
    bulk = pw in ("bstore", "bload") or cr in ("bstore", "bload")
    csize = spec["cpa_size"]
    dsize = "§S" if bulk else (str(csize) if "cpa" in (pw, cr) else "16")
    width = spec["width"] if (bulk or "cpa" not in (pw, cr)) else min(spec["width"], csize)
    pr.dsize, pr.width = dsize, width
    inits, zeros, phases, arms = {}, {}, {}, {}
    need_bar = home in ("shared", "tmem")
    has_init = set()

    def mbar(c, name, ph=0):
        pr.shared[name] = f".shared .align 8 .b64 {name};"
        inits.setdefault(c, []).append(f"mbarrier.init.shared::cta.b64 [{name}], 1;")
        has_init.add(c)
        if ph:
            phases.setdefault(c, []).append((name, ph))

    def zero(c, name, size_tok):
        zeros.setdefault(c, []).append(f"§ZERO {name} {size_tok}")

    def waitloop(r, name, ph, sem=""):
        p = R(r).P()
        lb = f"L{r}{len(body[r])}{R(r).n['p']}"
        return [f"{lb}:", f"mbarrier.try_wait.parity{sem}.shared::cta.b64 {p}, [{name}], {ph % 2};", f"@!{p} bra {lb};"]

    def vec(r, width_, val):
        rv = R(r).R()
        mv = [f"mov.u32 {rv}, {val};"]
        if width_ == 4:
            return mv, "u32", rv
        if width_ == 8:
            return mv, "v2.u32", "{" + f"{rv}, {rv}" + "}"
        return mv, "v4.u32", "{" + ", ".join([rv] * 4) + "}"

    def gsem(sc=None):
        s = spec["generic_sem"]
        return f".relaxed.{sc or cover}" if s == ".relaxed" else s

    # ---------------- locations
    if home == "global":
        pr.glob("d", dsize)
    elif home == "shared":
        pr.shared["d"] = f".shared .align 128 .b8 d[{dsize}];"
        zero(spec["owner"], "d", dsize)
    if cr == "bstore":
        pr.glob("o", dsize)
        pr.finals.append(("o", "§OW", 0 if shape == "mp" else v))
        pr.values["o"] = [0, v]
    else:
        pr.glob("out", "4")
        pr.finals.append(("out", "0", 0 if shape == "mp" else v))
        pr.values["out"] = [0, v]
    shsp = spec["spell"]

    # ---------------- accesses
    def write_block(r, late_ok):
        """P's write of D (mp) or overwrite (war): (items, completion items for mp, uses_done)."""
        it, comp_mp = [], []
        if pw == "st":
            mv, t, ops = vec(r, width, v)
            if home == "global":
                op, sp = f"[{gp(r, 'd')}+§OX]", ".global"
            else:
                a, rem = sh(r, "d", spec["owner"])
                op, sp = f"[{a}+§OX]", (".shared::cluster" if rem else shsp)
            sem = gsem("cluster" if home == "shared" and pl == "cluster" else None)
            it += mv + [f"{pred[r]}st{sem}{sp}.{t} {op}, {ops};"]
        elif pw == "bstore":
            pr.shared["tp"] = ".shared .align 128 .b8 tp[§S];"
            zero(cta[r], "tp", "§S")
            mv, t, ops = vec(r, 16, v)
            it += mv + [f"st.shared.{t} [tp+§O16], {ops};",
                        pr.comp(r, "proxy:src", "the bulk store's source fence", [f"fence.proxy.async{spec['proxy_src']};"]),
                        "§PAD bstore",
                        f"cp.async.bulk.global.shared::cta.bulk_group [{gp(r, 'd')}], [tp], §S;",
                        "cp.async.bulk.commit_group;"]
            if shape == "mp":
                comp_mp.append(pr.comp(r, "complete:bstore", "wait_group 0 after the bulk store, before the signal",
                                       ["cp.async.bulk.wait_group 0;"], "move", anchor="aS"))
            else:
                it.append("cp.async.bulk.wait_group 0;")
        elif pw == "bload":
            pr.glob("g", "§S")
            mv, t, ops = vec(r, 16, v)
            done = shape == "mp" and spec["sigs"][0]["kind"] == "done"
            mb = "md" if done else "mp"
            if not done:
                mbar(cta[r], mb, spec["copy_phases"])
            da, _ = sh(r, "d", spec["owner"])
            ma, _ = sh(r, mb, spec["owner"] if done else cta[r])
            it += mv + [f"st.global.{t} [{gp(r, 'g')}+§O16], {ops};",
                        pr.comp(r, "proxy:gsrc", "the bulk load's global source fence", [f"fence.proxy.async{spec['proxy_gsrc']};"])]
            mb_owner = spec["owner"] if done else cta[r]
            if spec["arm"] == "issuer" and mb_owner == cta[r]:
                it.append(f"mbarrier.arrive.expect_tx.shared::cta.b64 %rd0, [{mb}], §S;")
            else:
                arms.setdefault(mb_owner, []).append(f"mbarrier.arrive.expect_tx.shared::cta.b64 %rd0, [{mb}], §S;")
            it += ["§PAD bload", f"cp.async.bulk.shared::cluster.global.mbarrier::complete_tx::bytes [{da}], [{gp(r, 'g')}], §S, [{ma}];"]
            if not done:
                w = waitloop(r, mb, spec["copy_phases"])
                if shape == "mp":
                    comp_mp.append(pr.comp(r, "complete:bload", "the issuer's wait on its bulk load before the signal", w, "move", anchor="aS"))
                else:
                    it += w
        elif pw == "cpa":
            pr.glob("g", str(csize))
            mv, t, ops = vec(r, width, v)
            it += mv + [f"st.global.{t} [{gp(r, 'g')}+§OX], {ops};"]
            q = ".cg" if csize == 16 and spec["v"] % 2 else ".ca"
            it.append(f"cp.async{q}.shared.global [d], [{gp(r, 'g')}], {csize};")
            done = shape == "mp" and spec["sigs"][0]["kind"] == "done"
            if done:
                pass  # the signal (sig_write) issues the noinc arrive on md
            elif spec["cpa_done"] == "group":
                it.append("cp.async.commit_group;")
                w = ["cp.async.wait_group 0;"]
                if shape == "mp":
                    comp_mp.append(pr.comp(r, "complete:cpa", "cp.async.wait_group 0 before the signal", w, "move", anchor="aS"))
                else:
                    it += w
            else:
                mbar(cta[r], "mq", spec["copy_phases"])
                it.append("cp.async.mbarrier.arrive.noinc.shared::cta.b64 [mq];")
                w = waitloop(r, "mq", spec["copy_phases"])
                if shape == "mp":
                    comp_mp.append(pr.comp(r, "complete:cpa", "the wait on the cp.async arrive before the signal", w, "move", anchor="aS"))
                else:
                    it += w
        elif pw == "tst":
            rt, rv = R(r).R(), R(r).R()
            it += [f"mov.u32 {rt}, 0;", f"mov.u32 {rv}, {v};", f"tcgen05.st.sync.aligned.32x32b.x1.b32 [{rt}], {{{rv}}};"]
            w = ["tcgen05.wait::st.sync.aligned;"]
            if shape == "mp":
                comp_mp.append(pr.comp(r, "complete:tst", "tcgen05.wait::st before the signal", w, "move", anchor="aS"))
                comp_mp.append(pr.comp(r, "tcfence:before", "tcgen05.fence::before_thread_sync before the signal",
                                       ["tcgen05.fence::before_thread_sync;"]))
            else:
                it += w
        return it, comp_mp

    def read_block(r):
        """C's read of D: (items up to the read, items after, comps between read and signal for war)."""
        pre, post, mid = [], [], []
        out_r = None
        if cr == "ld":
            out_r = R(r).R()
            if home == "global":
                op, sp = f"[{gp(r, 'd')}+§OW]", ".global"
            else:
                a, rem = sh(r, "d", spec["owner"])
                op, sp = f"[{a}+§OW]", (".shared::cluster" if rem else shsp)
            sem = gsem("cluster" if home == "shared" and pl == "cluster" else None)
            pre.append(f"ld{sem}{sp}.u32 {out_r}, {op};")
        elif cr == "bload":
            pr.shared["tc"] = ".shared .align 128 .b8 tc[§S];"
            zero(cta[r], "tc", "§S")
            mbar(cta[r], "mc", spec["copy_phases"])
            if spec["arm"] == "issuer":
                pre.append("mbarrier.arrive.expect_tx.shared::cta.b64 %rd0, [mc], §S;")
            else:
                arms.setdefault(cta[r], []).append("mbarrier.arrive.expect_tx.shared::cta.b64 %rd0, [mc], §S;")
            pre += ["§PAD bload", f"cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes [tc], [{gp(r, 'd')}], §S, [mc];"]
            w = waitloop(r, "mc", spec["copy_phases"])
            out_r = R(r).R()
            if shape == "mp":
                pre += [pr.comp(r, "complete:bload", "the wait on the bulk load's barrier before reading its tile", w, "move", anchor="aR"),
                        f"ld.shared.u32 {out_r}, [tc+§OW];", ("A", "aR")]
            else:
                mid.append(pr.comp(r, "complete:bload", "the wait on its bulk load before the signal", w, "move", anchor="aS"))
                post.append(f"ld.shared.u32 {out_r}, [tc+§OW];")
        elif cr == "cpa":
            pr.shared["tc"] = f".shared .align 16 .b8 tc[{csize}];"
            zero(cta[r], "tc", str(csize))
            q = ".cg" if csize == 16 and spec["v"] % 2 else ".ca"
            pre.append(f"cp.async{q}.shared.global [tc], [{gp(r, 'd')}+§OC], {csize};")
            if spec["cpa_done"] == "group":
                pre.append("cp.async.commit_group;")
                w = ["cp.async.wait_group 0;"]
            else:
                mbar(cta[r], "mc", spec["copy_phases"])
                pre.append("cp.async.mbarrier.arrive.noinc.shared::cta.b64 [mc];")
                w = waitloop(r, "mc", spec["copy_phases"])
            out_r = R(r).R()
            if shape == "mp":
                pre += [pr.comp(r, "complete:cpa", "the cp.async wait before reading its tile", w, "move", anchor="aR"),
                        f"ld.shared.u32 {out_r}, [tc+{csize - 4}];", ("A", "aR")]
            else:
                mid.append(pr.comp(r, "complete:cpa", "the cp.async wait before the signal", w, "move", anchor="aS"))
                post.append(f"ld.shared.u32 {out_r}, [tc+{csize - 4}];")
        elif cr == "bstore":
            pre += ["§PAD bstore", f"cp.async.bulk.global.shared::cta.bulk_group [{gp(r, 'o')}], [d], §S;", "cp.async.bulk.commit_group;"]
            if shape == "war":
                mid.append(pr.comp(r, "complete:bstore.read", "wait_group.read 0 before the signal",
                                   ["cp.async.bulk.wait_group.read 0;"], "move", anchor="aS"))
            post.append("cp.async.bulk.wait_group 0;")
        elif cr == "tld":
            rt = R(r).R(); out_r = R(r).R()
            pre += [f"mov.u32 {rt}, 0;", f"tcgen05.ld.sync.aligned.32x32b.x1.b32 {{{out_r}}}, [{rt}];"]
            if shape == "mp":
                pre.append("tcgen05.wait::ld.sync.aligned;")
            else:
                mid.append(pr.comp(r, "complete:tld", "tcgen05.wait::ld before the signal",
                                   ["tcgen05.wait::ld.sync.aligned;"], "move", anchor="aS"))
                mid.append(pr.comp(r, "tcfence:before", "tcgen05.fence::before_thread_sync before the signal",
                                   ["tcgen05.fence::before_thread_sync;"]))
        if out_r:
            post.append(f"{pred[r]}st.global.u32 [{gp(r, 'out')}], {out_r};")
        return pre, post, mid

    def proxy(r, side):
        return [pr.comp(r, "proxy:" + ("P" if side == "P" else "C"), f"fence.proxy.async{x['sp']} on {side}'s side",
                        [f"fence.proxy.async{x['sp']};"]) for x in spec["proxy"] if x["side"] == side]

    pr.ctx = dict(sh=sh, gp=gp, mbar=mbar, zero=zero, waitloop=waitloop, R=R, pred=pred, cta=cta, cover=cover)
    pr.addr, pr.body, pr.inits, pr.zeros, pr.phases, pr.arms, pr.has_init = addr, body, inits, zeros, phases, arms, has_init
    pr.need_bar = need_bar
    pr.write_block, pr.read_block, pr.proxyf = write_block, read_block, proxy
    return pr


def fence_line(kind, sc):
    if kind == "membar":
        return {"cta": "membar.cta;", "cluster": "membar.gl;", "gpu": "membar.gl;", "sys": "membar.sys;"}[sc]
    return f"{kind}.{sc};"


def assemble(spec):
    pr = build(spec)
    c = pr.ctx
    sh, gp, mbar, zero, waitloop, R, pred, cta, cover = (c[k] for k in ("sh", "gp", "mbar", "zero", "waitloop", "R", "pred", "cta", "cover"))
    roles, where, shape, pl = spec["roles"], spec["where"], spec["shape"], spec["placement"]
    body, addr = pr.body, pr.addr
    lw = iter(spec["lower"] * 3)

    def fence_comp(r, kind, sc, what):
        cv = SCOPES.index(cover if pl != "cta" else "cta")
        lower = [x for x in SCOPES[:SCOPES.index(sc)] if SCOPES.index(x) < cv] if kind != "membar" else \
            (["cta"] if sc != "cta" and cv > 0 else [])
        if lower and next(lw):
            return pr.comp(r, "fence", f"{what}: {kind} at {sc} lowered to {lower[-1]}", [fence_line(kind, sc)], "replace",
                           alt=[fence_line(kind, lower[-1])])
        return pr.comp(r, "fence", f"{what}: {kind} at {sc} dropped", [fence_line(kind, sc)])

    def flag_loc(k, s, r, waiter):
        name = f"f{k}"
        if s["space"] == "global":
            pr.glob(name, "4")
            return f"[{gp(r, name)}]", ".global"
        pr.shared[name] = f".shared .align 4 .u32 {name};"
        if r == waiter:
            zero(cta[waiter], name, "4")
        a, rem = sh(r, name, cta[waiter])
        return f"[{a}]", (".shared::cluster" if rem else ".shared")

    def sig_write(k, s, r):
        kind, waiter = s["kind"], s["to"]
        if kind == "flag":
            op, sp = flag_loc(k, s, r, waiter)
            sc = s["rel_scope"]
            if s["rel"] == "rel":
                return [pr.comp(r, "rel", f"flag f{k} written .release.{sc}", [f"st.release.{sc}{sp}.u32 {op}, 1;"], "replace",
                                alt=[f"st.relaxed.{sc}{sp}.u32 {op}, 1;"])]
            if s["rel"] == "red":
                return [pr.comp(r, "rel", f"flag f{k} red.release.{sc}", [f"red.release.{sc}{sp}.add.u32 {op}, 1;"], "replace",
                                alt=[f"red.relaxed.{sc}{sp}.add.u32 {op}, 1;"])]
            return [fence_comp(r, s["fence_rel"], s["fscope_rel"], f"fence before flag f{k}"), f"st.relaxed.{sc}{sp}.u32 {op}, 1;"]
        if kind == "mbar":
            name = f"m{k}"
            a, rem = sh(r, name, cta[waiter])
            sc = s["rel_scope"]
            ssp = ".shared::cluster" if rem else ".shared::cta"
            if s["rel"] == "rel":
                sem = "" if (s["default"] and sc == "cta") else f".release.{sc}"
                return [pr.comp(r, "rel", f"arrive on m{k} {sem or 'default'}", [f"{pred[r]}mbarrier.arrive{sem}{ssp}.b64 _, [{a}];"],
                                "replace", alt=[f"{pred[r]}mbarrier.arrive.relaxed.{sc}{ssp}.b64 _, [{a}];"])]
            return [fence_comp(r, s["fence_rel"], s["fscope_rel"], f"fence before arrive on m{k}"),
                    f"{pred[r]}mbarrier.arrive.relaxed.{sc}{ssp}.b64 _, [{a}];"]
        if kind == "bar":
            return [f"bar.sync {1 + k}, 64;"]
        if kind == "cbar":
            return [pr.comp(r, "rel:cbar", "barrier.cluster.arrive.release", ["barrier.cluster.arrive.release;"], "replace",
                            alt=["barrier.cluster.arrive.relaxed;"]), "barrier.cluster.wait;"]
        if kind == "done":
            if spec["pw"] == "cpa":
                return [pr.comp(r, "done:noinc", "cp.async.mbarrier.arrive.noinc as the signal",
                                ["cp.async.mbarrier.arrive.noinc.shared::cta.b64 [md];"], "replace",
                                alt=["mbarrier.arrive.shared::cta.b64 _, [md];"])]
            return []
        raise ValueError(kind)

    def sig_wait(k, s, r):
        kind = s["kind"]
        if kind == "flag":
            op, sp = flag_loc(k, s, r, r)
            sc = s["acq_scope"]
            rr, pp = R(r).R(), R(r).P()
            lb = f"F{r}{k}"
            loop = lambda sem: [f"{lb}:", f"ld{sem}{sp}.u32 {rr}, {op};", f"setp.eq.u32 {pp}, {rr}, 0;", f"@{pp} bra {lb};"]
            if s["acq"] == "acq":
                return [pr.comp(r, "acq", f"spin on f{k} .acquire.{sc}", loop(f".acquire.{sc}"), "replace", alt=loop(f".relaxed.{sc}"))]
            return loop(f".relaxed.{sc}") + [fence_comp(r, s["fence_acq"], s["fscope_acq"], f"fence after spin on f{k}")]
        if kind == "mbar":
            name = f"m{k}"
            mbar(cta[r], name, s["phases"])
            sc = s["acq_scope"]
            if s["acq"] == "acq":
                sem = "" if (s["default"] and sc == "cta") else f".acquire.{sc}"
                return [pr.comp(r, "acq", f"wait on m{k} {sem or 'default'}", waitloop(r, name, s["phases"], sem), "replace",
                                alt=waitloop(r, name, s["phases"], f".relaxed.{sc}"))]
            return waitloop(r, name, s["phases"], f".relaxed.{sc}") + \
                [fence_comp(r, s["fence_acq"], s["fscope_acq"], f"fence after wait on m{k}")]
        if kind == "bar":
            return [f"bar.sync {1 + k}, 64;"]
        if kind == "cbar":
            return ["barrier.cluster.arrive;", "barrier.cluster.wait;"]
        if kind == "done":
            mbar(cta[r], "md", spec["copy_phases"])
            what = "complete:bload" if spec["pw"] == "bload" else "complete:cpa"
            return [pr.comp(r, what, "the consumer's wait on the copy's barrier before its read",
                            waitloop(r, "md", spec["copy_phases"]), "move", anchor="aR")]
        raise ValueError(kind)

    sigs = spec["sigs"]
    order = spec["order"]
    for k, s in enumerate(sigs):
        pass
    # bodies, in signalling order
    for i, r in enumerate(order):
        b = body[r]
        if i > 0:
            b += sig_wait(i - 1, sigs[i - 1], r)
        if r == "R":
            if spec["relay_fence"]:
                b.append(fence_comp(r, spec["relay_fk"], spec["relay_fs"], "the relay's fence"))
            b += sig_write(i, sigs[i], r)
            continue
        if r == "P":
            if shape == "war":
                if spec["pw"] == "tst":
                    b.append(pr.comp(r, "tcfence:after", "tcgen05.fence::after_thread_sync after the wait",
                                     ["tcgen05.fence::after_thread_sync;"]))
                b += pr.proxyf(r, "P")
            wb, comp_mp = pr.write_block(r, True)
            if shape == "mp":
                blk = wb + comp_mp + pr.proxyf(r, "P")
                if sigs[0]["kind"] != "done":
                    b.append(pr.comp(r, "late", "calibration: P's write moved after its signal", blk, "move", anchor="aS"))
                else:
                    b += blk
                b += sig_write(0, sigs[0], r) + [("A", "aS")]
            else:
                b += wb
            if spec["pw"] == "cpa":
                b.append("cp.async.wait_all;")
        if r == "C":
            pre, post, mid = pr.read_block(r)
            if shape == "mp":
                if spec["cr"] == "tld":
                    b.append(pr.comp(r, "tcfence:after", "tcgen05.fence::after_thread_sync after the wait",
                                     ["tcgen05.fence::after_thread_sync;"]))
                b += pr.proxyf(r, "C") + pre
                if ("A", "aR") not in pre:
                    b.append(("A", "aR"))
                b += post
            else:
                blk = pre + mid + pr.proxyf(r, "C")
                b.append(pr.comp(r, "late", "calibration: C's read moved after its signal", blk, "move", anchor="aS"))
                b += sig_write(0, sigs[0], r) + [("A", "aS")] + post
    pr.sigs_done = True
    return finish(pr)


def finish(pr):
    """Setup (per CTA, by its first role), the Tensor Memory allocation and its teardown, the setup barrier, the tail."""
    spec = pr.spec
    roles, where, pl, shape = spec["roles"], spec["where"], spec["placement"], spec["shape"]
    cta = {r: where[r][0] for r in roles}
    tm = spec["home"] == "tmem"
    alloc = [r for r in roles if tm and where[r][1] == 0]
    first_order = alloc + [r for r in ("P", "R", "C") if r in roles and r not in alloc]
    firsts = {}
    for r in first_order:
        firsts.setdefault(cta[r], r)
    setup = {r: [] for r in roles}
    tail = {r: [] for r in roles}
    for c_, r in firsts.items():
        L = setup[r]
        L += pr.inits.get(c_, [])
        zs = pr.zeros.get(c_, [])
        L += zs
        if any(z.split()[1] in ("d", "tp", "tc") for z in zs):
            L.append("fence.proxy.async.shared::cta;")
        for name, ph in pr.phases.get(c_, []):
            for j in range(ph):
                lb = f"S{name}{j}"
                L += [f"mbarrier.arrive.shared::cta.b64 _, [{name}];", f"{lb}:",
                      f"mbarrier.try_wait.parity.shared::cta.b64 %p13, [{name}], {j % 2};", f"@!%p13 bra {lb};"]
        L += pr.arms.get(c_, [])
        if c_ in pr.has_init and (pl == "cluster" or "bload" in (spec["pw"], spec["cr"])):
            L.append("fence.mbarrier_init.release.cluster;")
    for r in roles:
        if pr.whole[r]:
            pr.addr[r][0:0] = ["mov.u32 %r29, %tid.x;", "and.b32 %r29, %r29, 31;", "setp.eq.u32 %p15, %r29, 0;"]
            # a whole warp's single-thread setup steps run in lane 0
            setup[r] = [("@%p15 " + l) if l.startswith(("mbarrier.init", "mbarrier.arrive", "st.shared")) else l for l in setup[r]]
    if alloc:
        pr.shared["ta"] = ".shared .align 4 .b32 ta;"
        X = alloc[0]
        Y = [r for r in roles if r != X and where[r][1] == 128][0]
        setup[X] += ["tcgen05.alloc.cta_group::1.sync.aligned.shared::cta.b32 [ta], 512;", "tcgen05.fence::after_thread_sync;",
                     "mov.u32 %r28, 0;", "tcgen05.st.sync.aligned.32x32b.x1.b32 [%r28], {%r28};", "tcgen05.wait::st.sync.aligned;",
                     "tcgen05.fence::before_thread_sync;"]
        pr.glob("fin", "4")
        rf = pr.ctx["gp"](Y, "fin")
        tail[Y] += ["tcgen05.fence::before_thread_sync;", f"st.release.cta.global.u32 [{rf}], 1;"]
        rx = pr.ctx["gp"](X, "fin")
        tail[X] += ["FIN:", f"ld.acquire.cta.global.u32 %r29, [{rx}];", "setp.eq.u32 %p14, %r29, 0;", "@%p14 bra FIN;",
                    "tcgen05.fence::after_thread_sync;", "mov.u32 %r28, 0;",
                    "tcgen05.dealloc.cta_group::1.sync.aligned.b32 %r28, 512;",
                    "tcgen05.relinquish_alloc_permit.cta_group::1.sync.aligned;"]
    barrier = []
    if pl == "cta":
        nw = len(roles)
        barrier = [f"bar.sync 0, {32 * nw};"]
    elif pl == "cluster":
        barrier = ["barrier.cluster.arrive;", "barrier.cluster.wait;"]
        for r in roles:
            tail[r] += ["barrier.cluster.arrive;", "barrier.cluster.wait;"]
    for r in roles:
        setup[r] += barrier
        if tm and where[r][1] in (0, 128):
            setup[r].append("tcgen05.fence::after_thread_sync;")
    pr.setup, pr.tail = setup, tail
    return pr


# ---------------------------------------------------------------- the two texts (model, run) of one weakening
def expand(lines, spec, pr, mode, ri):
    S = spec["Sm"] if mode == "model" else spec["Sr"]
    ds = S if pr.dsize == "§S" else int(pr.dsize)
    toks = {"§OW": ds - 4, "§O16": S - 16, "§OX": ds - pr.width, "§OC": ds - spec["cpa_size"], "§S": S}
    out = []
    pad_load = False
    for l in lines:
        if l.startswith("§ZERO"):
            _, name, sz = l.split()
            n = S if sz == "§S" else int(sz)
            if not any(x.startswith("mov.u32 %r28, 0;") for x in out):
                out.append("mov.u32 %r28, 0;")
            offs = range(0, n, 16) if mode == "model" else [max(0, n - 16)]
            for o in offs:
                if n - o >= 16:
                    out.append(f"st.shared.v4.u32 [{name}+{o}], {{%r28, %r28, %r28, %r28}};")
                else:
                    out += [f"st.shared.u32 [{name}+{o + j}], %r28;" for j in range(0, n - o, 4)]
            continue
        if l.startswith("§PAD"):
            kind = l.split()[1]
            if mode == "run" and spec["pad"]:
                k = spec["pad"] // 8192
                out.append("mov.u64 %hd14, hpadg;")
                if kind == "bstore":
                    out += ["cp.async.bulk.global.shared::cta.bulk_group [%hd14], [hpad], 8192;"] * k + ["cp.async.bulk.commit_group;"]
                else:
                    out.append(f"mbarrier.arrive.expect_tx.shared::cta.b64 %hd15, [hpadm{ri}], {spec['pad']};")
                    out += [f"cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes [hpad], [%hd14], 8192, [hpadm{ri}];"] * k
                    pad_load = True
            continue
        for t, val in toks.items():
            l = l.replace(t, str(val))
        out.append(l)
    if pad_load:
        out += [f"HPADW{ri}:", f"mbarrier.try_wait.parity.shared::cta.b64 %hp7, [hpadm{ri}], 0;", f"@!%hp7 bra HPADW{ri};"]
    return out, pad_load


def render(spec, pr, wk, mode):
    roles = spec["roles"]
    th = []
    for ri, r in enumerate(roles):
        b = render_items(pr.body[r], wk)
        lines = pr.addr[r] + pr.setup[r] + b + pr.tail[r]
        ex, pad_load = expand(lines, spec, pr, mode, ri)
        if mode == "run" and pr.whole[r]:
            ex = [y for l in ex for y in ((["bar.warp.sync -1;", l]) if ".sync.aligned" in l else [l])]
        # the setup barrier's last line (harness v2 spins after it)
        sx = expand(pr.addr[r] + pr.setup[r], spec, pr, mode, ri)[0]
        if mode == "run" and pr.whole[r]:
            sx = [y for l in sx for y in ((["bar.warp.sync -1;", l]) if ".sync.aligned" in l else [l])]
        nset = len(sx)
        th.append({"role": r, "cta": spec["where"][r][0], "tid": spec["where"][r][1], "whole": pr.whole[r],
                   "body": ex, "setup_end": nset - 1 if pr.setup[r] else None, "pad_load": pad_load})
    S = spec["Sm"] if mode == "model" else spec["Sr"]
    ds = S if pr.dsize == "§S" else int(pr.dsize)
    sizes = {n: (S if t == "§S" else int(t)) for n, t in pr.globals.items()}
    finals = [{"name": n, "off": (ds - 4 if o == "§OW" else int(o)), "want": w} for n, o, w in pr.finals]
    shared = [d.replace("§S", str(S)) for d in pr.shared.values()]
    pl = spec["placement"]
    n = len(roles)
    if pl == "cta":
        block = 32 * (max(t["tid"] for t in th) // 32 + 1)
        grid, cluster = 1, 1
    else:
        block, grid, cluster = 1, n, (n if pl == "cluster" else 1)
    return {"placement": pl, "grid": grid, "block": block, "cluster": cluster, "threads": th, "globals": sizes,
            "shared": shared, "finals": finals, "values": pr.values, "pad": spec["pad"] if mode == "run" else 0}


def describe(spec):
    sg = ",".join(s["kind"] + (f"[{s.get('space', '')}{s.get('rel', '')}/{s.get('acq', '')}]" if s["kind"] in ("flag", "mbar") else "")
                  for s in spec["sigs"])
    return (f"{spec['placement']} {spec['shape']} D={spec['home']} P:{spec['pw']} C:{spec['cr']} "
            f"{'relay ' if spec['n'] == 3 else ''}signals {sg} proxy {[x['side'] + x['sp'] for x in spec['proxy']]}")


def litmus_text(name, spec, r, edge, twin_of):
    L = [f"name {name}: generated hand-off {describe(spec)}" +
         (f"; twin of {twin_of} with {edge[1]} weakened on {edge[2]} ({edge[3]})" if edge else "")]
    L.append("records ours (generated, seed and distribution in hardware/tests/triblind/gen2.py; verdict recorded before any GPU run)")
    L.append("status generated; no hardware run before its verdict")
    L.append("note Generated by hardware/tests/triblind/gen2.py; the outcome is the stale (mp) or overwritten (war) value of D.")
    L.append("expect unseen")
    if r["grid"] > 1:
        L.append(f"grid {r['grid']}")
    if r["cluster"] > 1:
        L.append(f"cluster {r['cluster']}")
    if r["block"] > 1:
        L.append(f"block {r['block']}")
    for g, sz in r["globals"].items():
        L.append(f"decl .global .align 4 .u32 {g};" if sz == 4 else f"decl .global .align 128 .b8 {g}[{sz}];")
    for s in r["shared"]:
        L.append(f"local {s}")
    for t in r["threads"]:
        L.append(f"thread {t['cta']} {t['tid']}")
        L += ["  " + b for b in t["body"]]
    for f in r["finals"]:
        L.append(f"final {f['name']}{'+' + str(f['off']) if f['off'] else ''} = {f['want']}")
    return "\n".join(L) + "\n"


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", type=int, required=True)
    ap.add_argument("--count", type=int, required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--prefix", default="c")
    ap.add_argument("--floor", type=int, default=0)
    a = ap.parse_args()
    rng = random.Random(a.seed)
    os.makedirs(os.path.join(a.out, "progs"), exist_ok=True)
    index = []
    kinds = collections.Counter()   # edge kind -> programs with a twin of that kind
    idx = 0
    # the stopping rule: at least --count programs, then on until every edge kind drawn so far has --floor programs
    # (no program is dropped; the draw only goes on), at most 3 x --count
    while idx < a.count or (min(kinds.values()) < a.floor and idx < 3 * a.count):
        spec = gen_spec(rng, idx)
        pr = assemble(spec)
        name = f"{a.prefix}{idx:04d}"
        edges = [e for e in pr.edges if e[1] != "late"]
        late = [e for e in pr.edges if e[1] == "late"]
        entry = {"name": name, "desc": describe(spec), "placement": spec["placement"], "shape": spec["shape"],
                 "home": spec["home"], "pw": spec["pw"], "cr": spec["cr"], "n": spec["n"],
                 "signals": [s["kind"] for s in spec["sigs"]], "Sm": spec["Sm"], "Sr": spec["Sr"], "pad": spec["pad"],
                 "edges": [list(e[1:]) for e in edges], "twins": [], "late": None}
        progs = [(name, None, None)]
        for j, e in enumerate(edges):
            progs.append((f"{name}t{j}", e, name))
            entry["twins"].append({"name": f"{name}t{j}", "kind": e[1], "role": e[2], "desc": e[3]})
        for e in late:
            progs.append((f"{name}L", e, name))
            entry["late"] = f"{name}L"
        for nm, e, of in progs:
            wk = e[0] if e else None
            rm = render(spec, pr, wk, "model")
            rr = render(spec, pr, wk, "run")
            with open(os.path.join(a.out, "progs", nm + ".litmus"), "w") as f:
                f.write(litmus_text(nm, spec, rm, e, of))
            with open(os.path.join(a.out, "progs", nm + ".json"), "w") as f:
                json.dump(dict(rr, name=nm), f, indent=1)
        entry["pad"] = spec["pad"] if any("hpad" in l for t in render(spec, pr, None, "run")["threads"] for l in t["body"]) else 0
        kinds.update({t["kind"] for t in entry["twins"]})
        index.append(entry)
        idx += 1
    with open(os.path.join(a.out, "index.json"), "w") as f:
        json.dump(index, f, indent=1)
    with open(os.path.join(a.out, "distribution.json"), "w") as f:
        json.dump({"seed": a.seed, "count": a.count, "floor": a.floor, "drawn": idx, "programs per edge kind": dict(sorted(kinds.items())),
                   "DIST": {k: ({str(kk): vv for kk, vv in v.items()} if isinstance(v, dict) else v)
                            for k, v in DIST.items()}}, f, indent=1)


if __name__ == "__main__":
    main()
