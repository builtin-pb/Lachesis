#!/usr/bin/env python3
"""TRIFUZZ2's generator: random programs around Tensor Memory, `tcgen05.mma` and its commit, the allocator, bulk copies,
proxy fences and remote arrives, in TRIFUZZ1's harness (README.md).

usage: gentc.py --seed S --count N --out DIR [--classes a,b,...]

Writes what gen.py writes (DIR/progs/<name>.litmus without outcome lines, DIR/progs/<name>.json for export.py,
DIR/index.json, DIR/distribution.json), with one program per drawn spec and one *twin* per optional ordering
component (`edges`): the same text with that component dropped or replaced, a calibration of whether the harness can
show what the component prevents.

Every thread is a whole warp (`whole`, export.py): the litmus file lists lane 0, which stands for its warp, and guards
single-thread steps (mbarrier init and arrives, shared and global stores, MMA, commit, copies) with `@%p15` (lane 0);
warp-wide steps (`tcgen05.alloc`/`dealloc`/`relinquish_alloc_permit`/`ld`/`st`/`wait`, `bar.sync`) run on every lane.
Tensor Memory is read and written only by warps 0 and 4 (lanes 0-31) and only at lane 0's row in the model. A thread's
observations are stores of its registers to its own global words `o<k>` (`final` lines); `want` is the value PTX's
text gives the original program (the twins share it, as the outcome whose absence they calibrate).

Classes (`DIST["class"]`):
- `tst`: a value handed between warps 0 and 4 through one Tensor Memory cell (`tcgen05.st`, `wait::st`,
  before-fence, a signal, after-fence, `tcgen05.ld`), forward (mp) or back (war: the reader's load before the writer's
  later store).
- `mma`: `tcgen05.mma` (kind::f16, M 64, N 8, K 16, 128-byte zero-stride tiles), committed to an mbarrier, D read by
  `tcgen05.ld` in the issuer's warp (PTX's pattern 2) or another (pattern 4), directly or through a relay thread.
- `mmawar`: a `tcgen05.ld` of D, then its wait, before-fence and signal, then another warp's MMA overwriting D
  (pattern 4's example 1).
- `opnd`: an MMA's shared operand A handed in by generic stores and `fence.proxy.async`, or by a bulk copy completing
  on an mbarrier (mp), or handed back to a refill after the MMA's commit (war: GEMM's empty barrier).
- `alloc`: the allocator: two warps' grants, a grant handed to another warp and freed after a synchronization
  (Table 56's shape in one CTA), a thread's own accesses before its free, and `cta_group::2` in a cluster of two.
- `bulk`: `cp.async.bulk` loads with `complete_tx` (own CTA, or a peer's shared memory and barrier) and bulk stores
  after generic writes and `fence.proxy.async`, read by another warp or CTA.
- `tma`: a 2D `cp.async.bulk.tensor` tile through a tensor map into shared memory on an mbarrier, read after the
  wait, or overwriting a word read before the hand-back (with `fence.proxy.async` as an edge); `opnd` also takes A by one.
- `remote`: a cluster peer's store to shared memory, then a remote arrive (`.release` or `.relaxed`, `.cta` or
  `.cluster`), the owner's wait (`.acquire` or `.relaxed`, `.cta` or `.cluster`), its load; or the hand-back.
- `stasync`: `st.async`'s weak `.shared::cluster` form completing on the destination CTA's barrier (`complete_tx`):
  mp, the destination's wait (`.relaxed.cluster`, `.acquire.cluster` or `.cta`, default) and optionally
  `fence.acquire.sync_restrict::shared::cluster.cluster`, then its load, the issuer's own shared or global store before
  behind `fence.release.sync_restrict::shared::cta.cluster` or not (T1680's rows); reuse (FlashInfer's persistent
  softmax), a load of CTA 0's word (by the issuer, or by another warp then `bar.sync`), CTA 0's `st.async` to CTA 1,
  whose wait precedes its own `st.async` into the loaded word. Programs and rounds before this class
  (f55e3c7633) drew without it.
"""
import argparse, json, os, random

DIST = {
    "class": {"tst": 0.12, "mma": 0.16, "mmawar": 0.10, "opnd": 0.16, "alloc": 0.13, "bulk": 0.10, "tma": 0.11, "remote": 0.12, "stasync": 0.12},
    "tst_shape": {"mp": 0.6, "war": 0.4},
    "signal": {"bar": 0.3, "mbar": 0.45, "flag": 0.25},
    "arrive_sem": {"": 0.3, ".release.cta": 0.4, ".relaxed.cta": 0.3},     # mbarrier arrive in one CTA
    "wait_sem": {"": 0.3, ".acquire.cta": 0.4, ".relaxed.cta": 0.3},
    "mma_reader": {"same": 0.3, "other": 0.5, "relay": 0.2},
    "mma_count": {1: 0.7, 2: 0.3},
    "opnd_shape": {"generic": 0.3, "bulk": 0.25, "tma": 0.15, "war_generic": 0.15, "war_bulk": 0.15},
    "tma_shape": {"load": 0.6, "war": 0.4},
    "tma_rows": {1: 0.3, 2: 0.4, 4: 0.3},
    "alloc_shape": {"two": 0.25, "handoff": 0.35, "own": 0.15, "pair": 0.25},
    "alloc_cols": {32: 0.4, 64: 0.25, 128: 0.2, 256: 0.15},
    "bulk_shape": {"load": 0.4, "store": 0.35, "peer_load": 0.25},
    "bulk_bytes": {16: 0.4, 64: 0.3, 128: 0.3},
    "remote_shape": {"mp": 0.6, "war": 0.4},
    "remote_arrive": {".release.cluster": 0.35, ".release.cta": 0.25, ".relaxed.cluster": 0.25, "": 0.15},
    "remote_wait": {".acquire.cluster": 0.4, ".acquire.cta": 0.3, ".relaxed.cluster": 0.15, "": 0.15},
    "remote_data": {"dsmem": 0.6, "global": 0.4},
    "stasync_shape": {"mp": 0.5, "reuse": 0.5},
    "stasync_wait": {".relaxed.cluster": 0.5, ".acquire.cluster": 0.3, ".acquire.cta": 0.1, "": 0.1},
    "stasync_racq": {".relaxed.cluster": 0.8, ".acquire.cluster": 0.2, ".acquire.cta": 0.2, "": 0.2},   # the restricted acquire after the wait
    "stasync_op": {"": 0.5, ".weak": 0.5},
    "stasync_prefix": {"none": 0.4, "srr": 0.35, "sg": 0.25},     # mp: the issuer's own store before (T1680's rows)
    "stasync_loader_other": 0.6,   # reuse: another warp loads, then bar.sync with the issuer (FlashInfer's shape)
    "fence_on_relaxed": 0.6,       # a relaxed arrive or wait gets a thread fence beside it (an edge)
    "relinquish_early": 0.3,
}

OLD_D = 0x3F800000           # f32 1.0, D's cell before the MMA (tcgen05.st)
ONE2 = 0x3C003C00            # two f16 1.0
TWO2 = 0x40004000            # two f16 2.0
D16, D32 = 0x41800000, 0x42000000   # f32 16.0 (A = B = 1.0, K = 16), 32.0
IDESC = 0x04020010           # kind::f16, D f32, f16 A and B, N 8, M 64
LANE0 = ["mov.u32 %r31, %tid.x;", "and.b32 %r31, %r31, 31;", "setp.eq.u32 %p15, %r31, 0;"]


def pick(rng, d):
    ks = list(d)
    return rng.choices(ks, weights=[d[k] for k in ks], k=1)[0]


class E:
    """An optional component: `orig` in the program, `twin` in its twin `eid`."""
    def __init__(self, eid, orig, twin=()):
        self.eid, self.orig, self.twin = eid, list(orig), list(twin)


class Prog:
    def __init__(self, cls, placement="cta", nctas=1):
        self.cls, self.pl, self.nctas = cls, placement, nctas
        self.roles = {}          # key -> {"cta", "warp", "items"}
        self.order = []
        self.shared = {}         # name -> declaration
        self.consts = {}         # name -> declaration (module scope, initialized, read-only)
        self.tmaps = []          # tensor maps: {"param", "global", "type", "dims", "strides", "box"}
        self.globals = []        # per-instance words other than outs (bulk store destinations)
        self.outs = []           # (name, want, values)
        self.edges = []          # (eid, kind, role, desc)
        self.desc = []
        self.labels = 0
        self.barids = 0          # named barriers 3, 4, ... for signals (0 setup, 2 teardown)

    def role(self, key, cta, warp):
        self.roles[key] = {"cta": cta, "warp": warp, "items": list(LANE0)}
        self.order.append(key)

    def emit(self, key, *lines):
        self.roles[key]["items"] += list(lines)

    def edge(self, key, kind, desc, orig, twin=(), eid=None):
        """An ordering component of role `key`; reusing `eid` places a second part of the same component (a move)."""
        if eid is None:
            eid = f"t{len(self.edges)}"
            self.edges.append((eid, kind, key, desc))
        self.roles[key]["items"].append(E(eid, orig, twin))
        return eid

    def label(self, stem):
        self.labels += 1
        return f"{stem}{self.labels}"

    def out(self, key, reg, want, values):
        name = f"o{len(self.outs)}"
        self.outs.append((name, want, sorted(set(values))))
        self.emit(key, f"mov.u64 %rd20, {name};", f"@%p15 st.global.u32 [%rd20], {reg};")

    def body(self, key, variant):
        out = []
        for it in self.roles[key]["items"]:
            if isinstance(it, E):
                out += it.twin if it.eid == variant else it.orig
            else:
                out.append(it)
        return out


# ---------------------------------------------------------------- shared pieces
def mbar(P, name, count=1):
    P.shared[name] = f".shared .align 8 .b64 {name};"
    return f"@%p15 mbarrier.init.shared::cta.b64 [{name}], {count};"


def wait_loop(P, bar, sem="", parity=0, pred="%p1", addr=None, space="shared::cta"):
    L = P.label("W")
    return [f"{L}:", f"mbarrier.try_wait.parity{sem}.{space}.b64 {pred}, [{addr or bar}], {parity};", f"@!{pred} bra {L};"]


def tile(P, name, word, nbytes=128):
    P.shared[name] = f".shared .align 128 .b8 {name}[{nbytes}];"
    return [f"mov.u32 %r10, {word:#x};"] + [f"@%p15 st.shared.v4.u32 [{name}+{o}], {{%r10, %r10, %r10, %r10}};" if o else
                                            f"@%p15 st.shared.v4.u32 [{name}], {{%r10, %r10, %r10, %r10}};" for o in range(0, nbytes, 16)]


def descs():
    return ["mov.u32 %r28, ta_a;", "shr.u32 %r28, %r28, 4;", "cvt.u64.u32 %rd1, %r28;", "or.b64 %rd1, %rd1, 0x400000000000;",
            "mov.u32 %r29, ta_b;", "shr.u32 %r29, %r29, 4;", "cvt.u64.u32 %rd2, %r29;", "or.b64 %rd2, %rd2, 0x400000000000;",
            f"mov.b32 %r1, {IDESC:#010x};"]


def mma(accumulate):
    return [f"setp.ne.u32 %p0, {1 if accumulate else 0}, 0;", "@%p15 tcgen05.mma.cta_group::1.kind::f16 [%r0], %rd1, %rd2, %r1, %p0;"]


def commit(bar):
    return [f"@%p15 tcgen05.commit.cta_group::1.mbarrier::arrive::one.shared::cluster.b64 [{bar}];"]


def tmem_setup(P, alloc_key, users, init_old=None, cols=512):
    """The allocation by `alloc_key`'s warp at setup, its address read by every Tensor Memory user after the setup barrier."""
    P.shared["ta"] = ".shared .align 4 .b32 ta;"
    s = [f"tcgen05.alloc.cta_group::1.sync.aligned.shared::cta.b32 [ta], {cols};", "tcgen05.fence::after_thread_sync;",
         "ld.shared.u32 %r0, [ta];"]
    if init_old is not None:
        s += [f"mov.u32 %r2, {init_old:#x};", "tcgen05.st.sync.aligned.32x32b.x1.b32 [%r0], {%r2};", "tcgen05.wait::st.sync.aligned;"]
    s.append("tcgen05.fence::before_thread_sync;")
    return s


def setup_barrier(P, keys):
    n = 32 * len(keys)
    for k in keys:
        P.emit(k, f"bar.sync 0, {n};")


def after_setup(P, key):
    P.emit(key, "tcgen05.fence::after_thread_sync;", "ld.shared.u32 %r0, [ta];")


def teardown(P, alloc_key, keys, drains=(), cols=512, relinquished=False):
    n = 32 * len(keys)
    for k in keys:
        P.emit(k, "tcgen05.fence::before_thread_sync;", f"bar.sync 2, {n};")
    for b in drains:
        P.emit(alloc_key, *wait_loop(P, b, pred="%p14"))
    P.emit(alloc_key, "tcgen05.fence::after_thread_sync;", f"tcgen05.dealloc.cta_group::1.sync.aligned.b32 %r0, {cols};")
    if not relinquished:
        P.emit(alloc_key, "tcgen05.relinquish_alloc_permit.cta_group::1.sync.aligned;")


def signal(P, rng, kind, frm, to, tag):
    """A one-way signal from `frm` to `to` (both whole warps of one CTA), with its release and acquire as edges where
    they can be weakened. Returns (signaller lines are emitted, waiter lines are emitted)."""
    if kind == "bar":
        P.barids += 1
        i = 2 + P.barids
        P.emit(frm, f"bar.arrive {i}, 64;")
        P.emit(to, f"bar.sync {i}, 64;")
        P.desc.append(f"{tag}: bar.arrive/bar.sync {i}")
        return
    if kind == "mbar":
        b = f"s{tag}"
        P.roles[P.order[0]]["items"].insert(len(LANE0), mbar(P, b))
        a, w = pick(rng, DIST["arrive_sem"]), pick(rng, DIST["wait_sem"])
        if a == ".relaxed.cta" and rng.random() < DIST["fence_on_relaxed"]:
            P.edge(frm, "rel-fence", f"{tag}: fence.acq_rel.cta before the relaxed arrive", ["fence.acq_rel.cta;"])
        if a in ("", ".release.cta"):
            P.edge(frm, "release", f"{tag}: the arrive's release", [f"@%p15 mbarrier.arrive{a}.shared::cta.b64 _, [{b}];"],
                   [f"@%p15 mbarrier.arrive.relaxed.cta.shared::cta.b64 _, [{b}];"])
        else:
            P.emit(frm, f"@%p15 mbarrier.arrive{a}.shared::cta.b64 _, [{b}];")
        if w in ("", ".acquire.cta"):
            P.edge(to, "acquire", f"{tag}: the wait's acquire", wait_loop(P, b, w), wait_loop(P, b, ".relaxed.cta"))
        else:
            P.emit(to, *wait_loop(P, b, w))
            if rng.random() < DIST["fence_on_relaxed"]:
                P.edge(to, "acq-fence", f"{tag}: fence.acq_rel.cta after the relaxed wait", ["fence.acq_rel.cta;"])
        P.desc.append(f"{tag}: mbarrier arrive{a or ' (default)'} / wait{w or ' (default)'}")
        return
    f = f"f{tag}"
    P.shared[f] = f".shared .align 4 .u32 {f};"
    P.roles[P.order[0]]["items"].insert(len(LANE0), f"@%p15 st.shared.u32 [{f}], 0;")
    P.edge(frm, "release", f"{tag}: st.release.cta", [f"mov.u32 %r3, 1;", f"@%p15 st.release.cta.shared::cta.u32 [{f}], %r3;"],
           [f"mov.u32 %r3, 1;", f"@%p15 st.relaxed.cta.shared::cta.u32 [{f}], %r3;"])
    L = P.label("F")
    P.edge(to, "acquire", f"{tag}: ld.acquire.cta spin",
           [f"{L}:", f"ld.acquire.cta.shared::cta.u32 %r4, [{f}];", "setp.eq.u32 %p2, %r4, 0;", f"@%p2 bra {L};"],
           [f"{L}:", f"ld.relaxed.cta.shared::cta.u32 %r4, [{f}];", "setp.eq.u32 %p2, %r4, 0;", f"@%p2 bra {L};"])
    P.desc.append(f"{tag}: shared flag release/acquire")


# ---------------------------------------------------------------- classes
def gen_tst(rng):
    P = Prog("tst")
    shape = pick(rng, DIST["tst_shape"])
    w_, r_ = ("A", "B") if rng.random() < 0.5 else ("B", "A")   # which warp writes
    P.role("A", 0, 0)
    P.role("B", 0, 4)
    col = rng.choice([0, 1, 3, 7])
    old, new = 0x1111 + 16 * rng.randrange(8), 0x2222 + 16 * rng.randrange(8)
    P.emit("A", *tmem_setup(P, "A", ["A", "B"], init_old=None))
    # the cell's old value, stored by the allocating warp in setup
    P.emit("A", f"add.u32 %r5, %r0, {col};", f"mov.u32 %r2, {old:#x};", "tcgen05.fence::after_thread_sync;",
           "tcgen05.st.sync.aligned.32x32b.x1.b32 [%r5], {%r2};", "tcgen05.wait::st.sync.aligned;", "tcgen05.fence::before_thread_sync;")
    setup_barrier(P, ["A", "B"])
    after_setup(P, "B")
    P.emit("A", "tcgen05.fence::after_thread_sync;")
    for k in ("A", "B"):
        P.emit(k, f"add.u32 %r5, %r0, {col};")
    sig = pick(rng, DIST["signal"])
    if shape == "mp":
        P.emit(w_, f"mov.u32 %r6, {new:#x};", "tcgen05.st.sync.aligned.32x32b.x1.b32 [%r5], {%r6};")
        eid = P.edge(w_, "wait::st", "the writer's tcgen05.wait::st before its signal", ["tcgen05.wait::st.sync.aligned;"])
        P.edge(w_, "before", "the writer's tcgen05.fence::before_thread_sync", ["tcgen05.fence::before_thread_sync;"])
        signal(P, rng, sig, w_, r_, "x")
        P.edge(w_, "wait::st", "", [], ["tcgen05.wait::st.sync.aligned;"], eid=eid)
        P.edge(r_, "after", "the reader's tcgen05.fence::after_thread_sync", ["tcgen05.fence::after_thread_sync;"])
        P.emit(r_, "tcgen05.ld.sync.aligned.32x32b.x1.b32 {%r7}, [%r5];", "tcgen05.wait::ld.sync.aligned;")
        P.out(r_, "%r7", new, [old, new])
    else:
        P.emit(r_, "tcgen05.ld.sync.aligned.32x32b.x1.b32 {%r7}, [%r5];")
        eid = P.edge(r_, "wait::ld", "the reader's tcgen05.wait::ld before its signal", ["tcgen05.wait::ld.sync.aligned;"])
        P.edge(r_, "before", "the reader's tcgen05.fence::before_thread_sync", ["tcgen05.fence::before_thread_sync;"])
        signal(P, rng, sig, r_, w_, "x")
        P.edge(r_, "wait::ld", "", [], ["tcgen05.wait::ld.sync.aligned;"], eid=eid)
        P.out(r_, "%r7", old, [old, new])
        P.edge(w_, "after", "the writer's tcgen05.fence::after_thread_sync", ["tcgen05.fence::after_thread_sync;"])
        P.emit(w_, f"mov.u32 %r6, {new:#x};", "tcgen05.st.sync.aligned.32x32b.x1.b32 [%r5], {%r6};", "tcgen05.wait::st.sync.aligned;")
    teardown(P, "A", ["A", "B"])
    P.desc.insert(0, f"tst {shape}: warp {P.roles[w_]['warp']} writes column {col}, warp {P.roles[r_]['warp']} reads")
    return P


def mma_common(P, rng, keys, mma_key, a_word=ONE2):
    """Setup by A (warp 0): tiles, barriers, the allocation with D's old cell; the MMA issuer's descriptors."""
    P.emit("A", *tile(P, "ta_a", a_word), *tile(P, "ta_b", ONE2), "@%p15 fence.proxy.async.shared::cta;")
    P.emit("A", *tmem_setup(P, "A", keys, init_old=OLD_D))
    setup_barrier(P, keys)
    for k in keys:
        if k != "A":
            after_setup(P, k)
    P.emit("A", "tcgen05.fence::after_thread_sync;")
    P.emit(mma_key, *descs())


def gen_mma(rng):
    P = Prog("mma")
    reader = pick(rng, DIST["mma_reader"])
    P.role("A", 0, 0)
    if reader == "same":
        keys, M, R = ["A"], "A", "A"
    else:
        P.role("M", 0, 1)
        R = rng.choice(["A", "R"])
        if R == "R":
            P.role("R", 0, 4)
        keys, M = list(P.order), "M"
        if reader == "relay":
            P.role("Y", 0, 2)
            keys = list(P.order)
    P.roles["A"]["items"].insert(len(LANE0), mbar(P, "full"))
    P.roles["A"]["items"].insert(len(LANE0), mbar(P, "drain"))
    mma_common(P, rng, keys, M)
    n = pick(rng, DIST["mma_count"])
    for j in range(n):
        P.emit(M, *mma(j > 0))
    want = D16 if n == 1 else D32
    P.edge(M, "commit", "the MMA's tcgen05.commit to the reader's barrier (twin: a plain arrive)", commit("full"),
           ["@%p15 mbarrier.arrive.shared::cta.b64 _, [full];"])
    P.emit(M, *commit("drain"))
    wsem = pick(rng, DIST["wait_sem"])
    if reader == "relay":
        P.roles["A"]["items"].insert(len(LANE0), mbar(P, "relay"))
        P.edge("Y", "wait", "the relay's wait for the commit", wait_loop(P, "full", wsem))
        asem = pick(rng, DIST["arrive_sem"])
        P.edge("Y", "release", "the relay's arrive's release", [f"@%p15 mbarrier.arrive{asem}.shared::cta.b64 _, [relay];"],
               ["@%p15 mbarrier.arrive.relaxed.cta.shared::cta.b64 _, [relay];"])
        w2 = pick(rng, DIST["wait_sem"])
        P.edge(R, "wait", "the reader's wait for the relay", wait_loop(P, "relay", w2))
        if w2 == ".relaxed.cta" or wsem == ".relaxed.cta":
            P.edge(R, "acq-fence", "fence.acq_rel.cta after the reader's wait", ["fence.acq_rel.cta;"])
        P.desc.append(f"relay: wait{wsem or ' (default)'}, arrive{asem or ' (default)'}, reader wait{w2 or ' (default)'}")
    else:
        P.edge(R, "wait", "the reader's wait for the commit", wait_loop(P, "full", wsem))
        P.desc.append(f"reader wait{wsem or ' (default)'}")
    P.edge(R, "after", "the reader's tcgen05.fence::after_thread_sync", ["tcgen05.fence::after_thread_sync;"])
    P.emit(R, "tcgen05.ld.sync.aligned.32x32b.x1.b32 {%r7}, [%r0];", "tcgen05.wait::ld.sync.aligned;")
    P.out(R, "%r7", want, [OLD_D, D16, D32])
    teardown(P, "A", keys, drains=["drain"])
    P.desc.insert(0, f"mma x{n}, reader {reader} (issuer warp {P.roles[M]['warp']}, reader warp {P.roles[R]['warp']})")
    return P


def gen_mmawar(rng):
    P = Prog("mmawar")
    P.role("A", 0, 0)
    P.role("M", 0, 1)
    R = rng.choice(["A", "R"])
    if R == "R":
        P.role("R", 0, 4)
    keys = list(P.order)
    P.roles["A"]["items"].insert(len(LANE0), mbar(P, "drain"))
    mma_common(P, rng, keys, "M")
    P.emit(R, "tcgen05.ld.sync.aligned.32x32b.x1.b32 {%r7}, [%r0];")
    eid = P.edge(R, "wait::ld", "the reader's tcgen05.wait::ld before its signal", ["tcgen05.wait::ld.sync.aligned;"])
    P.edge(R, "before", "the reader's tcgen05.fence::before_thread_sync", ["tcgen05.fence::before_thread_sync;"])
    sig = pick(rng, {"bar": 0.25, "mbar": 0.75})
    signal(P, rng, sig, R, "M", "e")
    P.edge(R, "wait::ld", "", [], ["tcgen05.wait::ld.sync.aligned;"], eid=eid)
    P.out(R, "%r7", OLD_D, [OLD_D, D16])
    P.edge("M", "after", "the MMA issuer's tcgen05.fence::after_thread_sync", ["tcgen05.fence::after_thread_sync;"])
    P.emit("M", *mma(False), *commit("drain"))
    teardown(P, "A", keys, drains=["drain"])
    P.desc.insert(0, f"mmawar: reader warp {P.roles[R]['warp']}, signal {sig}")
    return P


def gen_opnd(rng):
    P = Prog("opnd")
    shape = pick(rng, DIST["opnd_shape"])
    P.role("A", 0, 0)
    P.role("M", 0, 1)
    P.role("Q", 0, 2)        # the operand's producer
    keys = list(P.order)
    for b in ("full", "drain"):
        P.roles["A"]["items"].insert(len(LANE0), mbar(P, b))
    mma_common(P, rng, keys, "M")
    if shape in ("generic", "bulk", "tma"):
        if shape == "generic":
            P.emit("Q", f"mov.u32 %r10, {TWO2:#x};", *[f"@%p15 st.shared.v4.u32 [ta_a+{o}], {{%r10, %r10, %r10, %r10}};" for o in range(0, 128, 16)])
            P.edge("Q", "proxy", "fence.proxy.async.shared::cta after the generic stores", ["@%p15 fence.proxy.async.shared::cta;"])
            sig = pick(rng, {"bar": 0.3, "mbar": 0.7})
            signal(P, rng, sig, "Q", "M", "a")
            P.edge("M", "after", "the MMA issuer's tcgen05.fence::after_thread_sync", ["tcgen05.fence::after_thread_sync;"])
            P.desc.append(f"A by generic stores, signal {sig}")
        else:
            P.consts["asrc"] = f".global .align 128 .u32 asrc[32] = {{{', '.join([hex(TWO2)] * 32)}}};"
            P.roles["A"]["items"].insert(len(LANE0), mbar(P, "abar"))
            if shape == "bulk":
                cp = "@%p15 cp.async.bulk.shared::cluster.global.mbarrier::complete_tx::bytes [ta_a], [asrc], 128, [abar];"
            else:   # an 8 x 8 f16 tile through a tensor map, the operand's 128 bytes
                P.tmaps.append({"param": "m", "global": "asrc", "type": "f16", "dims": [8, 8], "strides": [16], "box": [8, 8]})
                P.emit("Q", "mov.u64 %rd11, m;", "cvta.param.u64 %rd12, %rd11;")
                cp = "@%p15 cp.async.bulk.tensor.2d.shared::cta.global.tile.mbarrier::complete_tx::bytes [ta_a], [%rd12, {0, 0}], [abar];"
            P.emit("Q", "@%p15 mbarrier.arrive.expect_tx.shared::cta.b64 _, [abar], 128;", cp)
            w = pick(rng, DIST["wait_sem"])
            P.edge("M", "wait", "the MMA issuer's wait for the copy", wait_loop(P, "abar", w))
            P.edge("M", "after", "the MMA issuer's tcgen05.fence::after_thread_sync", ["tcgen05.fence::after_thread_sync;"])
            P.desc.append(f"A by a {'tensor' if shape == 'tma' else 'bulk'} copy, issuer wait{w or ' (default)'}")
        P.emit("M", *mma(False), *commit("full"), *commit("drain"))
        if shape in ("bulk", "tma"):
            P.emit("M", *wait_loop(P, "abar", pred="%p14"))     # the copy drained before teardown in every twin
        want = D32
    else:
        P.roles["A"]["items"].insert(len(LANE0), mbar(P, "empty"))
        P.emit("M", *mma(False), *commit("empty"), *commit("full"), *commit("drain"))
        w = pick(rng, DIST["wait_sem"])
        P.edge("Q", "wait", "the refill's wait for the MMA's commit", wait_loop(P, "empty", w))
        if shape == "war_generic":
            P.edge("Q", "proxy", "fence.proxy.async.shared::cta before the generic overwrite", ["@%p15 fence.proxy.async.shared::cta;"])
            P.emit("Q", f"mov.u32 %r10, {TWO2:#x};", *[f"@%p15 st.shared.v4.u32 [ta_a+{o}], {{%r10, %r10, %r10, %r10}};" for o in range(0, 128, 16)])
        else:
            P.consts["asrc"] = f".global .align 128 .u32 asrc[32] = {{{', '.join([hex(TWO2)] * 32)}}};"
            P.roles["A"]["items"].insert(len(LANE0), mbar(P, "abar"))
            P.emit("Q", "@%p15 mbarrier.arrive.expect_tx.shared::cta.b64 _, [abar], 128;",
                   "@%p15 cp.async.bulk.shared::cluster.global.mbarrier::complete_tx::bytes [ta_a], [asrc], 128, [abar];",
                   *wait_loop(P, "abar", pred="%p14"))
        P.desc.append(f"A refilled after the commit ({shape}), wait{w or ' (default)'}")
        want = D16
    R = "A"
    P.emit(R, *wait_loop(P, "full", ".acquire.cta"), "tcgen05.fence::after_thread_sync;",
           "tcgen05.ld.sync.aligned.32x32b.x1.b32 {%r7}, [%r0];", "tcgen05.wait::ld.sync.aligned;")
    P.out(R, "%r7", want, [OLD_D, D16, D32])
    teardown(P, "A", keys, drains=["drain"])
    P.desc.insert(0, f"opnd {shape}")
    return P


def gen_alloc(rng):
    shape = pick(rng, DIST["alloc_shape"])
    if shape == "pair":
        return gen_alloc_pair(rng)
    P = Prog("alloc")
    P.role("A", 0, 0)
    P.role("B", 0, 4)
    keys = ["A", "B"]
    P.shared["sa"] = ".shared .align 4 .b32 sa;"
    P.shared["sb"] = ".shared .align 4 .b32 sb;"
    setup_barrier(P, keys)
    va, vb = 0x0A0A0000 + rng.randrange(256), 0x0B0B0000 + rng.randrange(256)
    if shape == "two":
        # equal sizes: PTX asks that sizes not increase between two allocations in a CTA's execution order (S:41467-41468)
        ca = cb = min(pick(rng, DIST["alloc_cols"]), 256)
        for k, slot, c, v in (("A", "sa", ca, va), ("B", "sb", cb, vb)):
            P.emit(k, f"tcgen05.alloc.cta_group::1.sync.aligned.shared::cta.b32 [{slot}], {c};", "tcgen05.fence::after_thread_sync;",
                   f"ld.shared.u32 %r0, [{slot}];")
            P.out(k, "%r0", None, [])
            P.emit(k, f"mov.u32 %r6, {v:#x};", "tcgen05.st.sync.aligned.32x32b.x1.b32 [%r0], {%r6};", "tcgen05.wait::st.sync.aligned;",
                   "tcgen05.ld.sync.aligned.32x32b.x1.b32 {%r7}, [%r0];", "tcgen05.wait::ld.sync.aligned;")
            P.out(k, "%r7", v, [v])
            P.edge(k, "before", "tcgen05.fence::before_thread_sync before the own free", ["tcgen05.fence::before_thread_sync;"])
            P.emit(k, f"tcgen05.dealloc.cta_group::1.sync.aligned.b32 %r0, {c};")
        for k in keys:
            P.emit(k, "bar.sync 2, 64;")
        P.emit("A", "tcgen05.relinquish_alloc_permit.cta_group::1.sync.aligned;")
        P.desc.append(f"two grants: warp 0 {ca}, warp 4 {cb} columns, each stores, reloads, frees its own")
        return P
    c = pick(rng, DIST["alloc_cols"])
    P.emit("A", f"tcgen05.alloc.cta_group::1.sync.aligned.shared::cta.b32 [sa], {c};")
    early = rng.random() < DIST["relinquish_early"]
    if early:
        P.emit("A", "tcgen05.relinquish_alloc_permit.cta_group::1.sync.aligned;")
    if shape == "own":
        P.edge("A", "after", "tcgen05.fence::after_thread_sync after the own grant", ["tcgen05.fence::after_thread_sync;"])
        P.emit("A", "ld.shared.u32 %r0, [sa];")
        P.out("A", "%r0", None, [])
        P.emit("A", f"mov.u32 %r6, {va:#x};", "tcgen05.st.sync.aligned.32x32b.x1.b32 [%r0], {%r6};", "tcgen05.wait::st.sync.aligned;",
               "tcgen05.ld.sync.aligned.32x32b.x1.b32 {%r7}, [%r0];", "tcgen05.wait::ld.sync.aligned;")
        P.out("A", "%r7", va, [va])
        P.edge("A", "before", "tcgen05.fence::before_thread_sync before the own free", ["tcgen05.fence::before_thread_sync;"])
        P.emit("A", f"tcgen05.dealloc.cta_group::1.sync.aligned.b32 %r0, {c};")
        if not early:
            P.emit("A", "tcgen05.relinquish_alloc_permit.cta_group::1.sync.aligned;")
        P.emit("B", "mov.u32 %r1, 0;")
        P.desc.append(f"own: warp 0 allocates {c}, stores, reloads, frees (relinquish {'early' if early else 'last'})")
        return P
    # handoff: the grant to warp 4 through a signal, warp 4's accesses, the hand-back, warp 0's free
    P.edge("A", "before", "tcgen05.fence::before_thread_sync before the grant's hand-off", ["tcgen05.fence::before_thread_sync;"])
    sig = pick(rng, DIST["signal"])
    signal(P, rng, sig, "A", "B", "g")
    P.edge("B", "after", "tcgen05.fence::after_thread_sync after receiving the grant", ["tcgen05.fence::after_thread_sync;"])
    P.emit("B", "ld.shared.u32 %r0, [sa];")
    P.out("B", "%r0", None, [])
    P.emit("B", f"mov.u32 %r6, {vb:#x};", "tcgen05.st.sync.aligned.32x32b.x1.b32 [%r0], {%r6};", "tcgen05.wait::st.sync.aligned;",
           "tcgen05.ld.sync.aligned.32x32b.x1.b32 {%r7}, [%r0];", "tcgen05.wait::ld.sync.aligned;")
    P.out("B", "%r7", vb, [vb])
    P.edge("B", "before", "tcgen05.fence::before_thread_sync before handing the columns back", ["tcgen05.fence::before_thread_sync;"])
    sig2 = pick(rng, DIST["signal"])
    signal(P, rng, sig2, "B", "A", "h")
    P.edge("A", "after", "tcgen05.fence::after_thread_sync before the free", ["tcgen05.fence::after_thread_sync;"])
    P.emit("A", "ld.shared.u32 %r0, [sa];", f"tcgen05.dealloc.cta_group::1.sync.aligned.b32 %r0, {c};")
    if not early:
        P.emit("A", "tcgen05.relinquish_alloc_permit.cta_group::1.sync.aligned;")
    P.desc.append(f"handoff: warp 0 allocates {c}, hands to warp 4 ({sig}), back ({sig2}), frees (relinquish {'early' if early else 'last'})")
    return P


def gen_alloc_pair(rng):
    """cta_group::2 in a cluster of two: each CTA's warp 0 allocates the pair, stores and reloads its own lane 0, both
    meet at the cluster barrier and free (Table 56), with the tcgen05 fences around the barrier as edges."""
    P = Prog("alloc", placement="cluster", nctas=2)
    P.role("C0", 0, 0)
    P.role("C1", 1, 0)
    P.shared["sa"] = ".shared .align 4 .b32 sa;"
    c = pick(rng, DIST["alloc_cols"])
    vals = {}
    for k in ("C0", "C1"):
        v = (0x0C0C0000 if k == "C0" else 0x0D0D0000) + rng.randrange(256)
        vals[k] = v
        P.emit(k, "barrier.cluster.arrive;", "barrier.cluster.wait;",
               f"tcgen05.alloc.cta_group::2.sync.aligned.shared::cta.b32 [sa], {c};", "tcgen05.fence::after_thread_sync;",
               "ld.shared.u32 %r0, [sa];")
        P.out(k, "%r0", None, [])
        P.emit(k, f"mov.u32 %r6, {v:#x};", "tcgen05.st.sync.aligned.32x32b.x1.b32 [%r0], {%r6};", "tcgen05.wait::st.sync.aligned;",
               "tcgen05.ld.sync.aligned.32x32b.x1.b32 {%r7}, [%r0];", "tcgen05.wait::ld.sync.aligned;")
        P.out(k, "%r7", v, [v])
    early = rng.random() < DIST["relinquish_early"]
    for k in ("C0", "C1"):
        if early:
            P.emit(k, "tcgen05.relinquish_alloc_permit.cta_group::2.sync.aligned;")
        P.edge(k, "before", "tcgen05.fence::before_thread_sync before the cluster barrier", ["tcgen05.fence::before_thread_sync;"])
        P.emit(k, "barrier.cluster.arrive;", "barrier.cluster.wait;")
        P.edge(k, "after", "tcgen05.fence::after_thread_sync before the free", ["tcgen05.fence::after_thread_sync;"])
        P.emit(k, f"tcgen05.dealloc.cta_group::2.sync.aligned.b32 %r0, {c};")
        if not early:
            P.emit(k, "tcgen05.relinquish_alloc_permit.cta_group::2.sync.aligned;")
    P.desc.append(f"pair: cta_group::2 grant of {c} columns, each CTA stores and reloads, cluster barrier, free (relinquish {'early' if early else 'last'})")
    return P


def gen_bulk(rng):
    shape = pick(rng, DIST["bulk_shape"])
    nb = pick(rng, DIST["bulk_bytes"])
    words = nb // 4
    old, new = 0x01010000 + rng.randrange(256), 0x02020000 + rng.randrange(256)
    chk = rng.choice([0, words - 1])        # the checked word: the copy's first or last
    if shape == "peer_load":
        P = Prog("bulk", placement="cluster", nctas=2)
        P.role("C0", 0, 0)
        P.role("C1", 1, 0)
        P.consts["bsrc"] = f".global .align 128 .u32 bsrc[{words}] = {{{', '.join([hex(new)] * words)}}};"
        P.shared["dt"] = f".shared .align 128 .b8 dt[{nb}];"
        P.roles["C0"]["items"] += [mbar(P, "bb"), f"mov.u32 %r10, {old:#x};",
                                    *[f"@%p15 st.shared.u32 [dt+{4 * j}], %r10;" if j else "@%p15 st.shared.u32 [dt], %r10;" for j in range(words)],
                                    f"@%p15 mbarrier.arrive.expect_tx.shared::cta.b64 _, [bb], {nb};",
                                    "@%p15 fence.proxy.async.shared::cta;", "@%p15 fence.mbarrier_init.release.cluster;"]
        for k in ("C0", "C1"):
            P.emit(k, "barrier.cluster.arrive;", "barrier.cluster.wait;")
        P.emit("C1", "mov.u32 %r5, dt;", "mapa.shared::cluster.u32 %r6, %r5, 0;", "mov.u32 %r7, bb;", "mapa.shared::cluster.u32 %r8, %r7, 0;",
               f"@%p15 cp.async.bulk.shared::cluster.global.mbarrier::complete_tx::bytes [%r6], [bsrc], {nb}, [%r8];")
        w = pick(rng, {"": 0.3, ".acquire.cta": 0.3, ".acquire.cluster": 0.3, ".relaxed.cluster": 0.1})
        P.edge("C0", "wait", "the owner's wait for the peer's copy", wait_loop(P, "bb", w))
        P.emit("C0", f"ld.shared.u32 %r9, [dt+{4 * chk}];")
        P.out("C0", "%r9", new, [old, new])
        P.emit("C0", *wait_loop(P, "bb", pred="%p14"))
        for k in ("C0", "C1"):
            P.emit(k, "barrier.cluster.arrive;", "barrier.cluster.wait;")
        P.desc.append(f"peer_load: CTA 1 copies {nb} bytes into CTA 0's shared memory on CTA 0's barrier; CTA 0 waits{w or ' (default)'}, reads word {chk}")
        return P
    P = Prog("bulk")
    P.role("A", 0, 0)
    P.role("B", 0, 1)
    keys = ["A", "B"]
    if shape == "load":
        P.consts["bsrc"] = f".global .align 128 .u32 bsrc[{words}] = {{{', '.join([hex(new)] * words)}}};"
        P.shared["dt"] = f".shared .align 128 .b8 dt[{nb}];"
        P.emit("A", mbar(P, "bb"), f"mov.u32 %r10, {old:#x};",
               *[f"@%p15 st.shared.u32 [dt+{4 * j}], %r10;" if j else "@%p15 st.shared.u32 [dt], %r10;" for j in range(words)],
               "@%p15 fence.proxy.async.shared::cta;")
        setup_barrier(P, keys)
        issuer, reader = ("A", "B") if rng.random() < 0.5 else ("A", "A")
        P.emit(issuer, f"@%p15 mbarrier.arrive.expect_tx.shared::cta.b64 _, [bb], {nb};",
               f"@%p15 cp.async.bulk.shared::cluster.global.mbarrier::complete_tx::bytes [dt], [bsrc], {nb}, [bb];")
        w = pick(rng, DIST["wait_sem"])
        P.edge(reader, "wait", "the reader's wait for the copy", wait_loop(P, "bb", w))
        P.emit(reader, f"ld.shared.u32 %r9, [dt+{4 * chk}];")
        P.out(reader, "%r9", new, [old, new])
        P.emit(reader, *wait_loop(P, "bb", pred="%p14"))
        for k in keys:
            P.emit(k, "bar.sync 2, 64;")
        P.desc.append(f"load: {nb} bytes into shared, reader warp {P.roles[reader]['warp']} waits{w or ' (default)'}, reads word {chk}")
        return P
    # store: generic writes to a shared tile, proxy fence, bulk store to global, wait_group, signal, another warp reads
    P.shared["st_"] = f".shared .align 128 .b8 st_[{nb}];"
    g = "g0"
    P.globals.append(g)
    setup_barrier(P, keys)
    P.emit("A", f"mov.u32 %r10, {new:#x};", *[f"@%p15 st.shared.u32 [st_+{4 * j}], %r10;" if j else "@%p15 st.shared.u32 [st_], %r10;" for j in range(words)])
    P.edge("A", "proxy", "fence.proxy.async.shared::cta before the bulk store", ["@%p15 fence.proxy.async.shared::cta;"])
    P.emit("A", f"mov.u64 %rd6, {g};", f"@%p15 cp.async.bulk.global.shared::cta.bulk_group [%rd6], [st_], {nb};", "@%p15 cp.async.bulk.commit_group;")
    eid = P.edge("A", "wait_group", "cp.async.bulk.wait_group 0 before the signal", ["@%p15 cp.async.bulk.wait_group 0;"])
    sig = pick(rng, {"flag": 0.5, "mbar": 0.5})
    if sig == "flag":
        fl = "gf"
        P.globals.append(fl)
        P.edge("A", "release", "st.release.gpu of the flag", [f"mov.u64 %rd7, {fl};", "mov.u32 %r3, 1;", "@%p15 st.release.gpu.global.u32 [%rd7], %r3;"],
               [f"mov.u64 %rd7, {fl};", "mov.u32 %r3, 1;", "@%p15 st.relaxed.gpu.global.u32 [%rd7], %r3;"])
        L = P.label("F")
        P.emit("B", f"mov.u64 %rd7, {fl};")
        P.edge("B", "acquire", "ld.acquire.gpu spin", [f"{L}:", "ld.acquire.gpu.global.u32 %r4, [%rd7];", "setp.eq.u32 %p2, %r4, 0;", f"@%p2 bra {L};"],
               [f"{L}:", "ld.relaxed.gpu.global.u32 %r4, [%rd7];", "setp.eq.u32 %p2, %r4, 0;", f"@%p2 bra {L};"])
    else:
        signal(P, rng, "mbar", "A", "B", "s")
    P.edge("A", "wait_group", "", [], ["@%p15 cp.async.bulk.wait_group 0;"], eid=eid)
    P.emit("B", f"mov.u64 %rd8, {g};", f"ld.global.u32 %r9, [%rd8+{4 * chk}];" if chk else "ld.global.u32 %r9, [%rd8];")
    P.out("B", "%r9", new, [0, new])
    for k in keys:
        P.emit(k, "bar.sync 2, 64;")
    P.desc.append(f"store: {nb} bytes from shared to global, signal {sig}, warp 1 reads word {chk}")
    P.gbytes = nb
    return P


def gen_tma(rng):
    """A 2D tensor copy (`cp.async.bulk.tensor`, a tile of a 4 x 4 u32 tensor through a map) into shared memory
    completing on an mbarrier, read after the wait (load), or the tile read before a signal and then overwritten by
    the copy (war: the reader's generic read, then the issuer's async-proxy write)."""
    P = Prog("tma")
    shape = pick(rng, DIST["tma_shape"])
    P.role("A", 0, 0)
    P.role("B", 0, 1)
    keys = ["A", "B"]
    base, old = 0x05050000 + 0x100 * rng.randrange(16), 0x06060000 + rng.randrange(256)
    bh = pick(rng, DIST["tma_rows"])
    y0 = rng.randrange(0, 4 - bh + 1)
    nb = 16 * bh
    P.consts["tsrc"] = f".global .align 128 .u32 tsrc[16] = {{{', '.join(hex(base + 16 * y + x) for y in range(4) for x in range(4))}}};"
    P.tmaps.append({"param": "m", "global": "tsrc", "type": "u32", "dims": [4, 4], "strides": [16], "box": [4, bh]})
    P.shared["tt"] = f".shared .align 128 .b8 tt[{nb}];"
    k = rng.randrange(4 * bh)
    want_new = base + 16 * (y0 + k // 4) + k % 4
    P.emit("A", mbar(P, "tb"), f"mov.u32 %r10, {old:#x};",
           *[f"@%p15 st.shared.u32 [tt+{4 * j}], %r10;" if j else "@%p15 st.shared.u32 [tt], %r10;" for j in range(4 * bh)],
           "@%p15 fence.proxy.async.shared::cta;")
    setup_barrier(P, keys)
    issuer = rng.choice(keys)
    reader = rng.choice(keys) if shape == "load" else ("B" if issuer == "A" else "A")
    cp = [f"@%p15 mbarrier.arrive.expect_tx.shared::cta.b64 _, [tb], {nb};", "mov.u64 %rd11, m;", "cvta.param.u64 %rd12, %rd11;",
          f"@%p15 cp.async.bulk.tensor.2d.shared::cta.global.tile.mbarrier::complete_tx::bytes [tt], [%rd12, {{0, {y0}}}], [tb];"]
    rd = [f"ld.shared.u32 %r9, [tt+{4 * k}];" if k else "ld.shared.u32 %r9, [tt];"]
    if shape == "load":
        P.emit(issuer, *cp)
        w = pick(rng, DIST["wait_sem"])
        P.edge(reader, "wait", "the reader's wait for the tensor copy", wait_loop(P, "tb", w))
        P.emit(reader, *rd)
        P.out(reader, "%r9", want_new, [old, want_new])
        P.emit(reader, *wait_loop(P, "tb", pred="%p14"))
        P.desc.append(f"load: rows {y0}..{y0 + bh - 1} by warp {P.roles[issuer]['warp']}, warp {P.roles[reader]['warp']} waits{w or ' (default)'}, reads word {k}")
    else:
        P.emit(reader, *rd)
        P.out(reader, "%r9", old, [old, want_new])
        signal(P, rng, pick(rng, {"bar": 0.3, "mbar": 0.7}), reader, issuer, "r")
        P.edge(issuer, "proxy", "fence.proxy.async.shared::cta between the generic read's hand-back and the copy", ["@%p15 fence.proxy.async.shared::cta;"])
        P.emit(issuer, *cp, *wait_loop(P, "tb", pred="%p14"))
        P.desc.append(f"war: warp {P.roles[reader]['warp']} reads word {k}, hands back; warp {P.roles[issuer]['warp']} copies rows {y0}..{y0 + bh - 1} over it")
    for kk in keys:
        P.emit(kk, "bar.sync 2, 64;")
    return P


def gen_remote(rng):
    shape = pick(rng, DIST["remote_shape"])
    P = Prog("remote", placement="cluster", nctas=2)
    P.role("C0", 0, 0)       # the barrier's owner
    P.role("C1", 1, 0)       # the peer
    data = pick(rng, DIST["remote_data"])
    old, new = 0x03030000 + rng.randrange(256), 0x04040000 + rng.randrange(256)
    P.shared["dw"] = ".shared .align 4 .u32 dw;"
    a = pick(rng, DIST["remote_arrive"])
    w = pick(rng, DIST["remote_wait"])
    own, peer = ("C0", "C1") if shape == "mp" else ("C1", "C0")   # mp: the owner waits; war: the peer waits
    P.roles[own]["items"] += [mbar(P, "rb")]
    if data == "dsmem":
        P.roles["C0"]["items"] += [f"mov.u32 %r10, {old:#x};", "@%p15 st.shared.u32 [dw], %r10;"]
    else:
        P.globals.append("gd")
        P.roles["C0"]["items"] += ["mov.u64 %rd9, gd;", f"mov.u32 %r10, {old:#x};", "@%p15 st.global.u32 [%rd9], %r10;"]
    P.roles[own]["items"].append("@%p15 fence.mbarrier_init.release.cluster;")
    for k in ("C0", "C1"):
        P.emit(k, "barrier.cluster.arrive;", "barrier.cluster.wait;")
    rank = P.roles[own]["cta"]
    P.emit(peer, "mov.u32 %r5, rb;", f"mapa.shared::cluster.u32 %r6, %r5, {rank};")
    if data == "dsmem":
        P.emit("C1", "mov.u32 %r7, dw;", "mapa.shared::cluster.u32 %r8, %r7, 0;")
    else:
        P.emit("C1", "mov.u64 %rd9, gd;")
    acc_w = [f"mov.u32 %r11, {new:#x};", "@%p15 st.shared::cluster.u32 [%r8], %r11;" if data == "dsmem" else "@%p15 st.global.u32 [%rd9], %r11;"]
    acc_r = ["ld.shared::cta.u32 %r9, [dw];" if data == "dsmem" else "ld.global.u32 %r9, [%rd9];"]
    if data == "global":
        P.emit("C0", "mov.u64 %rd9, gd;")
    def arrive(k):
        if a.startswith(".relaxed") and rng.random() < DIST["fence_on_relaxed"]:
            P.edge(k, "rel-fence", "fence.acq_rel.cluster before the relaxed remote arrive", ["fence.acq_rel.cluster;"])
        line = f"@%p15 mbarrier.arrive{a}.shared::cluster.b64 _, [%r6];"
        if a.startswith(".release"):
            P.edge(k, "release", "the remote arrive's release", [line], [f"@%p15 mbarrier.arrive.relaxed{a[8:]}.shared::cluster.b64 _, [%r6];"])
        else:
            P.emit(k, line)
    def wait(k):
        if w.startswith(".acquire"):
            P.edge(k, "acquire", "the owner's wait's acquire", wait_loop(P, "rb", w), wait_loop(P, "rb", ".relaxed" + w[8:]))
        else:
            P.edge(k, "wait", "the owner's wait", wait_loop(P, "rb", w))
            if w.startswith(".relaxed") and rng.random() < DIST["fence_on_relaxed"]:
                P.edge(k, "acq-fence", "fence.acq_rel.cluster after the relaxed wait", ["fence.acq_rel.cluster;"])
    if shape == "mp":
        P.emit("C1", *acc_w)
        arrive("C1")
        wait("C0")
        P.emit("C0", *acc_r)
        P.out("C0", "%r9", new, [old, new])
    else:
        P.emit("C0", *acc_r)
        P.out("C0", "%r9", old, [old, new])
        arrive("C0")
        wait("C1")
        P.emit("C1", *acc_w)
    P.emit(own, *wait_loop(P, "rb", pred="%p14"))
    for k in ("C0", "C1"):
        P.emit(k, "barrier.cluster.arrive;", "barrier.cluster.wait;")
    P.desc.append(f"remote {shape}: data {data}, arrive{a or ' (default)'}, wait{w or ' (default)'}")
    return P


def gen_stasync(rng):
    """`st.async`'s weak `.shared::cluster` form in a cluster of two, completing on the destination CTA's barrier."""
    shape = pick(rng, DIST["stasync_shape"])
    P = Prog("stasync", placement="cluster", nctas=2)
    old, new = 0x05050000 + rng.randrange(256), 0x06060000 + rng.randrange(256)
    w = pick(rng, DIST["stasync_wait"])
    op = pick(rng, DIST["stasync_op"])
    def send(k, rank, word, bar, reg, val):
        """Lane 0 of `k` st.asyncs `val` into CTA `rank`'s `word`, completing on its `bar`."""
        P.emit(k, f"mov.u32 %r5, {bar};", f"mapa.shared::cluster.u32 %r6, %r5, {rank};", f"mov.u32 %r7, {word};",
               f"mapa.shared::cluster.u32 %r8, %r7, {rank};", f"mov.u32 {reg}, {val:#x};",
               f"@%p15 st.async{op}.shared::cluster.mbarrier::complete_tx::bytes.b32 [%r8], {reg}, [%r6];")
    def receive(k, bar):
        """`k` waits for its barrier's completion (`w`), then, if drawn, the restricted acquire."""
        if w.startswith(".acquire"):
            P.edge(k, "acquire", "the wait's acquire", wait_loop(P, bar, w), wait_loop(P, bar, ".relaxed" + w[8:]))
        else:
            P.edge(k, "wait", "the wait for the st.async's completion", wait_loop(P, bar, w))
        if rng.random() < DIST["stasync_racq"][w]:
            P.edge(k, "racq", "fence.acquire.sync_restrict::shared::cluster.cluster after the wait",
                   ["fence.acquire.sync_restrict::shared::cluster.cluster;"])
    def setup(k, bar, word=None, val=None):
        P.emit(k, mbar(P, bar))
        if word:
            P.emit(k, f"mov.u32 %r10, {val:#x};", f"@%p15 st.shared.u32 [{word}], %r10;")
        P.emit(k, f"@%p15 mbarrier.arrive.expect_tx.shared::cta.b64 _, [{bar}], 4;", "@%p15 fence.mbarrier_init.release.cluster;")
    if shape == "mp":
        P.role("C0", 0, 0)       # the destination: waits, reads
        P.role("C1", 1, 0)       # the issuer
        P.shared["sw"] = ".shared .align 4 .u32 sw;"
        setup("C0", "sb", "sw", old)
        pre = pick(rng, DIST["stasync_prefix"])
        pold, pnew = 0x07070000 + rng.randrange(256), 0x08080000 + rng.randrange(256)
        if pre == "srr":
            P.shared["pw"] = ".shared .align 4 .u32 pw;"
            P.emit("C1", f"mov.u32 %r10, {pold:#x};", "@%p15 st.shared.u32 [pw], %r10;")
        elif pre == "sg":
            P.globals.append("gd")
            P.emit("C0", "mov.u64 %rd9, gd;", f"mov.u32 %r10, {pold:#x};", "@%p15 st.global.u32 [%rd9], %r10;")
        for k in ("C0", "C1"):
            P.emit(k, "barrier.cluster.arrive;", "barrier.cluster.wait;")
        if pre == "srr":
            P.emit("C1", f"mov.u32 %r12, {pnew:#x};", "@%p15 st.shared.u32 [pw], %r12;")
        elif pre == "sg":
            P.emit("C1", "mov.u64 %rd9, gd;", f"mov.u32 %r12, {pnew:#x};", "@%p15 st.global.u32 [%rd9], %r12;")
        if pre != "none":
            P.edge("C1", "rrel", "fence.release.sync_restrict::shared::cta.cluster after the issuer's own store",
                   ["fence.release.sync_restrict::shared::cta.cluster;"])
        send("C1", 0, "sw", "sb", "%r11", new)
        receive("C0", "sb")
        P.emit("C0", "ld.shared.u32 %r9, [sw];")
        P.out("C0", "%r9", new, [old, new])
        if pre == "srr":
            P.emit("C0", "mov.u32 %r13, pw;", "mapa.shared::cluster.u32 %r14, %r13, 1;", "ld.shared::cluster.u32 %r15, [%r14];")
            P.out("C0", "%r15", pnew, [pold, pnew])
        elif pre == "sg":
            P.emit("C0", "ld.global.u32 %r15, [%rd9];")
            P.out("C0", "%r15", None, [pold, pnew])      # the restricted release covers shared::cta only: PTX gives no want
        P.emit("C0", *wait_loop(P, "sb", pred="%p14"))
        P.desc.append(f"mp: CTA 1 st.async{op} into CTA 0's word on its barrier; prefix {pre}; CTA 0 waits{w or ' (default)'}")
    else:
        # reuse (FlashInfer's persistent softmax): CTA 0 loads its own word, then st.asyncs to CTA 1 (completing on CTA
        # 1's barrier); CTA 1 waits, then st.asyncs into CTA 0's word: the reuse the completion is to order after the load
        two = rng.random() < DIST["stasync_loader_other"]
        P.role("S", 0, 0)        # CTA 0's issuer
        if two:
            P.role("L", 0, 1)    # CTA 0's loader, then bar.sync with the issuer
        P.role("C1", 1, 0)
        ld = "L" if two else "S"
        P.shared["sw"] = ".shared .align 4 .u32 sw;"
        P.shared["rw"] = ".shared .align 4 .u32 rw;"
        setup("S", "sb", "sw", old)
        setup("C1", "rb", "rw", 0)
        keys = [k for k in P.order]
        for k in keys:
            P.emit(k, "barrier.cluster.arrive;", "barrier.cluster.wait;")
        P.emit(ld, "ld.shared.u32 %r9, [sw];")
        P.out(ld, "%r9", old, [old, new])
        if two:
            eid = P.edge("L", "bar", "the bar.sync between the loader and the issuer", ["bar.sync 3, 64;"])
            P.edge("S", "bar", "", ["bar.sync 3, 64;"], eid=eid)
        mid = 0x09090000 + rng.randrange(256)
        send("S", 1, "rw", "rb", "%r11", mid)
        receive("C1", "rb")
        P.emit("C1", "ld.shared.u32 %r16, [rw];")
        P.out("C1", "%r16", mid, [0, mid])
        send("C1", 0, "sw", "sb", "%r12", new)
        P.emit("S", *wait_loop(P, "sb", pred="%p14"))
        P.emit("C1", *wait_loop(P, "rb", pred="%p14"))
        P.desc.append(f"reuse: CTA 0's {'warp 1' if two else 'issuer'} loads its word, CTA 0 st.async{op} to CTA 1; CTA 1 waits{w or ' (default)'}, st.asyncs into the loaded word")
    for k in P.order:
        P.emit(k, "barrier.cluster.arrive;", "barrier.cluster.wait;")
    return P


GEN = {"tst": gen_tst, "mma": gen_mma, "mmawar": gen_mmawar, "opnd": gen_opnd, "alloc": gen_alloc, "bulk": gen_bulk,
       "tma": gen_tma, "remote": gen_remote, "stasync": gen_stasync}


# ---------------------------------------------------------------- output
def litmus_text(P, name, variant, edge):
    L = [f"name {name}: generated {P.cls}: {'; '.join(P.desc)}" + (f"; twin without {edge[3]} ({edge[1]})" if edge else "")]
    L.append("records TRIFUZZ2 (generated by hardware/tests/fuzz-litmus/gentc.py)")
    L.append("status generated")
    if P.pl == "cluster":
        L += [f"grid {P.nctas}", f"cluster {P.nctas}", "directive .explicitcluster"]
    nw = max(r["warp"] for r in P.roles.values()) + 1
    if 32 * nw > 1:
        L.append(f"block {32 * nw}")
    for g in [o[0] for o in P.outs] + P.globals:
        L.append(f"decl .global .align 4 .u32 {g};" if g not in ("g0",) else f"decl .global .align 128 .b8 {g}[128];")
    for m in P.tmaps:
        L.append(f"decl .param .align 64 .b8 {m['param']}[128];")
    for c in P.consts.values():
        L.append(f"decl {c}")
    for m in P.tmaps:
        L.append(f"tensormap {m['param']} = {m['global']} .{m['type']} dims {{{', '.join(map(str, m['dims']))}}} strides "
                 f"{{{', '.join(map(str, m['strides']))}}} box {{{', '.join(map(str, m['box']))}}} steps "
                 f"{{{', '.join('1' for _ in m['dims'])}}} swizzle none")
    for s in P.shared.values():
        L.append(f"local {s}")
    for k in P.order:
        r = P.roles[k]
        L.append(f"thread {r['cta']} {32 * r['warp']}")
        L += ["  " + l for l in P.body(k, variant)]
    return "\n".join(L) + "\n"


def sidecar(P, name, variant):
    th = []
    for k in P.order:
        r = P.roles[k]
        th.append({"cta": r["cta"], "tid": 32 * r["warp"], "whole": True, "reads": [], "keep": [], "body": P.body(k, variant)})
    outs = [o[0] for o in P.outs]
    nw = max(r["warp"] for r in P.roles.values()) + 1
    return {"name": name, "placement": P.pl, "cluster": P.nctas, "block": 32 * nw, "threads": th,
            "globals": [{"name": g} for g in outs + P.globals], "consts": [c for c in P.consts.values()], "tmaps": P.tmaps,
            "shared": list(P.shared.values()), "values": [],
            "locvals": {**{o[0]: [v for v in o[2]] for o in P.outs}, **{g: [] for g in P.globals}},
            "finals": [{"name": o[0], "want": o[1]} for o in P.outs if o[1] is not None],
            "final_locs": outs, "kind": P.cls, "desc": "; ".join(P.desc)}


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--seed", type=int, required=True)
    ap.add_argument("--count", type=int, required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--prefix", default="tc")
    ap.add_argument("--classes", default="")
    a = ap.parse_args()
    rng = random.Random(a.seed)
    dist = dict(DIST["class"])
    if a.classes:
        dist = {k: v for k, v in dist.items() if k in a.classes.split(",")}
    os.makedirs(os.path.join(a.out, "progs"), exist_ok=True)
    index = []
    for i in range(a.count):
        cls = pick(rng, dist)
        P = GEN[cls](rng)
        name = f"{a.prefix}{a.seed}_{i:04d}"
        entry = {"name": name, "class": cls, "desc": "; ".join(P.desc), "placement": P.pl, "twins": []}
        progs = [(name, None, None)] + [(f"{name}t{j}", e[0], e) for j, e in enumerate(P.edges)]
        for nm, v, e in progs:
            with open(os.path.join(a.out, "progs", nm + ".litmus"), "w") as f:
                f.write(litmus_text(P, nm, v, e))
            with open(os.path.join(a.out, "progs", nm + ".json"), "w") as f:
                json.dump(sidecar(P, nm, v), f, indent=1)
            if e:
                entry["twins"].append({"name": nm, "kind": e[1], "role": e[2], "desc": e[3]})
        index.append(entry)
    with open(os.path.join(a.out, "index.json"), "w") as f:
        json.dump(index, f, indent=1)
    with open(os.path.join(a.out, "distribution.json"), "w") as f:
        json.dump({"seed": a.seed, "count": a.count, "classes": a.classes,
                   "DIST": {k: ({str(kk): vv for kk, vv in v.items()} if isinstance(v, dict) else v) for k, v in DIST.items()}}, f, indent=1)


if __name__ == "__main__":
    main()
