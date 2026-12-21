#!/usr/bin/env python3
"""TRIFUZZ1's copy of TRIBLIND1's exporter (../triblind/export.py), changed only in cluster placement: a cluster
holds the sidecar's `cluster` CTAs of `block` threads, and a thread's role is its CTA's rank times the warps per CTA plus
its warp (lane 0 of each warp runs it, as in cta placement), so several warps may share a CTA of a cluster; the
rendezvous waits for every warp's lane 0, a warp without a thread then exits. With one thread per CTA (`block` 1,
`cluster` n) the module is TRIBLIND1's but for the lane test.

TRIBLIND1's exporter: a generated program's sidecar (gen.py) as a PTX module for blindrun.

usage: export.py PROG.json OUT.ptx  (prints the launch line's grid, block, cluster)

The module has three entries. `test` runs NI instances of the program at once, each on its own CTAs (warp and cta
placements: one CTA; grid: one CTA per thread, the thread of role r in CTA r*NI + instance; cluster: one cluster):
every thread body is the litmus text verbatim, but for its address lines: a `mov.u64 %rdK, x;` of a global x is
followed by `add.s64 %rdK, %rdK, <instance * 128>`, each global being an array of 128-byte slots, one per instance.
Before the body the harness rendezvouses the instance's threads (a bounded poll on a per-instance counter; never in
warp placement, whose lanes run one body) and spins a varied number of cycles (hash of seed, launch, instance, role;
the bound cycles through 0, 128, 1024, 8192 cycles by launch; the poll gives up after 200,000 reads); harness v2
(`spin_after_setup`, written after the first runs) spins again, the same register-only loop, right after the program's own
setup barrier in cta and cluster placements, which otherwise erases the first spin; after the body, it stores the registers of the thread's
counted reads (and of its collectives' results, so they stay live) to `outv`. Stress: a warp beside each instance
(grid and cta placements) or extra CTAs (warp and cluster placements) load, store and add on a scratch array for a
fixed count. `zero` clears the globals, `outv` and the rendezvous counters; `check` counts, per instance, the outcome
(cnt[0]), a read or final value no write to its location gives (cnt[1]) and instances checked (cnt[2]); cnt[3] counts rendezvous that
gave up.

TRIFUZZ2's additions, for Tensor Memory and other warp-wide programs (gentc.py); a sidecar without them exports as before:
- in cta placement a thread runs on the warp of its `tid` (`tid // 32`), as in cluster placement (TRIFUZZ1's programs
  put thread r at warp r, so nothing changes for them), the stress warp after the last used warp; a warp no thread
  uses leaves before the rendezvous;
- a thread marked `whole` is its whole warp: all 32 lanes run the body (the litmus file lists lane 0, which stands for
  the warp; the body guards single-thread steps itself, gentc.py's `@%p15`), lane 0 alone counts at the rendezvous,
  and the warp reconverges (`bar.warp.sync -1`) after the spins and before every `.aligned` instruction and every
  `bar.sync`/`bar.arrive`, which ask a converged warp;
- `consts`: module-scope declarations with initializers (bulk copies' read-only sources), shared by all instances,
  never cleared, given no instance offset;
- `tmaps` (at most one): a tensor map over a const, `test`'s third parameter, which fuzzrun encodes and passes.
"""
import json, re, sys

STRIDE = 128


def ni_for(p):
    pl, n = p["placement"], len(p["threads"])
    return {"grid": 768 // n, "cluster": 768 // p["cluster"], "cta": 512, "warp": 1024}[pl]


def export(p, spin_after_setup=False):
    pl = p["placement"]
    th = p["threads"]
    n = len(th)
    NI = ni_for(p)
    gnames = [g["name"] for g in p["globals"]]
    # per-thread output slots
    slots = []
    off = 0
    for t in th:
        regs = [rd[0] for rd in t["reads"] if rd[0]] + list(t["keep"])
        slots.append((off, regs))
        off += len(regs)
    NOUT = max(off, 1)
    stress_warp = pl in ("grid", "cta")
    NS = 0 if stress_warp else (64 if pl == "warp" else 64 * p["cluster"])  # stress CTAs (whole clusters in cluster placement)
    whole = [bool(t.get("whole")) for t in th]
    anywhole = any(whole)
    LANE = "%h17" if anywhole else "%h6"   # the lane, kept through the body where a warp runs whole
    if pl == "warp":
        grid, block, cluster = NI + NS, n, 1
    elif pl == "cta":
        nw = max(t["tid"] // 32 for t in th) + 1   # the warps up to the last used; the stress warp after them
        grid, block, cluster = NI, 32 * nw + 32, 1
    elif pl == "grid":
        grid, block, cluster = n * NI, 64, 1
    else:
        grid, block, cluster = p["cluster"] * NI + NS, p["block"], p["cluster"]
    L = [".version 8.8", ".target sm_103a", ".address_size 64", ""]
    for g in gnames:
        L.append(f".visible .global .align 128 .b8 {g}[{NI * STRIDE}];")
    L.append(f".visible .global .align 4 .u32 outv[{NI * NOUT}];")
    L.append(f".visible .global .align 4 .u32 rdv[{NI}];")
    L.append(".visible .global .align 8 .u64 cnt[8];")
    L.append(".visible .global .align 128 .u32 scratch[65536];")
    L += list(p.get("consts", []))
    L.append("")
    # ---------------------------------------------------------------- test
    tparam = "".join(f", .param .align 64 .b8 {m['param']}[128]" for m in p.get("tmaps", []))   # fuzzrun's map
    L.append(f".visible .entry test(.param .u32 launch, .param .u32 seed{tparam})" + (" .explicitcluster" if cluster > 1 else ""))
    L.append("{")
    L += ["  .reg .b32 %r<32>;", "  .reg .b64 %rd<32>;", "  .reg .pred %p<16>;",
          "  .reg .b32 %h<24>;", "  .reg .b64 %hd<16>;", "  .reg .pred %hp<8>;"]
    for s in p["shared"]:
        L.append("  " + s)
    A = L.append
    A("  ld.param.u32 %h0, [launch];")
    A("  ld.param.u32 %h1, [seed];")
    A("  mov.u32 %h2, %tid.x;")
    A("  mov.u32 %h3, %ctaid.x;")
    # %h4 = instance, %h5 = role (thread index), stress -> H_STRESS
    if pl == "warp":
        A(f"  setp.ge.u32 %hp0, %h3, {NI};")
        A("  @%hp0 bra H_STRESS;")
        A("  mov.u32 %h4, %h3;")
        A("  mov.u32 %h5, %h2;")
    elif pl == "cta":
        A(f"  setp.ge.u32 %hp0, %h2, {32 * nw};")
        A("  @%hp0 bra H_STRESS;")
        A(f"  and.b32 {LANE}, %h2, 31;")
        if not anywhole:
            A(f"  setp.ne.u32 %hp0, {LANE}, 0;")
            A("  @%hp0 bra H_EXIT;")
        A("  mov.u32 %h4, %h3;")
        A("  shr.u32 %h5, %h2, 5;")
        for w in sorted(set(range(nw)) - {t["tid"] // 32 for t in th}):   # a warp no thread uses leaves
            A(f"  setp.eq.u32 %hp0, %h5, {w};")
            A("  @%hp0 bra H_EXIT;")
    elif pl == "grid":
        A("  setp.ge.u32 %hp0, %h2, 32;")
        A("  @%hp0 bra H_STRESS;")
        A("  setp.ne.u32 %hp0, %h2, 0;")
        A("  @%hp0 bra H_EXIT;")
        A(f"  rem.u32 %h4, %h3, {NI};")
        A(f"  div.u32 %h5, %h3, {NI};")
    else:
        A("  mov.u32 %h4, %clusterid.x;")
        A(f"  setp.ge.u32 %hp0, %h4, {NI};")
        A("  @%hp0 bra H_STRESS;")
        A(f"  and.b32 {LANE}, %h2, 31;")
        if not anywhole:
            A(f"  setp.ne.u32 %hp0, {LANE}, 0;")
            A("  @%hp0 bra H_EXIT;")
        A("  mov.u32 %h6, %cluster_ctarank;")
        A("  shr.u32 %h5, %h2, 5;")
        A(f"  mad.lo.u32 %h5, %h6, {(block + 31) // 32}, %h5;")
    role_of = [t["cta"] * ((block + 31) // 32) + t["tid"] // 32 if pl == "cluster" else t["tid"] // 32 if pl == "cta" else r
               for r, t in enumerate(th)]
    if anywhole and pl in ("cta", "cluster"):
        for r, t in enumerate(th):   # lanes 1-31 of a lone thread's warp leave
            if not whole[r]:
                A(f"  setp.eq.u32 %hp0, %h5, {role_of[r]};")
                A("  setp.ne.and.u32 %hp0, %h17, 0, %hp0;")
                A("  @%hp0 bra H_EXIT;")
    # instance offset
    A(f"  mul.wide.u32 %hd0, %h4, {STRIDE};")
    # rendezvous (bounded) for all but warp placement
    if pl != "warp":
        A("  mov.u64 %hd1, rdv;")
        A("  mul.wide.u32 %hd2, %h4, 4;")
        A("  add.s64 %hd1, %hd1, %hd2;")
        lane0 = ""
        if anywhole:   # lane 0 counts for its warp
            A("  setp.eq.u32 %hp1, %h17, 0;")
            lane0 = "@%hp1 "
        A(f"  {lane0}atom.relaxed.gpu.global.add.u32 %h6, [%hd1], 1;")
        A("  mov.u32 %h7, 0;")
        A("H_RDV:")
        A("  ld.relaxed.gpu.global.u32 %h6, [%hd1];")
        A(f"  setp.ge.u32 %hp1, %h6, {cluster * ((block + 31) // 32) if pl == 'cluster' else n};")  # every lane 0, a role or not
        A("  @%hp1 bra H_RDV_DONE;")
        A("  add.u32 %h7, %h7, 1;")
        A("  setp.lt.u32 %hp1, %h7, 200000;")
        A("  @%hp1 bra H_RDV;")
        A("  mov.u64 %hd3, cnt;")
        if anywhole:
            A("  setp.eq.u32 %hp1, %h17, 0;")
        A(f"  {lane0}red.relaxed.gpu.global.add.u64 [%hd3+24], 1;")
        A("H_RDV_DONE:")
    def spin(sfx=""):
        # varied spin: bound by launch % 4, length by a hash of seed, launch, instance and role
        A("  mul.lo.u32 %h8, %h1, 0x9E3779B1;")
        A("  mad.lo.u32 %h8, %h0, 0x85EBCA6B, %h8;")
        A("  mad.lo.u32 %h8, %h4, 0xC2B2AE35, %h8;")
        A("  mad.lo.u32 %h8, %h5, 0x27D4EB2F, %h8;")
        A("  shr.u32 %h9, %h8, 15;")
        A("  xor.b32 %h8, %h8, %h9;")
        A("  mul.lo.u32 %h8, %h8, 0x2C1B3C6D;")
        A("  shr.u32 %h9, %h8, 12;")
        A("  xor.b32 %h8, %h8, %h9;")
        A("  and.b32 %h10, %h0, 3;")
        A("  setp.eq.u32 %hp2, %h10, 0;")
        A(f"  @%hp2 bra H_SPIN_DONE{sfx};")
        A("  mul.lo.u32 %h10, %h10, 3;")  # 1->3, 2->6, 3->9 ... shift amounts: 2^7, 2^10, 2^12
        A("  add.u32 %h10, %h10, 4;")    # 7, 10, 13 -> bounds 128, 1024, 8192
        A("  mov.u32 %h11, 1;")
        A("  shl.b32 %h11, %h11, %h10;")
        A("  sub.u32 %h11, %h11, 1;")
        A("  and.b32 %h12, %h8, %h11;")
        A("  cvt.u64.u32 %hd4, %h12;")
        A("  mov.u64 %hd5, %clock64;")
        A(f"H_SPIN{sfx}:")
        A("  mov.u64 %hd6, %clock64;")
        A("  sub.s64 %hd7, %hd6, %hd5;")
        A("  setp.lt.s64 %hp3, %hd7, %hd4;")
        A(f"  @%hp3 bra H_SPIN{sfx};")
        A(f"H_SPIN_DONE{sfx}:")

    spin()
    # dispatch by role
    bodies = []
    if pl == "warp":
        bodies.append((None, th[0]["body"]))
    else:
        for r, t in enumerate(th):
            role = role_of[r]
            A(f"  setp.eq.u32 %hp4, %h5, {role};")
            A(f"  @%hp4 bra H_T{r};")
        A("  bra H_EXIT;")
        for r, t in enumerate(th):
            bodies.append((r, t["body"]))
    gpat = re.compile(r"^mov\.u64 (%rd\d+), (\w+);$")
    ALIGNED = re.compile(r"^(@\S+ )?(\S*\.aligned\b|bar\.(sync|arrive|red)\b)")
    for r, body in bodies:
        if r is not None:
            A(f"H_T{r}:")
        wr = r is not None and whole[r]
        if wr:
            A("  bar.warp.sync -1;")
        setup_end = None
        if spin_after_setup and pl in ("cta", "cluster"):
            # the program's own setup barrier (gen.py: `bar.sync 0, N;` in cta, the first plain `barrier.cluster.wait;`
            # in cluster placement; the cycle's own barriers are barrier 1 or spelled with .release/.acquire)
            mark = (lambda l: l.startswith("bar.sync 0,")) if pl == "cta" else (lambda l: l == "barrier.cluster.wait;")
            setup_end = next((k for k, l in enumerate(body) if mark(l)), None)
        for k, line in enumerate(body):
            m = gpat.match(line)
            if wr and ALIGNED.match(line):
                A("  bar.warp.sync -1;")
            A(("  " if not line.endswith(":") else "") + line)
            if m and m.group(2) in gnames:
                A(f"  add.s64 {m.group(1)}, {m.group(1)}, %hd0;")
            if k == setup_end:
                spin(f"_S{r}")
                if wr:
                    A("  bar.warp.sync -1;")
        A(f"H_EPI{'' if r is None else r}:")
        # store the outputs: per role (warp placement: per lane, predicated)
        A(f"  mul.wide.u32 %hd8, %h4, {4 * NOUT};")
        A("  mov.u64 %hd9, outv;")
        A("  add.s64 %hd9, %hd9, %hd8;")
        for rr, (o, regs) in enumerate(slots):
            if r is not None and rr != r:
                continue
            if r is None:
                A(f"  setp.eq.u32 %hp5, %h5, {rr};")
            elif wr and regs:
                A("  setp.eq.u32 %hp5, %h17, 0;")
            for k, reg in enumerate(regs):
                pred = "@%hp5 " if r is None or wr else ""
                A(f"  {pred}st.global.u32 [%hd9+{4 * (o + k)}], {reg};")
        A("  bra H_EXIT;")
    # stress: loads, stores and adds on scratch
    A("H_STRESS:")
    A("  mov.u64 %hd10, scratch;")
    A("  mad.lo.u32 %h13, %h3, 977, %h2;")
    A("  mov.u32 %h14, 0;")
    A("H_ST_LOOP:")
    A("  mad.lo.u32 %h15, %h14, 0x9E3779B1, %h13;")
    A("  and.b32 %h15, %h15, 65535;")
    A("  mul.wide.u32 %hd11, %h15, 4;")
    A("  add.s64 %hd12, %hd10, %hd11;")
    A("  ld.relaxed.gpu.global.u32 %h16, [%hd12];")
    A("  add.u32 %h16, %h16, 1;")
    A("  st.relaxed.gpu.global.u32 [%hd12], %h16;")
    A("  red.relaxed.gpu.global.add.u32 [%hd12+64], 1;")
    A("  add.u32 %h14, %h14, 1;")
    A("  setp.lt.u32 %hp6, %h14, 256;")
    A("  @%hp6 bra H_ST_LOOP;")
    A("H_EXIT:")
    A("  ret;")
    A("}")
    A("")
    # ---------------------------------------------------------------- zero
    A(".visible .entry zero(.param .u32 launch)")
    A("{")
    A("  .reg .b32 %h<8>;")
    A("  .reg .b64 %hd<8>;")
    A("  .reg .pred %hp<2>;")
    A("  mov.u32 %h0, %ctaid.x;")
    A("  mov.u32 %h1, %ntid.x;")
    A("  mov.u32 %h2, %tid.x;")
    A("  mad.lo.u32 %h3, %h0, %h1, %h2;")
    A("  mov.u32 %h4, %nctaid.x;")
    A("  mul.lo.u32 %h4, %h4, %h1;")
    arrays = [(g, NI * STRIDE // 4) for g in gnames] + [("outv", NI * NOUT), ("rdv", NI)]
    for j, (g, words) in enumerate(arrays):
        A("  mov.u32 %h5, %h3;")
        A(f"H_Z{j}:")
        A(f"  setp.ge.u32 %hp0, %h5, {words};")
        A(f"  @%hp0 bra H_ZE{j};")
        A(f"  mov.u64 %hd0, {g};")
        A("  mul.wide.u32 %hd1, %h5, 4;")
        A("  add.s64 %hd0, %hd0, %hd1;")
        A("  st.global.u32 [%hd0], 0;")
        A("  add.u32 %h5, %h5, %h4;")
        A(f"  bra H_Z{j};")
        A(f"H_ZE{j}:")
    A("  ret;")
    A("}")
    A("")
    # ---------------------------------------------------------------- check
    vals = p["values"]
    A(".visible .entry check(.param .u32 launch)")
    A("{")
    A("  .reg .b32 %h<16>;")
    A("  .reg .b64 %hd<16>;")
    A("  .reg .pred %hp<8>;")
    A("  mov.u32 %h0, %ctaid.x;")
    A("  mov.u32 %h1, %ntid.x;")
    A("  mov.u32 %h2, %tid.x;")
    A("  mad.lo.u32 %h3, %h0, %h1, %h2;")
    A("  mov.u32 %h4, %nctaid.x;")
    A("  mul.lo.u32 %h4, %h4, %h1;")
    A("  mov.u64 %hd15, cnt;")
    A("H_C:")
    A(f"  setp.ge.u32 %hp0, %h3, {NI};")
    A("  @%hp0 bra H_CE;")
    A("  mov.u32 %h5, 1;")   # outcome holds
    A("  mov.u32 %h6, 0;")   # value from no write
    A(f"  mul.wide.u32 %hd0, %h3, {4 * NOUT};")
    A("  mov.u64 %hd1, outv;")
    A("  add.s64 %hd1, %hd1, %hd0;")

    def value_checks(reg, loc):
        # %h6 |= reg not among the values written to its location (or 0, the initial and zeroed value)
        A("  mov.u32 %h8, 1;")
        for v in p["locvals"][loc]:
            A(f"  setp.eq.u32 %hp2, {reg}, {v};")
            A("  @%hp2 mov.u32 %h8, 0;")
        A("  or.b32 %h6, %h6, %h8;")
    for (o, regs), t in zip(slots, th):
        for k, (reg, want, loc) in enumerate(rd for rd in t["reads"] if rd[0]):
            A(f"  ld.global.u32 %h7, [%hd1+{4 * (o + k)}];")
            value_checks("%h7", loc)
            if want is not None:
                A(f"  setp.ne.u32 %hp1, %h7, {want};")
                A("  @%hp1 mov.u32 %h5, 0;")
    A(f"  mul.wide.u32 %hd2, %h3, {STRIDE};")
    for f in p["finals"]:
        A(f"  mov.u64 %hd3, {f['name']};")
        A("  add.s64 %hd3, %hd3, %hd2;")
        A("  ld.global.u32 %h7, [%hd3];")
        value_checks("%h7", f["name"])
        A(f"  setp.ne.u32 %hp1, %h7, {f['want']};")
        A("  @%hp1 mov.u32 %h5, 0;")
    A("  cvt.u64.u32 %hd4, %h5;")
    A("  red.global.add.u64 [%hd15], %hd4;")
    A("  cvt.u64.u32 %hd4, %h6;")
    A("  red.global.add.u64 [%hd15+8], %hd4;")
    A("  red.global.add.u64 [%hd15+16], 1;")
    A("  add.u32 %h3, %h3, %h4;")
    A("  bra H_C;")
    A("H_CE:")
    A("  ret;")
    A("}")
    return "\n".join(L) + "\n", (grid, block, cluster, NI)


if __name__ == "__main__":
    p = json.load(open(sys.argv[1]))
    text, (g, b, c, ni) = export(p)
    open(sys.argv[2], "w").write(text)
    print(g, b, c, ni)
