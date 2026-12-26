#!/usr/bin/env python3
"""ours's exporter: a gen2.py sidecar (the run's text of a program) as a PTX module for blindrun.

usage: export2.py PROG.json OUT.ptx  (prints grid, block, cluster, instances)

As ours's export.py (harness v2, `spin_after_setup`, always on), with these differences:
- every global is an array of per-instance slots of its own size (the program's size rounded up to 128 bytes); a
  `mov.u64 %rdK, g;` of a global is followed by `mad.wide.u32 %rdK, <instance>, <slot>, %rdK;`, nothing else in the body
  changes;
- a role is a lone lane (lane 0 runs, lanes 1-31 leave) or, for a Tensor Memory warp, the whole warp (`whole`); in cta
  placement role r is the warp of the program's thread id (warps 0-4 for Tensor Memory programs), a warp no role uses
  leaves; whole warps rendezvous by lane 0 and meet in `bar.warp.sync` after the harness's spins;
- the outcome is the program's `final` words, read per instance by `check` (cnt[0] instances showing every final, cnt[1]
  instances with a final value no write to its location gives, cnt[2] instances, cnt[3] rendezvous given up); no
  register is stored;
- the harness's private queue (`pad`, gen2.py) uses `hpad` (8 KiB of shared memory per CTA), `hpadg` (128 KiB of global
  memory shared by all instances, its contents never read by a check) and one barrier `hpadm<role>` per role, initialised
  before the body.
"""
import json, re, sys

HPAD = 8192


SENTINEL = 0xA5A5A5A5


def slot(sz):
    return max(128, (sz + 127) // 128 * 128)


def ni_for(p):
    pl, n = p["placement"], len(p["threads"])
    if any(t["whole"] for t in p["threads"]):
        return 296
    big = max(p["globals"].values())
    if pl == "cta":
        return 512 if big <= 4096 else 296
    return (768 if big <= 4096 else 444) // n


def export(p):
    pl = p["placement"]
    th = p["threads"]
    n = len(th)
    NI = ni_for(p)
    gl = p["globals"]
    SL = {g: slot(sz) for g, sz in gl.items()}
    pads = p.get("pad", 0) > 0
    stress_warp = pl in ("grid", "cta")
    if pl == "cta":
        warps = {t["tid"] // 32: r for r, t in enumerate(th)}
        nw = max(warps) + 1
        grid, block, cluster = NI, 32 * nw + 32, 1
        NS = 0
    elif pl == "grid":
        grid, block, cluster = n * NI, 64, 1
        NS = 0
    else:
        NS = 64 * n
        grid, block, cluster = n * NI + NS, 1, n
    L = [".version 8.8", ".target sm_103a", ".address_size 64", ""]
    for g in gl:
        L.append(f".visible .global .align 128 .b8 {g}[{NI * SL[g]}];")
    L.append(f".visible .global .align 4 .u32 rdv[{NI}];")
    L.append(".visible .global .align 8 .u64 cnt[8];")
    L.append(".visible .global .align 128 .u32 scratch[65536];")
    if pads:
        L.append(".visible .global .align 128 .b8 hpadg[131072];")
    L.append("")
    L.append(".visible .entry test(.param .u32 launch, .param .u32 seed)" + (" .explicitcluster" if cluster > 1 else ""))
    L.append("{")
    L += ["  .reg .b32 %r<32>;", "  .reg .b64 %rd<32>;", "  .reg .pred %p<16>;",
          "  .reg .b32 %h<24>;", "  .reg .b64 %hd<16>;", "  .reg .pred %hp<8>;"]
    for s in p["shared"]:
        L.append("  " + s)
    if pads:
        L.append(f"  .shared .align 128 .b8 hpad[{HPAD}];")
        for r, t in enumerate(th):
            if t.get("pad_load"):
                L.append(f"  .shared .align 8 .b64 hpadm{r};")
    A = L.append
    A("  ld.param.u32 %h0, [launch];")
    A("  ld.param.u32 %h1, [seed];")
    A("  mov.u32 %h2, %tid.x;")
    A("  mov.u32 %h3, %ctaid.x;")
    A("  and.b32 %h13, %h2, 31;")      # lane
    if pl == "cta":
        A(f"  setp.ge.u32 %hp0, %h2, {32 * nw};")
        A("  @%hp0 bra H_STRESS;")
        A("  shr.u32 %h6, %h2, 5;")
        A("  mov.u32 %h4, %h3;")
        A("  mov.u32 %h5, 99;")
        for w, r in warps.items():
            A(f"  setp.eq.u32 %hp0, %h6, {w};")
            A(f"  @%hp0 mov.u32 %h5, {r};")
        A("  setp.eq.u32 %hp0, %h5, 99;")
        A("  @%hp0 bra H_EXIT;")
        lone = [r for r, t in enumerate(th) if not t["whole"]]
        for r in lone:
            A(f"  setp.eq.u32 %hp0, %h5, {r};")
            A("  setp.ne.and.u32 %hp0, %h13, 0, %hp0;")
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
        A("  mov.u32 %h5, %cluster_ctarank;")
    # rendezvous of the instance's roles (lane 0 counts; a whole warp's lanes all poll)
    A("  mov.u64 %hd1, rdv;")
    A("  mul.wide.u32 %hd2, %h4, 4;")
    A("  add.s64 %hd1, %hd1, %hd2;")
    A("  setp.eq.u32 %hp1, %h13, 0;")
    A("  @%hp1 atom.relaxed.gpu.global.add.u32 %h6, [%hd1], 1;")
    A("  mov.u32 %h7, 0;")
    A("H_RDV:")
    A("  ld.relaxed.gpu.global.u32 %h6, [%hd1];")
    A(f"  setp.ge.u32 %hp1, %h6, {n};")
    A("  @%hp1 bra H_RDV_DONE;")
    A("  add.u32 %h7, %h7, 1;")
    A("  setp.lt.u32 %hp1, %h7, 200000;")
    A("  @%hp1 bra H_RDV;")
    A("  setp.eq.u32 %hp1, %h13, 0;")
    A("  mov.u64 %hd3, cnt;")
    A("  @%hp1 red.relaxed.gpu.global.add.u64 [%hd3+24], 1;")
    A("H_RDV_DONE:")

    def spin(sfx, whole):
        A("  mul.lo.u32 %h8, %h1, 0x9E3779B1;")
        A("  mad.lo.u32 %h8, %h0, 0x85EBCA6B, %h8;")
        A("  mad.lo.u32 %h8, %h4, 0xC2B2AE35, %h8;")
        A("  mad.lo.u32 %h8, %h5, 0x27D4EB2F, %h8;")
        A(f"  add.u32 %h8, %h8, {0x165667B1 * (1 + len(sfx)) & 0xffffffff};")
        A("  shr.u32 %h9, %h8, 15;")
        A("  xor.b32 %h8, %h8, %h9;")
        A("  mul.lo.u32 %h8, %h8, 0x2C1B3C6D;")
        A("  shr.u32 %h9, %h8, 12;")
        A("  xor.b32 %h8, %h8, %h9;")
        A("  and.b32 %h10, %h0, 3;")
        A("  setp.eq.u32 %hp2, %h10, 0;")
        A(f"  @%hp2 bra H_SPIN_DONE{sfx};")
        A("  mul.lo.u32 %h10, %h10, 3;")
        A("  add.u32 %h10, %h10, 4;")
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
        if whole:
            A("  bar.warp.sync -1;")

    anywhole = any(t["whole"] for t in th)
    spin("", anywhole)
    # %h5 is the role's index in a CTA placement (from its warp) and its CTA's number otherwise (the cluster rank, or
    # the CTA's place in the grid): the litmus's CTA number, which `mapa`'s rank operand names
    if pl != "cta":
        assert sorted(t["cta"] for t in th) == list(range(n)), "one role per CTA, CTAs numbered from 0"
    for r, t in enumerate(th):
        A(f"  setp.eq.u32 %hp4, %h5, {r if pl == 'cta' else t['cta']};")
        A(f"  @%hp4 bra H_T{r};")
    A("  bra H_EXIT;")
    gpat = re.compile(r"^mov\.u64 (%rd\d+), (\w+);$")
    for r, t in enumerate(th):
        A(f"H_T{r}:")
        if t.get("pad_load"):
            A(f"  mbarrier.init.shared::cta.b64 [hpadm{r}], 1;")
            A("  fence.mbarrier_init.release.cluster;")
        for k, line in enumerate(t["body"]):
            m = gpat.match(line)
            A(("  " if not line.endswith(":") else "") + line)
            if m and m.group(2) in gl:
                A(f"  mad.wide.u32 {m.group(1)}, %h4, {SL[m.group(2)]}, {m.group(1)};")
            if k == t["setup_end"] and pl in ("cta", "cluster"):
                spin(f"_S{r}", t["whole"])
        A("  bra H_EXIT;")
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
    arrays = [(g, NI * SL[g] // 4) for g in gl] + [("rdv", NI)]
    # a final's word starts at SENTINEL, which no write gives (every final is written once by the consumer in every
    # run, so a lost write reads as a value from no write, never as the stale 0); every other word starts at 0
    fw = {(f["name"], f["off"] // 4) for f in p["finals"]}
    for j, (g, words) in enumerate(arrays):
        A("  mov.u32 %h5, %h3;")
        A(f"H_Z{j}:")
        A(f"  setp.ge.u32 %hp0, %h5, {words};")
        A(f"  @%hp0 bra H_ZE{j};")
        A(f"  mov.u64 %hd0, {g};")
        A("  mul.wide.u32 %hd1, %h5, 4;")
        A("  add.s64 %hd0, %hd0, %hd1;")
        A("  mov.u32 %h6, 0;")
        for (fg, w) in sorted(fw):
            if fg == g:
                A(f"  rem.u32 %h7, %h5, {SL[g] // 4};")
                A(f"  setp.eq.u32 %hp1, %h7, {w};")
                A(f"  @%hp1 mov.u32 %h6, {SENTINEL};")
        A("  st.global.u32 [%hd0], %h6;")
        A("  add.u32 %h5, %h5, %h4;")
        A(f"  bra H_Z{j};")
        A(f"H_ZE{j}:")
    A("  ret;")
    A("}")
    A("")
    # ---------------------------------------------------------------- check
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
    A("  mov.u32 %h5, 1;")
    A("  mov.u32 %h6, 0;")
    for f in p["finals"]:
        A(f"  mov.u64 %hd3, {f['name']};")
        A(f"  mad.wide.u32 %hd3, %h3, {SL[f['name']]}, %hd3;")
        A(f"  ld.global.u32 %h7, [%hd3+{f['off']}];")
        A("  mov.u32 %h8, 1;")
        for v in sorted(set(p["values"][f["name"]]) | {0}):
            A(f"  setp.eq.u32 %hp2, %h7, {v};")
            A("  @%hp2 mov.u32 %h8, 0;")
        A("  or.b32 %h6, %h6, %h8;")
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
