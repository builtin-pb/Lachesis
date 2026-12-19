"""Generate the two-thread message rows over overlapping accesses: one PTX entry per row, rows.txt and plan.txt.

A launch runs 256 trials per lane, each on fresh payload and flag lines. The reader loads the old payload, writer and
reader meet, the writer stores the payload and then the flag, and the reader polls the flag and loads the payload.
Rows of one place and pair share their text but for the ordering of the flag's store and load, named
`<writer half>_<reader half>` (`relaxed` alone: both relaxed). A half is the flag access's semantics, or a step between
the side's two accesses with a relaxed flag access: a fence, or `spin`, the lever's high half in cycles (the reader's
in `_nodep` inside the poll, before each payload load). `--fences` adds, on `global_xcta` `same_start`, the fence halves
(`scfence` fence.sc, `membar` membar.gl or .cta, `acqrelfence` fence.acq_rel) and the reader halves `strong` and
`spinstrong` (a relaxed flag load, the payload loaded `.relaxed.gpu`, from L2, never a stale L1 copy; the second after a
spin). `--sys` writes only the `SYS` rows, on `global_xcta`: `.sys` flags, fences and a volatile payload in the
corpus's spellings (`st.global.release.sys.b32`, `ld.global.acquire.sys.b32`, generic `st.relaxed.sys.u32` and
`ld.relaxed.sys.u32`, `fence.release.sys`, `fence.acquire.sys`), on `same_start` and on `quad`, a 16-byte payload stored
`st.volatile.global.v4.b32` and loaded `ld.volatile.global.v4.b32` (a load whose two halves differ, a tear, counts as
odd). A timed row times its reader's step if it has one, else its writer from before its payload store to after its
flag store.
rows.txt gives each row's expected payload and whether both halves order (a question row). Places:
  global_xcta  two CTAs on two SMs, all global, a `.gpu` flag; the others are two warps of one CTA, a `.cta` flag
  _sharedflag, _globalflag  the flag lies in the other state space than the payload
  _gpuscope    the flag's scope is `.gpu`
  _nodep       no branch separates the flag load from the payload load

The launch's `lever` is a sum of these, acting only outside the measured windows:
  1    reader-side helper warps keep rereading the payload, so its old line stays in L1
  2    writer-side helpers flood plain stores to unrelated lines
  4    reader-side helpers store (volatile) to other bytes of the payload's line
  8    writer-side helpers store (volatile) to other bytes of the payload's line
  16   as 1, but every second helper reads cold lines, keeping L1 fills in flight
  32   reader-side helpers store (volatile) to other bytes of the flag's line
  128  the reader skips its load of the old payload
  N << 16  a `spin` row waits N cycles between its payload store and its flag store
"""
import argparse
from pathlib import Path

P0, P1 = 0x11223344, 0x55667788
PAIRS = {  # name: (store suffix, store offset, load suffix, load offset, expected value of the load)
    "narrow_first": ("u32", 4, "u64", 0, P0 << 32),
    "wide_first": ("u64", 0, "u32", 4, P1),
    "same_start": ("u64", 0, "u64", 0, P1 << 32 | P0),
}
PLACES = ("global_xcta", "global_cta", "global_cta_sharedflag", "shared_cta", "shared_cta_globalflag",
          "global_xcta_nodep", "global_cta_nodep", "global_cta_sharedflag_nodep", "shared_cta_nodep",
          "shared_cta_globalflag_nodep", "global_cta_gpuscope_nodep", "shared_cta_globalflag_gpuscope_nodep")
FLAGS = {  # name: (writer's step, flag store, flag load, reader's step, payload load's semantics: "" weak)
    "relaxed": ("", "relaxed", "relaxed", "", ""), "release_acquire": ("", "release", "acquire", "", ""),
    "relaxed_acquire": ("", "relaxed", "acquire", "", ""), "release_relaxed": ("", "release", "relaxed", "", ""),
    "spin_acquire": ("spin", "relaxed", "acquire", "", "")}
FENCES = {"scfence_acquire": ("fence.sc", "relaxed", "acquire", "", ""),
          "membar_acquire": ("membar", "relaxed", "acquire", "", ""),
          "acqrelfence_acquire": ("fence.acq_rel", "relaxed", "acquire", "", ""),
          "release_scfence": ("", "release", "relaxed", "fence.sc", ""),
          "release_membar": ("", "release", "relaxed", "membar", ""),
          "release_acqrelfence": ("", "release", "relaxed", "fence.acq_rel", ""),
          "release_strong": ("", "release", "relaxed", "", "relaxed.gpu"),
          "release_spinstrong": ("", "release", "relaxed", "spin", "relaxed.gpu")}
ROWS = FLAGS | FENCES
QUAD = {"quad": ("v4.b32", 0, "v4.b32", 0, P1 << 32 | P0)}  # stored {P0, P1, P0, P1}
SYS = {"relaxedsys_acquiresys": ("", "relaxed", "acquire", "", ""),
       "spinsys_acquiresys": ("spin", "relaxed", "acquire", "", ""),
       "releasesys_acquiresys": ("", "release", "acquire", "", ""),
       "relfencesys_acquiresys": ("fence.release", "relaxed", "acquire", "", ""),
       "releasesys_relaxedsys": ("", "release", "relaxed", "", ""),
       "releasesys_acqfencesys": ("", "release", "relaxed", "fence.acquire", ""),
       "relaxedsys_acqfencesys": ("", "relaxed", "relaxed", "fence.acquire", ""),
       "relfencesys_acqfencesys": ("fence.release", "relaxed", "relaxed", "fence.acquire", "")}
ALL = ROWS | SYS


def ordered(flags):
    """Whether both halves order: a release or fence before the flag store, an acquire or fence after its load."""
    wstep, release, acquire, rstep, _ = ALL[flags]
    return (wstep not in ("", "spin") or release == "release") and (rstep not in ("", "spin") or acquire == "acquire")


def step(kind, scope, label):
    if kind == "spin":
        return f"""mov.u64 %c0, %clock64;
{label}:
mov.u64 %c1, %clock64; sub.u64 %c1, %c1, %c0; setp.lt.u64 %p, %c1, %spincycles;
@%p bra {label};"""
    if kind == "membar":
        return f"membar.{'gl' if scope == 'gpu' else 'cta'};"
    return kind and f"{kind}.{scope};"
WARPS = 8


def slot(sys=False):
    # A `.sys` row also forms the flag's generic address, from the unconverted parameter, as the corpus's kernels do.
    return """
mad.lo.u32 %slot, %e, %span, %lanebase;
mul.lo.u32 %t0, %slot, %mult;
and.b32 %t0, %t0, 0x3fffff;
mad.wide.u32 %data, %t0, 128, %arena;
mul.lo.u32 %t0, %slot, %mult;
and.b32 %t0, %t0, 0x1fffff;
mad.wide.u32 %flag, %t0, 128, %flags;""" + ("\nmad.wide.u32 %gflag, %t0, 128, %gflags;" if sys else "")


def entry(place, pair, flags, timed):
    ssuf, soff, lsuf, loff, expect = (PAIRS | QUAD)[pair]
    wstep, release, acquire, rstep, pload = ALL[flags]
    sys, quad = flags in SYS, pair in QUAD
    nodep = place.endswith("_nodep")
    base = place.removesuffix("_nodep").removesuffix("_gpuscope")
    cross = base == "global_xcta"
    scope = "sys" if sys else "gpu" if cross or "gpuscope" in place else "cta"
    pspace = "shared" if base.startswith("shared_cta") else "global"
    fspace = "shared" if base in ("shared_cta", "global_cta_sharedflag") else "global"
    data = "%sdata" if pspace == "shared" else "%data"
    flag = "%sflag" if fspace == "shared" else "%flag"
    # Shared payload, global flag: ptxas reorders the two weak accesses when it knows they cannot alias, so the
    # payload goes through a generic address it cannot see through (read back from shared memory).
    generic = pspace == "shared" and fspace == "global"
    psuffix = "" if generic else "." + pspace
    data = "%gdata" if generic else data
    # Likewise a shared flag read just before a global payload.
    gflag = fspace == "shared" and pspace == "global" and nodep
    fsuffix = "" if gflag else "." + fspace
    flag = "%gdata+4096" if gflag else flag
    at = lambda off: f"[{data}+{off}]" if off else f"[{data}]"
    value = "%s64" if ssuf == "u64" else "%s0"
    loaded = "%v64" if lsuf == "u64" else "%v32"
    widen = "" if lsuf == "u64" else "cvt.u64.u32 %v64, %v32;"
    volatile = ""
    if quad:  # the halves folded: the low one, or 1 where they differ
        value, loaded, volatile = "{%s0, %s1, %s0, %s1}", "{%q0, %q1, %q2, %q3}", ".volatile"
        widen = "mov.b64 %v64, {%q0, %q1}; mov.b64 %w64, {%q2, %q3}; setp.ne.u64 %p, %v64, %w64; @%p mov.u64 %v64, 1;"
        pload = "volatile"
    if sys:  # the corpus's spellings: a release or acquire flag access global, a relaxed one generic
        fstore = ("st.global.release.sys.b32 [%flag], 1;" if release == "release" else
                  "st.relaxed.sys.u32 [%gflag], 1;")
        fload = ("ld.global.acquire.sys.b32 %f, [%flag];" if acquire == "acquire" else
                 "ld.relaxed.sys.u32 %f, [%gflag];")
    else:
        fstore = f"st.{release}.{scope}{fsuffix}.u32 [{flag}], 1;"
        fload = f"ld.{acquire}.{scope}{fsuffix}.u32 %f, [{flag}];"
    extra = ("\n.reg .u64 %gflag, %gflags;" if sys else "") + ("\n.reg .u32 %q0, %q1, %q2, %q3;\n.reg .u64 %w64;"
                                                              if quad else "")
    roles = 1 if cross else 2
    # A timed row counts its trials by the cycles of its timed step: over 1,500, 3,000 and 6,000, and the most.
    clock = dict.fromkeys(("wide", "registers", "zero", "start", "stop", "report", "rstart", "rstop", "rcount"), "")
    if timed:
        clock |= {
            "wide": ", %tstart, %tsum",
            "registers": "\n.reg .u32 %tmax, %g1, %g2, %g3;",
            "zero": "mov.u32 %tmax, 0; mov.u32 %g1, 0; mov.u32 %g2, 0; mov.u32 %g3, 0; mov.u64 %tsum, 0; ",
            "start": "\nmov.u64 %tstart, %clock64;",
            "stop": """
mov.u64 %c1, %clock64; sub.u64 %c1, %c1, %tstart; cvt.u32.u64 %t0, %c1;
max.u32 %tmax, %tmax, %t0; add.u64 %tsum, %tsum, %c1;
setp.gt.u32 %p, %t0, 1500; @%p add.u32 %g1, %g1, 1;
setp.gt.u32 %p, %t0, 3000; @%p add.u32 %g2, %g2, 1;
setp.gt.u32 %p, %t0, 6000; @%p add.u32 %g3, %g3, 1;""",
            "report": " st.global.u32 [%out+36], %tmax; st.global.u32 [%out+48], %g1;"
                      " st.global.u32 [%out+52], %g2; st.global.u32 [%out+56], %g3;",
        }
        if rstep:  # the reader's step, from after its flag load to before its payload load
            clock |= {"registers": clock["registers"] + "\n.reg .u32 %tr;", "start": "", "stop": "",
                      "rstart": "mov.u64 %tstart, %clock64;\n",
                      "rstop": "\nmov.u64 %c1, %clock64; sub.u64 %c1, %c1, %tstart; cvt.u32.u64 %tr, %c1;",
                      "rcount": """
max.u32 %tmax, %tmax, %tr;
setp.gt.u32 %p, %tr, 1500; @%p add.u32 %g1, %g1, 1;
setp.gt.u32 %p, %tr, 3000; @%p add.u32 %g2, %g2, 1;
setp.gt.u32 %p, %tr, 6000; @%p add.u32 %g3, %g3, 1;"""}
    rtext = rstep and f".loc 1 214 0\n{clock['rstart']}{step(rstep, scope, 'rspin')}{clock['rstop']}\n"
    payload = f"{rtext}.loc 1 212 0\nld{pload and '.' + pload}{psuffix}.{lsuf} {loaded}, {at(loff)};\n.loc 1 213 0"
    L = [f".visible .entry mp_{place}_{pair}_{flags}(.param .u64 arena, .param .u64 flags, .param .u64 gates,"
         " .param .u64 out, .param .u64 noise, .param .u32 epochs, .param .u32 nonce, .param .u32 lever,"
         " .param .u32 mult, .param .u32 groups)", "{", f"""
.reg .pred %p, %q, %reader, %l1, %l2, %l4, %l8, %l16, %l32, %peerside;
.reg .u32 %thr, %lane, %warp, %ctn, %group, %span, %lanebase, %e, %epochs, %nonce, %lever, %mult, %groups;
.reg .u32 %slot, %t0, %t1, %t2, %cnt, %f, %v32, %s0, %s1, %sdata, %sflag, %inc, %c, %h, %role;
.reg .u32 %checked, %stale, %odd, %late, %timeouts, %primebad, %rec, %sm;
.reg .u64 %arena, %flags, %gates, %out, %noise, %data, %flag, %gate, %v64, %s64, %recv, %c0, %c1, %d, %acc, %naddr,\
 %gdata, %spincycles{clock["wide"]};{clock["registers"]}{extra}
.loc 1 1 0
ld.param.u64 %arena, [arena]; cvta.to.global.u64 %arena, %arena;
ld.param.u64 %flags, [flags]; {"mov.u64 %gflags, %flags; " if sys else ""}cvta.to.global.u64 %flags, %flags;
ld.param.u64 %gates, [gates]; cvta.to.global.u64 %gates, %gates;
ld.param.u64 %out, [out]; cvta.to.global.u64 %out, %out;
ld.param.u64 %noise, [noise]; cvta.to.global.u64 %noise, %noise;
ld.param.u32 %epochs, [epochs]; ld.param.u32 %nonce, [nonce]; ld.param.u32 %lever, [lever];
ld.param.u32 %mult, [mult]; ld.param.u32 %groups, [groups];
mov.u32 %thr, %tid.x; mov.u32 %ctn, %ctaid.x;
and.b32 %lane, %thr, 31; shr.u32 %warp, %thr, 5;"""]
    if cross:
        L += ["and.b32 %role, %ctn, 1; shr.u32 %group, %ctn, 1;"]
    else:
        L += ["mov.u32 %role, %warp; mov.u32 %group, %ctn;"]
    L += [f"""
shl.b32 %span, %groups, 5;
mad.lo.u32 %lanebase, %group, 32, %lane;
shl.b32 %t0, %lane, 7; mov.u32 %sdata, scratch; add.u32 %sdata, %sdata, %t0; add.u32 %sflag, %sdata, 4096;
mov.u32 %e, 0;
mov.u32 %checked, 0; mov.u32 %stale, 0; mov.u32 %odd, 0; mov.u32 %late, 0; mov.u32 %timeouts, 0;
{clock["zero"]}mov.u32 %primebad, 0; mov.u32 %rec, 0; mov.u64 %recv, 0; mov.u64 %acc, 0; mov.u32 %h, 0;
setp.ne.u32 %p, %thr, 0;
@%p bra init_done;
st.volatile.shared.u32 [cur], 0;
mov.u32 %t0, scratch; cvt.u64.u32 %d, %t0; cvta.shared.u64 %d, %d;
st.volatile.shared.u64 [cur+8], %d;
init_done:
bar.sync 0;
ld.volatile.shared.u64 %gdata, [cur+8];
shl.b32 %t0, %lane, 7; cvt.u64.u32 %d, %t0; add.u64 %gdata, %gdata, %d;
setp.ge.u32 %p, %warp, {roles};
@%p bra helper;
setp.ne.u32 %reader, %role, 0;
shr.u32 %t0, %lever, 16; cvt.u64.u32 %spincycles, %t0;
mov.u32 %s0, {P0}; mov.u32 %s1, {P1}; mov.b64 %s64, {{%s0, %s1}};

epoch:
.loc 1 100 0{slot(sys)}"""]
    if not cross:
        L += ["@!%reader bra primed;"]
    if fspace == "shared":
        L += ["st.shared.u32 [%sflag], 0;"]
    if pspace == "shared":
        L += ["st.shared.v4.b32 [%sdata], {0, 0, 0, 0};"]
    # Publish the epoch to the helpers, then take the old payload into this reader's registers (and L1).
    L += ["add.u32 %t1, %e, 1; setp.eq.u32 %p, %lane, 0;", "@%p st.volatile.shared.u32 [cur], %t1;"]
    L += ["mov.u32 %inc, 1;"] + (["@!%reader bra primed;"] if cross else [])
    L += ["and.b32 %t1, %lever, 128; setp.ne.u32 %p, %t1, 0;", "@%p bra primed;"]
    L += [f"""
.loc 1 110 0
ld{psuffix}.{lsuf} {loaded}, {at(loff)};
.loc 1 111 0
{widen}
setp.ne.u64 %p, %v64, 0;
@%p add.u32 %primebad, %primebad, 1;
selp.u32 %inc, 65537, 1, %p;
primed:"""]
    if cross:
        L += ["""
bar.warp.sync 0xffffffff;
setp.ne.u32 %p, %lane, 0;
@%p bra met;
mad.lo.u32 %t0, %e, %groups, %group;
mad.wide.u32 %gate, %t0, 128, %gates;
red.relaxed.gpu.global.add.u32 [%gate], %inc;
meet:
ld.relaxed.gpu.global.u32 %t1, [%gate];
and.b32 %t1, %t1, 65535;
setp.lt.u32 %p, %t1, 2;
@%p bra meet;
met:
bar.warp.sync 0xffffffff;"""]
    else:
        L += ["bar.sync 1, 64;"]
    L += [f"""
@%reader bra read;
add.u32 %t0, %e, %nonce; mad.lo.u32 %t0, %t0, 64, %group; mul.lo.u32 %t0, %t0, 0x9E3779B1; shr.u32 %t0, %t0, 21;
cvt.u64.u32 %d, %t0;
mov.u64 %c0, %clock64;
delay:
mov.u64 %c1, %clock64; sub.u64 %c1, %c1, %c0; setp.lt.u64 %p, %c1, %d;
@%p bra delay;{clock["start"]}
.loc 1 201 0
st{volatile}{psuffix}.{ssuf} {at(soff)}, {value};
.loc 1 205 0
{step(wstep, scope, "spin")}
.loc 1 202 0
{fstore}
.loc 1 203 0{clock["stop"]}
bra next;

read:
mov.u32 %cnt, 0;
poll:
.loc 1 211 0
{fload}
{payload if nodep else ""}
setp.ne.u32 %p, %f, 0;
@%p bra seen;
add.u32 %cnt, %cnt, 1;
setp.lt.u32 %p, %cnt, 65536;
@%p bra poll;
add.u32 %timeouts, %timeouts, 1;
bra next;
seen:
{"" if nodep else payload}
.loc 1 213 0
{widen}
add.u32 %checked, %checked, 1;{clock["rcount"]}
setp.ne.u32 %p, %cnt, 0;
@%p add.u32 %late, %late, 1;
setp.eq.u64 %p, %v64, {expect};
@%p bra next;
setp.eq.u64 %p, %v64, 0;
@%p add.u32 %stale, %stale, 1;
@!%p add.u32 %odd, %odd, 1;
setp.ne.u32 %p, %rec, 0;
@%p bra next;
add.u32 %rec, %e, 1;
mov.u64 %recv, %v64;
next:
.loc 1 300 0
add.u32 %e, %e, 1;
setp.lt.u32 %p, %e, %epochs;
@%p bra epoch;
setp.eq.u32 %p, %lane, 0;
@%p st.volatile.shared.u32 [cur], 0xffffffff;
mov.u32 %sm, %smid;
mad.wide.u32 %out, %lanebase, 64, %out;
@%reader bra report;
st.global.u32 [%out+32], %sm;{"" if rstep else clock["report"]}
ret;
report:
st.global.u32 [%out], %checked; st.global.u32 [%out+4], %stale; st.global.u32 [%out+8], %odd;
st.global.u32 [%out+12], %late; st.global.u32 [%out+16], %timeouts; st.global.u32 [%out+20], %primebad;
st.global.u32 [%out+24], %rec; st.global.u32 [%out+28], %sm; st.global.u64 [%out+40], %recv;{clock["report"] if rstep else ""}
ret;

helper:
.loc 1 400 0
and.b32 %t0, %lever, 1; setp.ne.u32 %l1, %t0, 0;
and.b32 %t0, %lever, 2; setp.ne.u32 %l2, %t0, 0;
and.b32 %t0, %lever, 4; setp.ne.u32 %l4, %t0, 0;
and.b32 %t0, %lever, 8; setp.ne.u32 %l8, %t0, 0;
and.b32 %t0, %lever, 16; setp.ne.u32 %l16, %t0, 0;
and.b32 %t0, %lever, 32; setp.ne.u32 %l32, %t0, 0;
setp.eq.u32 %peerside, %role, 1;
mad.lo.u32 %t2, %ctn, {32 * WARPS}, %thr;
mul.lo.u32 %h, %t2, 0x9E3779B1;"""]
    if not cross:
        L += ["setp.eq.u32 %peerside, 0, 0;"]
    writerside = "@%peerside bra h_loop;" if cross else ""
    L += [f"""
h_loop:
ld.volatile.shared.u32 %c, [cur];
setp.eq.u32 %p, %c, 0xffffffff;
@%p bra h_done;
setp.eq.u32 %p, %c, 0;
@%p bra h_loop;
sub.u32 %e, %c, 1;{slot(sys)}
mul.lo.u32 %h, %h, 1664525; add.u32 %h, %h, 1013904223;
shr.u32 %t1, %h, 11; mad.wide.u32 %naddr, %t1, 128, %noise;
@!%peerside bra h_writer;
@!%l1 bra h_no1;
ld.{pspace}.u64 %v64, [{"%sdata" if generic else data}];
xor.b64 %acc, %acc, %v64;
h_no1:
@!%l16 bra h_no16;
and.b32 %t1, %warp, 1; setp.eq.u32 %p, %t1, 0;
@%p bra h_cold;
ld.{pspace}.u64 %v64, [{"%sdata" if generic else data}];
xor.b64 %acc, %acc, %v64;
bra h_no16;
h_cold:
ld.global.u64 %v64, [%naddr];
xor.b64 %acc, %acc, %v64;
h_no16:
@!%l32 bra h_no32;
and.b32 %t1, %warp, 3; shl.b32 %t1, %t1, 4; add.u32 %t1, %t1, 64; cvt.u64.u32 %d, %t1; add.u64 %d, %d, %flag;
st.volatile.global.v4.u32 [%d], {{%h, %h, %h, %h}};
h_no32:
@!%l4 bra h_no4;
and.b32 %t1, %warp, 1; shl.b32 %t1, %t1, 4; add.u32 %t1, %t1, 48;"""]
    other = (["add.u32 %t1, %t1, %sdata;", "st.volatile.shared.v4.u32 [%t1], {%h, %h, %h, %h};"]
             if pspace == "shared" else
             ["cvt.u64.u32 %d, %t1; add.u64 %d, %d, %data;", "st.volatile.global.v4.u32 [%d], {%h, %h, %h, %h};"])
    L += other + ["h_no4:", writerside, "h_writer:", "@!%l2 bra h_no2;"]
    if pspace == "shared":
        L += ["and.b32 %t1, %h, 0x1f80; add.u32 %t1, %t1, 8192; mov.u32 %t0, scratch; add.u32 %t1, %t1, %t0;",
              "st.shared.v4.u32 [%t1], {%h, %h, %h, %h};"]
    else:
        L += ["st.global.v4.u32 [%naddr], {%h, %h, %h, %h};"]
    L += ["h_no2:", "@!%l8 bra h_loop;", "and.b32 %t1, %warp, 1; shl.b32 %t1, %t1, 4; add.u32 %t1, %t1, 16;"]
    L += other + ["bra h_loop;", f"""
h_done:
// Keep the helpers' loads live.
mad.wide.u32 %out, %t2, 8, %out;
add.u64 %out, %out, 1048576;
st.global.u64 [%out], %acc;
ret;
}}"""]
    return "\n".join(L)


def plan(timed, fences, sys=False):
    """PLACE PAIR LEVER MULT EPOCHS LAUNCHES FLAGS, one line per comparison; MULT scatters a launch's lines."""
    overlapping, scattered = ("narrow_first", "wide_first"), 0x9E3779B1
    if sys:
        if timed:
            for cycles in (500, 1500, 3000, 6000, 12000, 24000):
                yield ("global_xcta", "same_start", cycles << 16 | 9, 1, 256, 100,
                       "relaxedsys_acquiresys,spinsys_acquiresys,releasesys_acquiresys,relfencesys_acquiresys")
            return
        rows = ",".join(f for f in SYS if f != "spinsys_acquiresys")
        for lever in (0, 9, 25):
            for pair in ("same_start", "quad"):
                yield "global_xcta", pair, lever, 1, 256, 300, rows
        return
    if fences:
        writer = "relaxed_acquire,spin_acquire,scfence_acquire,membar_acquire,acqrelfence_acquire,release_acquire"
        reader = "release_strong,release_spinstrong,release_scfence,release_membar,release_acqrelfence"
        if timed:
            for cycles in (500, 1500, 3000, 6000, 12000, 24000):
                yield "global_xcta", "same_start", cycles << 16 | 9, 1, 256, 100, writer
            for cycles in (250, 500, 1000, 2000, 4000):
                yield "global_xcta_nodep", "same_start", cycles << 16 | 41, 1, 256, 100, reader
            return
        branch = ",".join(f for f in ROWS if f not in ("spin_acquire", "release_strong", "release_spinstrong"))
        for lever in (0, 9, 25):
            yield "global_xcta", "same_start", lever, 1, 256, 300, branch
        nodep = "release_relaxed,release_strong,release_scfence,release_membar,release_acqrelfence,release_acquire"
        for lever in (0, 9, 32, 41, 160):
            yield "global_xcta_nodep", "same_start", lever, 1, 256, 300, nodep
        return
    every = "relaxed,release_acquire,relaxed_acquire,release_relaxed"
    spins = "release_acquire,relaxed_acquire,spin_acquire"
    if timed:
        for pair in overlapping:
            for cycles in (500, 1500, 3000, 6000, 12000, 24000):
                yield "global_xcta", pair, cycles << 16 | 9, 1, 256, 100, spins
        return
    for pair in overlapping:
        for place in ("global_xcta", "global_xcta_nodep"):
            for lever in (0, 9, 25):
                yield place, pair, lever, 1, 256, 300, every
    for place in ("global_xcta", "global_xcta_nodep"):
        yield place, "same_start", 9, 1, 256, 300, every
    for pair in overlapping:
        for lever in (4, 12):
            yield "global_xcta", pair, lever, 1, 256, 50, every
    for pair in overlapping:
        for cycles in (500, 1500, 3000, 6000):
            yield "global_xcta", pair, cycles << 16 | 9, 1, 256, 100, spins
    for pair in PAIRS:
        for lever in (0, 128):
            yield "shared_cta_globalflag_nodep", pair, lever, scattered, 256, 800, every
    for pair in overlapping:
        for cycles in (100, 400, 1500):
            yield "shared_cta_globalflag_nodep", pair, cycles << 16, scattered, 256, 200, every + ",spin_acquire"
    for place in ("global_cta", "global_cta_nodep", "global_cta_gpuscope_nodep", "global_cta_sharedflag",
                  "global_cta_sharedflag_nodep", "shared_cta", "shared_cta_nodep", "shared_cta_globalflag",
                  "shared_cta_globalflag_gpuscope_nodep"):
        for pair in overlapping:
            for lever in (0, 10, 25, 128):
                yield place, pair, lever, scattered, 256, 60, "relaxed,release_acquire"


def main():
    parser = argparse.ArgumentParser(description="Write message.ptx, rows.txt and plan.txt to OUT.")
    parser.add_argument("arch")
    parser.add_argument("out", type=Path)
    parser.add_argument("--timed", action="store_true", help="time the writer; cross-CTA rows only")
    parser.add_argument("--fences", action="store_true", help="the fence rows: cross-CTA, same_start only")
    parser.add_argument("--sys", action="store_true", help="the .sys and volatile rows: cross-CTA, same_start and quad")
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    places = (("global_xcta",) if args.sys else ("global_xcta", "global_xcta_nodep") if args.fences else
              ("global_xcta",) if args.timed else PLACES)
    pairs, flags = ((("same_start", "quad"), SYS) if args.sys else (("same_start",), ROWS) if args.fences else
                    (PAIRS, FLAGS))
    rows = [(place, pair, f) for place in places for pair in pairs for f in flags]
    text = [f'.version 8.8\n.target {args.arch}\n.address_size 64\n.file 1 "message.ptx"',
            ".shared .align 128 .b8 scratch[16384];\n.shared .align 128 .b8 cur[128];"]
    text += [entry(*row, args.timed) for row in rows]
    (args.out / "message.ptx").write_text("\n\n".join(text) + "\n")
    (args.out / "rows.txt").write_text("".join(f"{' '.join(row)} {(PAIRS | QUAD)[row[1]][4]} {int(ordered(row[2]))}\n"
                                               for row in rows))
    (args.out / "plan.txt").write_text("".join(" ".join(map(str, line)) + "\n"
                                               for line in plan(args.timed, args.fences, args.sys)))


if __name__ == "__main__":
    main()
