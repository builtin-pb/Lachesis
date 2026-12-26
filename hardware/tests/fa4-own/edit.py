#!/usr/bin/env python3
"""ours fa4-own: apply one named edit to FlashAttention-4's 2-CTA forward PTX (README.md).

usage: edit.py EDIT IN.ptx OUT.ptx [--version=X.Y] [--spin=CYCLES]

EDIT is one of
  none    no change;
  cal_P   the softmax's all-lane remote arrive on the leader's P barrier (the arrive right after the
          `tcgen05.wait::st` that closes the first three `tcgen05.st` of P) moved above the first of those
          three stores: the P hand-off becomes a bare remote arrive with the stores not yet issued;
  cal_R   the correction warps' remote arrive after the rescale (the arrive right after the label the
          no-rescale branch jumps to) moved above that branch: the arrive precedes the rescale's
          `tcgen05.ld`/`tcgen05.st` on both paths;
  cal_E   the correction epilogue's remote arrive (right after `fence.proxy.async.shared::cta`) moved to
          right after the epilogue's waits for O, above its first `tcgen05.ld` of O: the leader's next
          MMA overwriting O may run before the epilogue reads it (the read-then-overwrite general form).
Each edit must find exactly two sites (the kernel's two copies of each hand-off: P at the peeled first KV block
and in the loop, R and E for the two Q stages) or the script fails. --spin=N (N > 0) adds, right after each moved
arrive, a %clock64 spin of N cycles, so the accesses the arrive no longer covers start N cycles after it (T1447's
calibration needed 8,192: hardware/index/tcgen05-handoffs.md:16).
The moved arrive is `mbarrier.arrive.shared::cluster.b64 _, [ADDR], 1` in a scoped block, the same
instruction and address as the original, whose line is commented out. --version=X.Y rewrites the
captured `.version 9.4` (NVVM 13.4) to X.Y for an older ptxas: 9.3 for 13.3, 8.8 for 12.9.
"""
import re
import sys

ARR = re.compile(r"^\s*mbarrier\.arrive\.shared::cluster\.b64\s+_,\s*\[(%r\d+)\],\s*%r\d+;\s*$")
MOV = re.compile(r"^\s*mov\.b(32|64)\s")
LABEL = re.compile(r"^(\$L__BB\d+_\d+):\s*$")


SPIN = 0


def moved(addr, tag):
    spin = ""
    if SPIN:
        spin = (" .reg .b64 trihwx4_t0, trihwx4_t1; .reg .pred trihwx4_p; mov.u64 trihwx4_t0, %clock64;"
                " ours_SPIN: mov.u64 trihwx4_t1, %clock64; sub.u64 trihwx4_t1, trihwx4_t1, trihwx4_t0;"
                f" setp.lt.u64 trihwx4_p, trihwx4_t1, {SPIN}; @trihwx4_p bra ours_SPIN;")
    return ("\t{ .reg .b32 trihwx4_c; mov.b32 trihwx4_c, 1; "
            f"mbarrier.arrive.shared::cluster.b64 _, [{addr}], trihwx4_c;{spin} }} // ours {tag} spin {SPIN}\n")


def prev_non_mov(lines, i):
    j = i - 1
    while j >= 0 and MOV.match(lines[j]):
        j -= 1
    return j


def sites_P(lines):
    out = []
    for i, ln in enumerate(lines):
        m = ARR.match(ln)
        if not m:
            continue
        j = prev_non_mov(lines, i)
        if "tcgen05.wait::st" not in lines[j]:
            continue
        # a fourth store follows before the next wait::st (the P1 arrive, not a final one)
        k = i + 1
        while k < len(lines) and "tcgen05.wait::st" not in lines[k] and "tcgen05.st." not in lines[k]:
            k += 1
        if k >= len(lines) or "tcgen05.st." not in lines[k]:
            continue
        # the first store of the group closed by wait::st at j: scan back over movs and stores
        first, s = None, j - 1
        while s >= 0 and (MOV.match(lines[s]) or "tcgen05.st." in lines[s]):
            if "tcgen05.st." in lines[s]:
                first = s
            s -= 1
        nst = sum(1 for t in range(first, j) if "tcgen05.st." in lines[t])
        if nst != 3:
            raise SystemExit(f"cal_P: site at line {i + 1} closes {nst} stores, not 3")
        out.append((i, first, m.group(1)))
    return out


def sites_R(lines):
    out = []
    for i, ln in enumerate(lines):
        m = ARR.match(ln)
        if not m:
            continue
        j = prev_non_mov(lines, i)
        lm = LABEL.match(lines[j])
        if not lm or "tcgen05.wait::st" not in lines[j - 1]:
            continue
        br = [t for t in range(max(0, j - 400), j) if re.match(rf"^\s*@%p\d+\s+bra\s+{re.escape(lm.group(1))};\s*$", lines[t])]
        if len(br) != 1:
            raise SystemExit(f"cal_R: site at line {i + 1}: {len(br)} branches to {lm.group(1)}")
        out.append((i, br[0], m.group(1)))
    return out


def sites_E(lines):
    out = []
    for i, ln in enumerate(lines):
        m = ARR.match(ln)
        if not m:
            continue
        j = prev_non_mov(lines, i)
        if "fence.proxy.async.shared::cta" not in lines[j]:
            continue
        w = max(t for t in range(i) if "mbarrier.try_wait" in lines[t])
        e = next(t for t in range(w, i) if "// end inline asm" in lines[t])
        ld = [t for t in range(e, i) if "tcgen05.ld." in lines[t]]
        if not ld or any("mbarrier" in lines[t] for t in range(e + 1, ld[0])):
            raise SystemExit(f"cal_E: site at line {i + 1}: no tcgen05.ld after its last wait")
        out.append((i, e + 1, m.group(1)))
    return out


def main():
    edit, src, dst = sys.argv[1], sys.argv[2], sys.argv[3]
    ver = [a.split("=", 1)[1] for a in sys.argv[4:] if a.startswith("--version=")]
    global SPIN
    SPIN = int(([a.split("=", 1)[1] for a in sys.argv[4:] if a.startswith("--spin=")] or ["0"])[0])
    if SPIN and edit == "none":
        raise SystemExit("--spin needs an edit")
    lines = open(src).read().rstrip("\x00").splitlines(keepends=True)
    if edit != "none":
        sites = {"cal_P": sites_P, "cal_R": sites_R, "cal_E": sites_E}[edit](lines)
        if len(sites) != 2:
            raise SystemExit(f"{edit}: found {len(sites)} sites, expected 2: {[s[0] + 1 for s in sites]}")
        for i, ins, addr in sorted(sites, key=lambda s: -max(s[0], s[1])):
            assert ins < i
            lines[i] = "\t// ours " + edit + " moved: " + lines[i].strip() + "\n"
            lines.insert(ins, moved(addr, edit))
        for i, ins, addr in sites:
            sys.stderr.write(f"{edit}: arrive on [{addr}] at PTX line {i + 1} moved above line {ins + 1}\n")
    text = "".join(lines)
    if ver:
        if ".version 9.4" not in text:
            raise SystemExit("--version: no .version 9.4")
        text = text.replace(".version 9.4", ".version " + ver[0], 1)
    open(dst, "w").write(text)


if __name__ == "__main__":
    main()
