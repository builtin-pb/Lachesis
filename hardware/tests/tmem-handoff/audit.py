"""ours's SASS check for test.cu: audit.py listing.sass. For each kernel handoff<ARM, FLOOD> it finds warp A's
measured Tensor Memory access and the free that follows it (the next UTCATOMSWS.AND in address order) and reports what
lies between:
- wr rows: the measured access is the STTM (x1) right after the four STTM.x32; `wait` is whether a FENCE.VIEW.ASYNC.T
  (tcgen05.wait::st's lowering) lies between it and the free.
- rd rows: the measured access is the LDTM (x1) right after the two LDTM.x32; `wait` is whether an instruction between
  it and the free waits on its write scoreboard (wait mask bit, or DEPBAR.LE SBn) (T776: ptxas's dealloc waits on it).
- cp and mma rows: the measured access is A's last UTCCP or UTCHMMA before its UTCBAR (the commit); `wait` is whether a
  SYNCS.PHASECHK (the mbarrier wait) lies between the UTCBAR and the free.
- flag rows: `pre_after` is whether the STS to PRE (offset 0x18 of the window) follows the measured access.
Expected: `wait` yes in rd, wr, cp, mma and the flag and early rows, no in wr_nowait, cp_nowait, mma_nowait (rd_nowait:
yes is ptxas's order, CO). Control words use the Volta-family layout (write barrier bits 46-48, wait mask 52-57 of the
second word), as ../tmem-inplace/sass.py. A linear scan, not a path search: every row's A body is straight-line code
between its alloc loop and its dealloc, which the printed instruction window lets a reader confirm.
"""
import re
import sys

INSN = re.compile(r"\s*/\*([0-9a-f]{4,})\*/\s+(@!?U?P[T0-9]+\s+)?([A-Z][A-Z0-9_.]*)\s*([^;]*);\s*/\* (0x[0-9a-f]{16}) \*/")
CTRL = re.compile(r"\s*/\* (0x[0-9a-f]{16}) \*/\s*$")
FN = re.compile(r"_Z7handoffILi(\d+)ELi(\d+)E")
ARMS = ["rd", "rd_nowait", "rd_flag", "rd_early", "wr", "wr_nowait", "wr_flag", "wr_early", "cp", "cp_nowait",
        "cp_flag", "cp_early", "mma", "mma_nowait", "mma_flag", "mma_early", "mma_flagd"]


def functions(path):
    cur, out, pend = None, {}, None
    for line in open(path, encoding="utf-8", errors="replace"):
        if "Function :" in line:
            m = FN.search(line)
            cur = (int(m.group(1)), int(m.group(2))) if m else None
            if cur:
                out[cur] = []
            continue
        if cur is None:
            continue
        m = INSN.match(line)
        if m:
            pend = (int(m.group(1), 16), (m.group(2) or "").strip(), m.group(3), " ".join(m.group(4).split()))
            continue
        m = CTRL.match(line)
        if m and pend:
            hi = int(m.group(1), 16)
            out[cur].append(pend + ((hi >> 46) & 7, (hi >> 52) & 63))
            pend = None
    return out


def nxt(ins, i, pred):
    for j in range(i + 1, len(ins)):
        if pred(ins[j]):
            return j
    return None


def audit(arm, ins):
    name = ARMS[arm]
    op = lambda x: x[2]
    free = lambda x: op(x).startswith("UTCATOMSWS.AND")
    pre = lambda x: op(x) == "STS" and "+0x18]" in x[3]
    m = None
    if name.startswith("wr"):
        for i in range(4, len(ins)):
            if op(ins[i]) == "STTM" and "x32" not in ins[i][3]:
                back = [k for k in range(max(0, i - 160), i) if op(ins[k]).startswith("STTM") and "x32" in ins[k][3]]
                if len(back) >= 4:
                    m = i
                    break
    elif name.startswith("rd"):
        for i in range(len(ins)):
            if op(ins[i]) == "LDTM" and "x32" not in ins[i][3]:
                back = [k for k in range(max(0, i - 6), i) if op(ins[k]).startswith("LDTM") and "x32" in ins[k][3]]
                if len(back) >= 2:
                    m = i
                    break
    else:
        issue = "UTCCP" if name.startswith("cp") else "UTCHMMA"
        for i in range(len(ins)):
            if op(ins[i]).startswith("UTCBAR"):
                j = nxt(ins, i, free)
                k = max((k for k in range(i) if op(ins[k]).startswith(issue)), default=None)
                if j is not None and k is not None and j - i < 200 and "[UR" in ins[i][3]:
                    # A's commit: a free follows within the trial (warp 8's flood commits are followed by its wait loop)
                    m = (k, i)
                    break
    if m is None:
        return f"{name}: UNDECIDED (measured access not found)"
    if isinstance(m, tuple):
        k, c = m
        j = nxt(ins, c, free)
        wait = any(op(x).startswith("SYNCS.PHASECHK") for x in ins[c:j])
        meas = k
    else:
        meas = m
        j = nxt(ins, m, free)
        if name.startswith("wr"):
            wait = any(op(x).startswith("FENCE.VIEW.ASYNC.T") for x in ins[m:j])
        else:
            sb = ins[m][4]
            wait = sb != 7 and any((x[5] >> sb) & 1 or (op(x).startswith("DEPBAR") and f"SB{sb}" in x[3])
                                   for x in ins[m + 1:j + 1])
    if j is None:
        return f"{name}: UNDECIDED (no free after the measured access)"
    line = f"{name}: measured {ins[meas][0]:05x} {op(ins[meas])} free {ins[j][0]:05x} wait {'yes' if wait else 'no'}"
    if "flag" in name:
        p = nxt(ins, meas - 1, pre)
        line += f" pre_after {'yes' if p is not None and p < j + 400 else 'no'}"
    return line


def main():
    fns = functions(sys.argv[1])
    bad = 0
    for (arm, flood) in sorted(fns):
        v = audit(arm, fns[(arm, flood)])
        exp_nowait = ARMS[arm] in ("wr_nowait", "cp_nowait", "mma_nowait")
        ok = "UNDECIDED" not in v and (("wait no" in v) == exp_nowait or ARMS[arm] == "rd_nowait")
        bad += not ok
        print(f"f{flood} {v} {'PASS' if ok else 'FAIL'}")
    print(f"audit {'PASS' if bad == 0 else 'FAIL'} {len(fns)} kernels, {bad} failing")


if __name__ == "__main__":
    main()
