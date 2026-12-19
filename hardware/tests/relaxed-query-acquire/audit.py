#!/usr/bin/env python3
"""audit.py SASS...: for each measured query of test-a.cu or test-b.cu in a cuobjdump SASS file, print the instructions
from the query (`SYNCS.PHASECHK`) to the measured load of the data word (test-a: the `LDS` of the word 0x10 past the
barrier, on the query's base; test-b: the first `LDG` after the query; test-c: the first `STS`, T's flag store
or W's record of the answer; test-d: the first `STS` or `SYNCS.CCTL` (an `mbarrier.inval`)), each with its write scoreboard (bits 46-48 of the
second word), read scoreboard (49-51) and wait mask (52-57). `qwait` names the first instruction from the query up to
and including the load whose wait mask holds the query's write scoreboard: `none` means nothing before the load waits
for the answer, so the order is the machine's (or a fence's); `ord` lists the memory-ordering instructions between
(MEMBAR, FENCE, ERRBAR, CGAERRBAR, CCTL, NOP). A retry loop's load is reached only through the loop's exit branch on
the answer (`BRA`), which the audit names. The flood's queries (test-a: those followed by the pad loads) are skipped."""
import re, sys
def funcs(path):
    cur, name, pend = None, None, None
    for line in open(path):
        m = re.search(r"Function : (\S+)", line)
        if m:
            if name: yield name, cur
            name, cur, pend = m.group(1), [], None
            continue
        m = re.match(r"\s*/\*([0-9a-f]{4,})\*/\s+(.*?)\s*;\s*/\* (0x[0-9a-f]+) \*/", line)
        if m and cur is not None:
            pend = [int(m.group(1), 16), m.group(2), int(m.group(3), 16), 0]; cur.append(pend); continue
        m = re.match(r"\s*/\* (0x[0-9a-f]+) \*/\s*$", line)
        if m and pend is not None: pend[3] = int(m.group(1), 16); pend = None
    if name: yield name, cur
def ctl(hi): return (hi >> 46) & 7, (hi >> 49) & 7, (hi >> 52) & 0x3f
ORD = re.compile(r"^(@!?U?P\w+ )?(MEMBAR|FENCE|ERRBAR|CGAERRBAR|CCTL|NOP)")
for path in sys.argv[1:]:
    for name, ins in funcs(path):
        for k, x in enumerate(ins):
            if "SYNCS.PHASECHK" not in x[1]: continue
            base = re.search(r"\[(\w+)", x[1]).group(1)
            end = None
            for j in range(k + 1, min(k + 8, len(ins))):
                t = ins[j][1]
                if "test-a" in path and re.search(r"\bLDS\b.*\[%s(\+URZ)?\+0x10\]" % base, t): end = j; break
                if "test-b" in path and re.search(r"\bLDG\b", t): end = j; break
                if "test-c" in path and re.search(r"\bSTS\b", t): end = j; break
                if "test-d" in path and re.search(r"\bSTS\b|SYNCS\.CCTL", t): end = j; break
                if re.search(r"\bLDS(\.128)?\b", t) and "test-a" in path: break
            if end is None: continue
            wb = ctl(x[3])[0]
            qwait, ords, bra = "none", [], []
            for j in range(k + 1, end + 1):
                w = ctl(ins[j][3])[2]
                if ORD.match(ins[j][1]): ords.append(ins[j][1])
                if re.search(r"\bBRA\b", ins[j][1]): bra.append(ins[j][1])
                if qwait == "none" and wb < 6 and (w >> wb) & 1: qwait = f"{ins[j][0]:04x} {ins[j][1]}"
            print(f"{path.split('/')[-2]}/{path.split('/')[-1]} {name[:40]} @{x[0]:04x}: {x[1]}  [wbar {wb}]")
            for j in range(k + 1, end + 1):
                wbj, rbj, wm = ctl(ins[j][3])
                print(f"    {ins[j][0]:04x} {ins[j][1]:<60} wbar {wbj} rbar {rbj} wait {wm:06b}")
            print(f"    qwait: {qwait}; ord: {ords or 'none'}; branch: {bra or 'none'}")
