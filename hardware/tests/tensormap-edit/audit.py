#!/usr/bin/env python3
"""audit.py SASS...: for each tensor-map publication (`ATOMG.E.EXCH`, the per-lane copy of tensormap.cp_fenceproxy) in a
cuobjdump SASS file, print the instructions from the copy's `LDS` to the next tensor load (`UTMALDG`), each with its
write scoreboard (bits 46-48 of the second word), read scoreboard (49-51) and wait mask (52-57). `copywait` names the
first instruction after the `ATOMG` whose wait mask, or `DEPBAR` list, holds the `ATOMG`'s write scoreboard (7 = none):
`none` means nothing before the load waits for the copy's stores."""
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
for path in sys.argv[1:]:
    for name, ins in funcs(path):
        for k, x in enumerate(ins):
            if "ATOMG.E.EXCH" not in x[1]: continue
            start = k
            while start > 0 and k - start < 6 and not re.search(r"\bLDS\b", ins[start][1]): start -= 1
            end = None
            for j in range(k + 1, min(k + 60, len(ins))):
                if "UTMALDG" in ins[j][1] or "ATOMG.E.EXCH" in ins[j][1]: end = j; break
            if end is None: end = min(k + 12, len(ins) - 1)
            wb = ctl(x[3])[0]
            cw = "none"
            for j in range(k + 1, end + 1):
                w = ctl(ins[j][3])[2]
                dep = re.match(r"DEPBAR \{([\d,]+)\}", ins[j][1])
                hit = (wb < 6 and (w >> wb) & 1) or (dep and wb < 6 and str(wb) in dep.group(1).split(","))
                if cw == "none" and hit: cw = f"{ins[j][0]:04x} {ins[j][1]}"
            tag = '/'.join(path.split('/')[-2:]); print(f"{tag} {name[:24]} @{x[0]:04x}: {x[1]}  [wbar {wb}]")
            for j in range(start, end + 1):
                wbj, rbj, wm = ctl(ins[j][3])
                print(f"    {ins[j][0]:04x} {ins[j][1]:<60} wbar {wbj} rbar {rbj} wait {wm:06b}")
            print(f"    copywait: {cw}")
