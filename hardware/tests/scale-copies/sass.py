#!/usr/bin/env python3
"""The question rows' SASS: for each kernel in modes 0 and 6, what lies between the trial's last copy and its MMA, and in
mode 7 between the last copy and the warp's load, which sees whether the scoreboard the MMA waits on is the copy's landing.

usage: sass.py test.sass

A line per kernel: `ok` when no completion wait, fence or barrier lies between them, with the instruction words' scoreboard
fields (bits 110-112 the write scoreboard, 113-115 the read scoreboard, 116-121 the wait mask; 7 is none): `held` lists
the scoreboards set by the copies that the MMA waits on.
"""
import re, sys

fn, rows = None, {}
for l in open(sys.argv[1]):
    if m := re.search(r"Function : (\S+)", l):
        fn = m[1]; rows[fn] = []; continue
    if fn is None: continue
    if m := re.match(r"\s+/\*([0-9a-f]{4,})\*/\s+(.*?);\s+/\* 0x([0-9a-f]{16}) \*/", l):
        rows[fn].append([m[2].strip(), int(m[3], 16), None])
    elif (m := re.match(r"\s+/\* 0x([0-9a-f]{16}) \*/", l)) and rows[fn]:
        rows[fn][-1][2] = int(m[1], 16)

def sched(hi): return (hi >> 46) & 7, (hi >> 49) & 7, (hi >> 52) & 63

for f, ins in rows.items():
    m = re.search(r"probeILi(\d)ELi(\d)ELi(\d)ELi(\d)ELi(\d)", f)
    if not m or m[4] not in "067": continue
    g, kind, place, mode, qt = m.groups()
    # the trial's MMA: the last one; its copies: the UTCCPs between it and the reset's commit
    last = max(i for i, x in enumerate(ins) if "UTCCP" in x[0])
    q = next(i for i in range(last, len(ins)) if "LDTM" in ins[i][0]) if mode == "7" else max(i for i, x in enumerate(ins) if re.search(r"UTC\w*MMA", x[0]))
    c = max(i for i in range(q) if "UTCCP" in ins[i][0])
    ncp = sum("UTCCP" in x[0] for x in ins[:q]); nmma = sum(bool(re.search(r"UTC\w*MMA", x[0])) for x in ins[:q])
    bad = [x[0] for x in ins[c + 1:q] if re.search(r"DEPBAR|SYNCS|UTCBAR|MEMBAR|FENCE|BAR\.SYNC|WAIT|UTCWAIT|CGABAR", x[0])]
    wr, rd, _ = sched(ins[c][2]); wait = sched(ins[q][2])[2]
    held = [f"{n}{s}" for n, s in (("write", wr), ("read", rd)) if s != 7 and any(sched(x[2])[2] >> s & 1 for x in ins[c + 1:q + 1])]
    print(f"{'ok' if not bad else 'BAD ' + '; '.join(bad)} g{g} kind{kind} place{place} mode{mode} qt{qt} copies={ncp} queue_mmas={nmma} "
          f"between={q - c - 1} copy[{ins[c][0][:60]}] wr={wr} rd={rd} next[{ins[q][0].split()[0]}] wait={wait:06b} held={','.join(held) or 'none'}")
