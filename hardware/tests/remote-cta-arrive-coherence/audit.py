#!/usr/bin/env python3
"""audit.py SASS: for each of the observer's three blocks in test.cu's SASS (cuobjdump -sass), print the wait loop
(`SYNCS.PHASECHK.TRANS64.TRYWAIT` to its back-edge `BRA`), every instruction from the loop's exit to the first
`SYNCS.ARRIVE` after the probes (the release of E0), each with its write scoreboard (bits 46-48 of the second word),
read scoreboard (49-51) and wait mask (52-57), and a verdict line:
  probes: the four unpredicated `SYNCS.PHASECHK.TRANS64` on the loop's base register after its exit (four distinct
          instructions, none folded into the loop or hoisted above its exit);
  between: for each probe after the first, the first instruction between the first probe and it that waits on an
          earlier probe's write scoreboard (`none`: the hardware decides their order; the S row's predicated `CCTL.IVALL`, which
          waits on its probe, is the audit's positive control);
  release: for Q and S, for each probe the first later instruction before the release `SYNCS.ARRIVE` that waits on
          the probe's write scoreboard (with one for every probe, the release issues after all four answers, so phase
          k+1 cannot complete before them); for C, the release `SYNCS.ARRIVE`s between the loop's exit and the first probe.
The loop's phase operand register must not be written inside the loop except by a constant (an inline-asm operand
sharing the poll counter's register changes the parity being waited for; shared-operand.cu's builds are the positive
control). Blocks are numbered in address order (the source's order is Q, S, C, X); each is named by shape: C has a `SYNCS.ARRIVE` between the loop exit and the probes, S a `CCTL.IVALL` after a probe,
Q (and X) neither. The arrivers' F arrives (L's local `SYNCS.ARRIVE.TRANS64.A1T0`, R's remote `.RED`) are listed with the
ordering instructions in the eight instructions before each."""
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
ORD = re.compile(r"(MEMBAR|FENCE|ERRBAR|CGAERRBAR|CCTL|NOP)")
def show(x):
    wb, rb, wm = ctl(x[3]); return f"    {x[0]:04x} {x[1]:<62} wbar {wb} rbar {rb} wait {wm:06b}"

bad = 0
for path in sys.argv[1:]:
    for name, ins in funcs(path):
        tw = [k for k, x in enumerate(ins) if "PHASECHK.TRANS64.TRYWAIT" in x[1]]
        nblk = 0
        for k in tw:
            base = re.search(r"\[(\w+)", ins[k][1]).group(1)
            # back edge: first BRA after the TRYWAIT jumping to it or to at most four instructions before it
            def target(t):
                m = re.search(r"\bBRA 0x([0-9a-f]+)", t); return int(m.group(1), 16) if m else -1
            be = next((j for j in range(k + 1, min(k + 12, len(ins)))
                       if ins[k][0] - 0x40 <= target(ins[j][1]) <= ins[k][0]), None)
            if be is None: continue
            ls = next(j for j in range(k - 4, k + 1) if ins[j][0] == target(ins[be][1]))
            preg = ins[k][1].split(",")[-1].strip()
            def const(t):  # every source an immediate or a zero register: a loop-invariant constant
                return all(re.fullmatch(r"-?(RZ|PT|0x[0-9a-f]+|[0-9.]+)", o.strip()) for o in t.split(",")[1:])
            wr = [f"{ins[j][0]:04x} {ins[j][1]}" for j in range(ls, be + 1)
                  if re.match(r"(@!?U?P\w+ )?[A-Z][\w.]* %s\b" % preg, ins[j][1]) and not const(ins[j][1])]
            probes = []
            j = be + 1
            while j < len(ins) and j < be + 200 and len(probes) < 4:
                t = ins[j][1]
                if re.match(r"SYNCS\.PHASECHK\.TRANS64 P\d, \[%s\+URZ\]" % base, t): probes.append(j)
                if "TRYWAIT" in t: break
                j += 1
            if len(probes) < 4: continue  # not an observer block (arrivers' E waits)
            arr_before = [j for j in range(be + 1, probes[0]) if "SYNCS.ARRIVE" in ins[j][1]]
            cctl = any("CCTL.IVALL" in ins[j][1] for j in range(probes[0], probes[-1] + 2))
            row = "C" if arr_before else ("S" if cctl else "Q")
            nblk += 1
            rel = next((j for j in range(probes[-1] + 1, min(probes[-1] + 200, len(ins))) if "SYNCS.ARRIVE" in ins[j][1]), None)
            print(f"{'/'.join(path.split('/')[-2:])} block {nblk} (shape {row}): loop {ins[k][0]:04x}-{ins[be][0]:04x}, base {base}")
            for j in range(ls, be + 1): print(show(ins[j]))
            print("    -- exit --")
            end = probes[-1] if row == "C" else (rel if rel is not None else probes[-1])
            for j in range(be + 1, end + 1):
                if row == "C" and j < probes[0] and not re.search(r"SYNCS|MEMBAR|ERRBAR|CS2R|BRA", ins[j][1]): continue
                print(show(ins[j]))
            sbs = sorted({ctl(ins[p][3])[0] for p in probes})
            notes = []
            ok = len(set(probes)) == 4 and all(p > be for p in probes) and not wr
            notes.append(f"loop phase operand {preg}, written inside the loop: {wr or 'none'}")
            notes.append(f"probes {len(probes)} distinct at {', '.join('%04x' % ins[p][0] for p in probes)} after exit {ins[be][0]:04x}, write scoreboards {sbs}")
            between = []
            for i, p in enumerate(probes[1:], 1):
                ws = {ctl(ins[q][3])[0] for q in probes[:i]}
                j = next((j for j in range(probes[0] + 1, p)
                          if any(w < 6 and (ctl(ins[j][3])[2] >> w) & 1 for w in ws)), None)
                if j is not None: between.append(f"probe {i} after {ins[j][0]:04x} {ins[j][1]}")
            notes.append("between: " + ("; ".join(between) if between else "none"))
            if row == "C":
                notes.append("release before probes: " + ", ".join(f"{ins[j][0]:04x} {ins[j][1]}" for j in arr_before))
            else:
                firsts = []
                for p in probes:
                    w = ctl(ins[p][3])[0]
                    firsts.append(next((j for j in range(p + 1, rel if rel is not None else p + 1)
                                        if w < 6 and (ctl(ins[j][3])[2] >> w) & 1), None))
                if rel is None or None in firsts: ok = False
                notes.append(f"release {('%04x ' % ins[rel][0] + ins[rel][1]) if rel is not None else 'not found'}; "
                             "first wait on each probe's scoreboard before it: " +
                             "; ".join(f"probe {i} (sb{ctl(ins[p][3])[0]}) {'%04x ' % ins[f][0] + ins[f][1] if f is not None else 'NONE'}"
                                       for i, (p, f) in enumerate(zip(probes, firsts))))
            for n in notes: print("    " + n)
            print(f"    verdict: {'OK' if ok else 'CHECK'}")
            bad += not ok
        for k, x in enumerate(ins):
            if re.match(r"SYNCS\.ARRIVE\.TRANS64\.(RED\.)?A1T0 RZ", x[1]):
                ords = [f"{ins[j][0]:04x} {ins[j][1]}" for j in range(max(0, k - 8), k) if ORD.search(ins[j][1])]
                print(f"{'/'.join(path.split('/')[-2:])} arrive {x[0]:04x} {x[1]}: ordering before: {ords or 'none'}")
sys.exit(1 if bad else 0)
