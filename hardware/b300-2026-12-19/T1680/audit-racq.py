#!/usr/bin/env python3
"""audit-racq.py [-x] SASS...: for each kst<W,P> of st-racq.cu (T1680) in each cuobjdump SASS file, audit.py's check of
the receiver's question wait, and the sender's prefix.

Receiver: the TRYWAIT within 8 instructions after the expect_tx arrive (SYNCS.ARRIVE.TRANS64 RZ with a register count)
whose straight-line fall-through reaches the row's reader before another TRYWAIT: the first unpredicated LDS (the buffer)
for rcr, rcn and acl; for rly, warp 0's flag STS after its MEMBAR.ALL.CTA (st.release.cta). Between the wait and the
reader it lists
  nop:   each NOP with its wait mask (control bits 52-57 of the second word; 0x3f waits on all six scoreboards);
  order: MEMBAR, CCTL, FENCE, DEPBAR, ERRBAR, BAR, WARPSYNC, NANOSLEEP and SYNCS instructions;
  mem:   memory instructions other than the reader (the extra word's read is expected here);
and above:  memory instructions between the expect_tx arrive and the wait (a read hoisted above the wait); pre: global loads
in the 12 instructions before the arrive (sg's load into L1); ool: the
failing branch's out-of-line loop and where it rejoins (after the wait, no later than the reader).
Sender: the first STAS (st.async) and, back to the free barrier's wait, the prefix's store (lane 0's predicated STS of
srr's and snf's word, the STG of sg's) and the ordering instructions and NOPs between it and the STAS.
With -x each line is followed by the receiver's window and the sender's."""
import re, sys
ORD = re.compile(r"\b(MEMBAR|CCTL|FENCE|DEPBAR|ERRBAR|BAR\.|SYNCS|WARPSYNC|NANOSLEEP)")
MEM = re.compile(r"^(@!?U?P\d+ )?(LDG|LD|LDS|STS|STG|ST|STAS|ATOMS|ATOMG|ATOM|REDG|RED|LDSM)\b")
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
def wm(hi): return (hi >> 52) & 0x3f
def fmt(x): return f"{x[0]:#06x} {x[1]}" + (f" [wait {wm(x[3]):#04x}]" if x[1].startswith("NOP") else "")
EXC = sys.argv[1:2] == ["-x"]
WN, PN = ["rcr", "rcn", "acl", "rly"], ["none", "srr", "snf", "sg"]
for path in sys.argv[1 + EXC:]:
    for name, ins in funcs(path):
        m = re.match(r"_Z3kstILi(\d)ELi(\d)E", name)
        if not m: continue
        W, P = map(int, m.groups())
        tag = f"{path.rsplit('/', 1)[-1]} W={WN[W]} P={PN[P]}"
        found = None
        for i, (a, t, lo, hi) in enumerate(ins):
            if "TRYWAIT" not in t: continue
            arr = [j for j in range(max(0, i - 8), i) if re.search(r"SYNCS\.ARRIVE\.TRANS64 RZ, \[[^]]*\], R\d+", ins[j][1])]
            if not arr: continue
            for k in range(i + 1, min(len(ins), i + 160)):
                if "TRYWAIT" in ins[k][1]: break
                if W != 3 and re.match(r"^LDS\b", ins[k][1]): found = (arr[-1], i, k); break
                if W == 3 and re.match(r"^(@!?P\d+ )?STS\b", ins[k][1]) and "MEMBAR.ALL.CTA" in ins[k - 1][1]: found = (arr[-1], i, k); break
            if found: break
        if not found: print(f"{tag}: NO WAIT->READER PATH FOUND"); continue
        r0, i, k = found
        nop = [fmt(x) for x in ins[i + 1:k] if x[1].startswith("NOP")]
        order = [fmt(x) for x in ins[i + 1:k] if ORD.search(x[1])]
        mem = [fmt(x) for x in ins[i + 1:k] if MEM.search(x[1])]
        above = [fmt(x) for x in ins[r0 + 1:i] if MEM.search(x[1])]
        pre = [fmt(x) for x in ins[max(0, r0 - 12):r0] if re.search(r"\bLDG", x[1])]
        ool = ""
        wp = re.search(r"TRYWAIT (P\d+),", ins[i][1]).group(1)
        for j in range(i + 1, min(k, i + 24)):
            mb = re.match(r"^@!" + wp + r" BRA (0x[0-9a-f]+)$", ins[j][1])
            if not mb: continue
            tgt = int(mb.group(1), 16)
            at = {x[0]: n for n, x in enumerate(ins)}
            n, ops, rejoin = at.get(tgt), [], None
            while n is not None and n < len(ins) and len(ops) < 16:
                mu = re.match(r"^BRA (0x[0-9a-f]+)$", ins[n][1])
                if mu: rejoin = int(mu.group(1), 16); break
                ops.append(ins[n][1]); n += 1
            ok = rejoin is not None and ins[i][0] < rejoin <= ins[k][0]
            ool = f"ool=[{'; '.join(ops)}] rejoin={rejoin:#x}{'' if ok else ' OOL-BAD'}" if rejoin is not None else "ool=NO-REJOIN OOL-BAD"
            break
        # sender: first STAS, its prefix store, the ordering between
        s = next((n for n, x in enumerate(ins) if x[1].split()[0] == "STAS" or re.match(r"^@!?P\d+ STAS", x[1])), None)
        snd = "no STAS"
        if s is not None:
            b0 = s
            while b0 > 0 and "TRYWAIT" not in ins[b0 - 1][1] and s - b0 < 60: b0 -= 1
            pre_re = {1: r"^@!?P\d+ STS\b", 2: r"^@!?P\d+ STS\b", 3: r"^(@!?P\d+ )?STG\b"}.get(P)   # lane 0's word; flood 4's burst is unpredicated
            st = [n for n in range(b0, s) if pre_re and re.match(pre_re, ins[n][1])]
            p0 = st[-1] if st else b0
            between = [fmt(x) for x in ins[p0 + 1:s] if ORD.search(x[1]) or x[1].startswith("NOP")]
            snd = f"prefix store {fmt(ins[p0]) if st else 'none'} -> first STAS {ins[s][0]:#06x}; between: {between}"
        print(f"{tag}: wait {ins[i][0]:#06x} reader {ins[k][0]:#06x} ({k - i} instr) {ool} nop={nop} order={order} mem={mem} above={above} pre={pre} | sender: {snd}")
        if EXC:
            print("  receiver:")
            for x in ins[r0:k + 1]: print(f"    {fmt(x)} ;")
            if s is not None:
                print("  sender:")
                for x in ins[max(p0 - 2, 0):s + 1]: print(f"    {fmt(x)} ;")
