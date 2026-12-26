#!/usr/bin/env python3
"""ours fa4-own: SASS audit of FlashAttention-4's 2-CTA forward cubins (README.md, "SASS audit").

usage: audit.py EDIT KERNEL.sass [UNEDITED.sass]

For every remote arrive (SYNCS.ARRIVE.TRANS64.RED*, an arrive on a barrier of the cluster's other CTA) it reports,
over the instruction-level control flow (paths, not lines):
  uncov  STTMs (tcgen05.st) with a path to the arrive avoiding FENCE.VIEW.ASYNC.T (tcgen05.wait::st);
  pend   LDTMs (tcgen05.ld) with a path to the arrive avoiding every instruction that names one of the LDTM's
         destination registers (so the load may still be outstanding when the arrive issues: no scoreboard wait on
         it is forced before the arrive);
  st+    STTMs reachable from the arrive before any wait or the function's end: an mbarrier wait (SYNCS.PHASECHK)
         or a named-barrier sync (BAR.SYNC: the correction warps' per-round barrier with a softmax warp, after
         which their next round's Tensor Memory accesses begin);
  ld+    LDTMs reachable from the arrive likewise (the arrive precedes reads of the same round).
Verdict: EDIT none: PASS iff every remote arrive has uncov 0, pend 0, ld+ 0 and st+ <= 1 (FA4's P1 arrive precedes
the fourth P store, which the elected P2 arrive covers). cal_P: PASS iff exactly two arrives differ from that, each
with st+ >= 3 and uncov 0 (pend may be nonzero: moved above the P stores, the arrive can also precede the use of the
softmax's last load of S, whose columns P overwrites and the leader's next MMA writes: the same hand-off). cal_R: exactly two, each with st+ >= 1 and ld+ >= 1. cal_E: exactly two, each with ld+
>= 1, st+ 0. With UNEDITED.sass it also prints the opcode multiset difference (edited minus unedited).
"""
import collections
import re
import sys

INSN = re.compile(r'^\s+/\*([0-9a-f]{4,})\*/\s+(.*?)\s*;')
GUARD = re.compile(r'^@!?U?P[T0-9]+\s+')
REG = re.compile(r'\bR(\d+)\b')


def parse(path):
    ins = []
    for line in open(path):
        m = INSN.match(line)
        if m:
            ins.append((int(m.group(1), 16), ' '.join(m.group(2).split())))
    return ins


def op(text):
    return GUARD.sub('', text).split()[0]


def guarded(text):
    m = GUARD.match(text)
    return bool(m) and m.group(0).strip() not in ('@PT', '@UPT')


def successors(ins):
    index = {a: i for i, (a, _) in enumerate(ins)}
    succ = []
    for i, (_, text) in enumerate(ins):
        o = op(text)
        nxt = [i + 1] if i + 1 < len(ins) else []
        if o.startswith(('BRX', 'JMX', 'JMP')):
            raise SystemExit(f'indirect branch at {ins[i][0]:#x}: control flow unknown')
        if o.startswith('CALL'):
            succ.append(nxt)
        elif o.startswith('BRA'):
            target = index.get(int(re.findall(r'0x[0-9a-f]+', text)[-1], 16))
            if target is None:
                raise SystemExit(f'branch target unknown at {ins[i][0]:#x}')
            operands = GUARD.sub('', text).split(None, 1)[1].split(',')
            succ.append([target] + (nxt if guarded(text) or len(operands) > 1 else []))
        elif o == 'EXIT' or o.startswith(('BPT', 'RET')):
            succ.append(nxt if guarded(text) else [])
        else:
            succ.append(nxt)
    return succ


def reach(starts, edges, cut):
    seen, todo = set(), [s for i in starts for s in edges[i]]
    while todo:
        i = todo.pop()
        if i in seen:
            continue
        seen.add(i)
        if i not in cut:
            todo.extend(edges[i])
    return seen


def ldtm_regs(text):
    """Destination registers of an LDTM: `LDTM.xN Rb, tmem[..]` writes Rb..Rb+N-1; the reducing form
    `LDTM.STAT.xN.MAX.F32 Rm, Rb, tmem[..]` also writes Rm (RZ: none)."""
    t = GUARD.sub('', text)
    n = int(re.search(r'\.x(\d+)', t.split()[0]).group(1))
    regs = re.findall(r'\b(R\d+|RZ)\b', t.split('tmem')[0])
    if not regs or regs[-1] == 'RZ':
        raise SystemExit(f'LDTM form not understood: {text}')
    b = int(regs[-1][1:])
    out = set(range(b, b + n))
    out |= {int(r[1:]) for r in regs[:-1] if r != 'RZ'}
    return out


def audit(path):
    ins = parse(path)
    succ = successors(ins)
    where = lambda f: {i for i, (_, t) in enumerate(ins) if f(op(t))}
    remote = where(lambda o: o.startswith('SYNCS.ARRIVE') and '.RED' in o)
    sttm, ldtm = where(lambda o: o.startswith('STTM')), where(lambda o: o.startswith('LDTM'))
    waitst = where(lambda o: o.startswith('FENCE.VIEW.ASYNC.T'))
    waits = where(lambda o: o.startswith(('SYNCS.PHASECHK', 'BAR.SYNC')))
    if not (remote and sttm and ldtm and waitst and waits):
        raise SystemExit(f'{path}: an opcode family is missing (UNDECIDED)')
    touch = {}
    for l in ldtm:
        regs = ldtm_regs(ins[l][1])
        touch[l] = {i for i, (_, t) in enumerate(ins) if i != l and regs & {int(x) for x in REG.findall(GUARD.sub('', t))}}
    rows = []
    for r in sorted(remote):
        uncov = sum(1 for s in sttm if r in reach({s}, succ, waitst))
        pend = sum(1 for l in ldtm if r in reach({l}, succ, touch[l]))
        ahead = reach({r}, succ, waits)
        rows.append((ins[r][0], ins[r][1], uncov, pend, len(ahead & sttm), len(ahead & ldtm)))
    return ins, rows


def main():
    edit, path = sys.argv[1], sys.argv[2]
    ins, rows = audit(path)
    print(f'{path}: {len(ins)} instructions, {len(rows)} remote arrives')
    print('  addr    uncov pend st+ ld+  instruction')
    for a, t, u, p, s, l in rows:
        print(f'  {a:#06x} {u:5d} {p:4d} {s:3d} {l:3d}  {t}')
    base = [x for x in rows if x[2] == 0 and x[3] == 0 and x[5] == 0 and x[4] <= 1]
    odd = [x for x in rows if x not in base]
    if edit == 'none':
        ok = not odd
    elif edit == 'cal_P':
        ok = len(odd) == 2 and all(x[4] >= 3 and x[2] == 0 for x in odd)
    elif edit == 'cal_R':
        ok = len(odd) == 2 and all(x[4] >= 1 and x[5] >= 1 for x in odd)
    elif edit == 'cal_E':
        ok = len(odd) == 2 and all(x[5] >= 1 and x[4] == 0 for x in odd)
    else:
        raise SystemExit(f'unknown edit {edit}')
    if len(sys.argv) > 3:
        a = collections.Counter(op(t) for _, t in ins)
        b = collections.Counter(op(t) for _, t in parse(sys.argv[3]))
        d = {k: a[k] - b[k] for k in set(a) | set(b) if a[k] != b[k]}
        print(f'  opcode multiset, edited minus unedited: {d if d else "identical"}')
    print(f'verdict {edit}: {"PASS" if ok else "FAIL"}')
    sys.exit(0 if ok else 1)


if __name__ == '__main__':
    main()
