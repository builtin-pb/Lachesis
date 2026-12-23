"""The tensor-refill SASS check, on `cuobjdump -sass` of the cubin a row runs.
Usage: python3 -I -B audit.py FILE.sass KEY=VALUE...
parse, op, guarded, successors and reach are ../cta2-pair/audit.py's. Offsets into shared memory:
EMPTY 0x10000, FULL 0x10008, GO 0x10010, ACK 0x10020. The refill is UTMALDG (two: A, then B), the paired MMA UTCHMMA.2CTA,
the commit UTCBAR, a wait SYNCS.PHASECHK, a remote arrive SYNCS.ARRIVE*.RED. Statements over every path of the control flow:
1 two UTMALDG.2D.MULTICAST.2CTA, neither guarded; every path from the cluster barrier that publishes the allocation, or from
  the second copy (the last trial's), to the first passes a query of the row's barrier (EMPTY; GO with WAIT 2; also ACK
  with ORDERED 1);
2 such a query reaches a copy only over the edge its own answer takes when true: with those edges removed and the other
  queries of that barrier cut, no copy is reachable (the copies issue after the wait loop's exit);
3 WAIT 0: every path from an EMPTY query of the loader to a copy passes CCTL.IVALL; WAIT 1: none passes one, or a MEMBAR;
  PFENCE 1: every such path passes FENCE.VIEW.ASYNC.S (the proxy fence); else none passes one;
4 FENCES 1: every path from a FULL query to an MMA passes a MEMBAR; FENCES 0: no such path passes one;
5 every path from a commit to an MMA passes a FULL query, but with WAIT 2 and LATE > 0 (the commit to GO precedes the
  last MMAs); CPQ > 0: UTCCP copies lie between two MMAs, with no commit between them and the last one but GO's;
6 WAIT 2, LATE 0: some path from a commit to a remote arrive passes no query (GO at the commit's issue); WAIT 0, 1: none.
PASS, FAIL or UNDECIDED on the first line; exit 0, 1, 3.
"""
import re, sys

INSN = re.compile(r'\s*/\*([0-9a-f]{4,})\*/\s+(.*?)\s*;\s*/\* (0x[0-9a-f]{16}) \*/')
GUARD = re.compile(r'^@!?U?P[T0-9]+\s+')


def parse(path, name='probe'):
    ins, seen = [], False
    for line in open(path):
        m = re.match(r'\s*Function : (\S+)', line)
        if m:
            seen = m.group(1) == name
            continue
        m = INSN.match(line)
        if m and seen:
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
            return None
        if o.startswith('CALL'):
            succ.append(nxt)
        elif o.startswith('BRA'):
            target = index.get(int(re.findall(r'0x[0-9a-f]+', text)[-1], 16))
            if target is None:
                return None
            operands = GUARD.sub('', text).split(None, 1)[1].split(',')
            conditional = guarded(text) or len(operands) > 1
            succ.append([target] + (nxt if conditional else []))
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


def main(argv):
    defs = {'WAIT': '0', 'FENCES': '0', 'ORDERED': '0', 'DIVERT': '0', 'LATE': '0', 'PFENCE': '0', 'RELAY': '0', 'CPQ': '0'}
    defs.update(a.split('=', 1) for a in argv[2:])
    ins = parse(argv[1])
    succ = successors(ins) if ins else None
    if succ is None:
        print('sass_check=UNDECIDED no function or an indirect branch')
        return 3
    texts = [t for _, t in ins]
    ops = [op(t) for t in texts]
    where = lambda f: {i for i, o in enumerate(ops) if f(o)}
    copies = sorted(where(lambda o: o.startswith('UTMALDG')))
    mma = where(lambda o: re.match(r'UTC\w*MMA', o))
    commit = where(lambda o: o.startswith('UTCBAR'))
    wait = where(lambda o: o.startswith('SYNCS.PHASECHK'))
    remote = where(lambda o: o.startswith('SYNCS.ARRIVE') and '.RED' in o)
    cctl = where(lambda o: o == 'CCTL.IVALL')
    membar = where(lambda o: o.startswith('MEMBAR'))
    cgabar = where(lambda o: o.startswith('UCGABAR_WAIT'))
    at = lambda off: {i for i in wait if re.search(r'\+0x%x\]' % off, texts[i])}
    empty, full, go, ack = at(0x10000), at(0x10008), at(0x10010), at(0x10020)
    if defs['RELAY'] != '0':  # rank 1's loader waits GO, rank 0's EMPTY: a query of either is the row's
        empty, go = empty | go, set()
    mine = go if defs['WAIT'] == '2' else empty
    checks = []
    if not (len(copies) == 2 and mma and commit and full and mine and cgabar):
        print(f'sass_check=UNDECIDED copies={len(copies)} mma={len(mma)} commit={len(commit)} full={len(full)} '
              f'mine={len(mine)} cgabar={len(cgabar)}')
        return 3
    first, last = copies
    start = {min(cgabar)}
    checks.append((all(ops[c] == 'UTMALDG.2D.MULTICAST.2CTA' and not guarded(texts[c]) for c in copies),
                   'both copies are unguarded UTMALDG.2D.MULTICAST.2CTA'))
    for name, s in [('EMPTY' if mine is empty else 'GO', mine)] + ([('ACK', ack)] if defs['ORDERED'] == '1' else []):
        checks.append((bool(s) and first not in reach(start | {last}, succ, s) and last not in reach(start, succ, {first}),
                       f'every path publishing barrier or last copy -> first copy passes a query of {name}'))
        ok = True
        for w in s:
            p = re.search(r'\b(U?P\d)\b', GUARD.sub('', texts[w])).group(1)
            edges = list(succ)
            for i, t in enumerate(texts):
                g = re.match(r'@(!?)(U?P\d)\s+BRA', t)
                if g and g.group(2) == p:
                    target, nxt = succ[i]
                    edges[i] = [target] if g.group(1) else [nxt]  # the edge taken when p is false
            if set(copies) & reach({w}, edges, s):
                ok = False
        checks.append((ok, f'a query of {name} reaches a copy only over its true answer\'s branch edge'))
    loader = {w for w in mine if first in reach({w}, succ, mine)}
    if defs['WAIT'] == '0':
        checks.append((first not in reach(loader, succ, cctl), 'the wait\'s CCTL.IVALL lies on every path to the copy'))
    elif defs['WAIT'] == '1':
        back = {i for i in cctl | membar if i in reach(loader, succ, {first}) and first in reach({i}, succ, mine)}
        checks.append((not back, 'no CCTL.IVALL or MEMBAR between the wait and the copy'))
    pf = where(lambda o: o == 'FENCE.VIEW.ASYNC.S')
    if defs['PFENCE'] == '1' or defs['RELAY'] != '0':
        checks.append((defs['RELAY'] != '0' or first not in reach(loader, succ, pf), 'every path wait -> copy passes FENCE.VIEW.ASYNC.S' + (
            ' (RELAY: not checked, read the listing)' if defs['RELAY'] != '0' else '')))
    else:
        between = {i for i in pf if i in reach(loader, succ, {first}) and first in reach({i}, succ, mine)}
        checks.append((not between, 'no FENCE.VIEW.ASYNC.S between the wait and the copy'))
    if defs['FENCES'] == '1':
        checks.append((not (mma & reach(full, succ, membar)), 'every path FULL query -> MMA passes a MEMBAR'))
    else:
        between = {i for i in membar if i in reach(full, succ, mma) and mma & reach({i}, succ, full)}
        checks.append((not between, 'no MEMBAR between the FULL wait and the MMAs'))
    if defs['LATE'] == '0' or defs['WAIT'] != '2':
        checks.append((not (mma & reach(commit, succ, full)), 'every path commit -> MMA passes a FULL query'))
    else:
        checks.append((len(commit) == 2 and bool(mma & reach({min(commit)}, succ, full | commit)),
                       'two commits, MMAs between the first (GO) and the second (EMPTY)'))
    if defs['CPQ'] != '0':
        cp = where(lambda o: o.startswith('UTCCP'))
        checks.append((bool(cp) and bool(cp & reach(mma, succ, full)) and bool(mma & reach(cp, succ, full | commit)),
                       f'{len(cp)} static UTCCP, after an MMA and before an MMA of the same trial'))
    early = bool(remote & reach(commit, succ, wait))
    if defs['WAIT'] != '2' or defs['LATE'] != '0':
        checks.append((not early, 'no remote arrive after a commit before a wait'))
    else:
        checks.append((early, 'GO is arrived on after the commit with no wait between'))
    verdict = 'PASS' if all(ok for ok, _ in checks) else 'FAIL'
    print(f'sass_check={verdict}')
    for ok, text in checks:
        print(f'  {"ok  " if ok else "FAIL"} {text}')
    print(f'  static MMAs {len(mma)}, commits {len(commit)}; the loader\'s loop, from its query to its second copy:')
    lo = max(w for w in mine if w < first)
    for i in range(lo, last + 2):
        print(f'  {ins[i][0]:04x} {texts[i]}')
    return 0 if verdict == 'PASS' else 1


if __name__ == '__main__':
    sys.exit(main(sys.argv))
