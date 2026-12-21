#!/usr/bin/env python3
"""T1670: per kernel of a cuobjdump -sass listing, the memory, fence, barrier, clock and branch instructions (addresses
and encodings dropped); then each row's difference from its placement's and flood's question row Q, registers and
constants masked. Usage: excerpts.py <test.sass> [kernel-substring ...]"""
import difflib, re, sys
KEEP = re.compile(r'\b(STS|LDS|LDG|STG|LD|ST|MEMBAR|FENCE|SYNCS|CCTL|BAR|BRA|EXIT|CS2R|ERRBAR|CGAERRBAR|NOP|ATOMS|RED)\b')
funcs, cur = {}, None
for line in open(sys.argv[1]):
    m = re.search(r'Function : (\S+)', line)
    if m: cur = m.group(1); funcs[cur] = []; continue
    m = re.match(r'\s*/\*([0-9a-f]{4})\*/\s+(.*?)\s*;', line)
    if cur and m and KEEP.search(m.group(2)): funcs[cur].append((m.group(1), m.group(2)))
for f in funcs:  # trailing padding NOPs
    while funcs[f] and funcs[f][-1][1] == 'NOP': funcs[f].pop()
want = sys.argv[2:]
for f, ins in funcs.items():
    if want and not any(w in f for w in want): continue
    print(f'== {f}'); print('\n'.join(f'{a}  {i}' for a, i in ins)); print()
mask = lambda ins: [re.sub(r'\bU?R\d+\b|\bU?P\d\b|0x[0-9a-f]+', '#', i) for _, i in ins]
print('== difference from Q (- in Q only, + in the row only)')
for f in sorted(funcs):
    m = re.match(r'_Z4(kcta|kclu)ILi(\d)ELi(\d)E', f)
    q = '_Z4%sILi0ELi%sE' % (m.group(1), m.group(3))
    qf = next(g for g in funcs if g.startswith(q))
    d = [l for l in difflib.unified_diff(mask(funcs[qf]), mask(funcs[f]), lineterm='', n=0) if l[:1] in '+-' and l[:3] not in ('+++', '---')]
    print(f'{m.group(1)} F={"QNRT"[int(m.group(2))]} FL={m.group(3)}: {"; ".join(d) if d else "identical"}')
