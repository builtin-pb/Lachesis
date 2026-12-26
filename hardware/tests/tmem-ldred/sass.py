#!/usr/bin/env python3
"""sass.py value|orders SASS: excerpts of `cuobjdump -sass`.
value: each kernel's reducing loads (exit 1 unless every form has its own), then the .x32 max kernels' store, load and fold.
orders: each kernel from the load queued before the question to the next CTA barrier: the Tensor Memory, MMA, commit and barrier
instructions, the shared stores, and whatever first waits on the measured load. SBn: the scoreboard an instruction sets; w: those it waits on."""
import re, subprocess, sys

def parse(path):
    kernels, cur, ins = {}, None, None
    for l in open(path):
        if m := re.match(r'\s*Function : (\S+)', l): cur = kernels.setdefault(m[1], [])
        elif m := re.match(r'\s*/\*[0-9a-f]{4,6}\*/\s+(.*?);\s*/\* 0x[0-9a-f]+ \*/', l): ins = re.sub(r'\s+', ' ', m[1].strip())
        elif (m := re.match(r'\s*/\* (0x[0-9a-f]+) \*/', l)) and ins:   # bits 105-127: stall, yield, write and read scoreboards, wait mask
            c = int(m[1], 16) >> 41
            cur.append((ins, (c >> 5) & 7, [i for i in range(6) if c >> 11 >> i & 1])); ins = None
    return kernels

mode, path = sys.argv[1:]
K = parse(path)
names = dict(zip(K, subprocess.run(['c++filt'], input='\n'.join(K), capture_output=True, text=True).stdout.split('\n')))
if mode == 'value':
    bad = 0
    for k, code in sorted(K.items(), key=lambda x: names[x[0]]):
        op = re.search(r'k<(\w+)>', names[k])[1]; shape, *o = op.split('_')
        ty = {'u': '', 's': '.S32'}.get(o[-1], '.F32')
        mod = f"{o[0].upper()}{'ABS' if 'abs' in o else ''}{ty}{'.NAN' if 'nan' in o else ''}"
        n = shape[1:]
        want = [f'LDTM.STAT.x{n}.{mod}'] if shape[0] == 'x' else [f'LDTM.STAT.16dp32bit_{h}.x{n}.{mod}' for h in ('t0_t15', 't16_t31')]
        got = [i for i, _, _ in code if i.startswith('LDTM')]
        ok = [g.split()[0] for g in got] == want; bad += not ok
        print(f"{op}: {' ; '.join(got)}{'' if ok else '   NOT AS MEANT'}")
    for op in ('x32_max', 'x32_max_abs_nan'):
        code = K[next(k for k in K if f'k<{op}>' in names[k])]
        at = next(n for n, i in enumerate(code) if i[0].startswith('LDTM'))
        print(f'\n{op}, the store of the row, the load, the software fold:')
        st = max(n for n in range(at) if code[n][0].startswith('STTM'))
        for i, s, w in code[st:at + 1] + [c for c in code if c[0].startswith(('FMNMX', 'MNMX'))]: print('   ', i)
    print(f'\nkernels {len(K)}, not as meant {bad}'); sys.exit(bad > 0)
Q = ['LD_ST', 'ST_LD', 'MMA_LD', 'OWN_MMA_LD', 'HAND', 'HAND_NOWAIT', 'HAND_NOUSE', 'LATE']
for k, code in sorted(K.items()):
    q, red = re.search(r'k<\(?i?n?t?\)?(\d), \(?b?o?o?l?\)?(\w+)>', names[k]).groups()
    a = next(n for n, i in enumerate(code) if re.match(r'LDTM\.x32 R\d+, tmem\[UR\d+\+0x80\]', i[0]))
    b = next(n for n in range(a, len(code)) if code[n][0].startswith('BAR.SYNC'))
    ld = next(n for n in range(a + 1, b) if code[n][0].startswith('LDTM')); sb = code[ld][1]
    print(f"{Q[int(q)]}, {'ld.red' if red in ('true', '1') else 'ld'}")
    waited = False
    for n in range(a, b + 1):
        i, s, w = code[n]
        first = n > ld and not waited and sb in w; waited |= first
        if first or re.search(r'(LDTM|STTM|UTC|SYNCS|ST[SL]\b|BAR|MEMBAR)', i):
            print(f"    {i}{f'  SB{s}' if s < 7 else ''}{'  w' + ','.join(map(str, w)) if w else ''}{'   <- the first wait on the load' if first else ''}")
