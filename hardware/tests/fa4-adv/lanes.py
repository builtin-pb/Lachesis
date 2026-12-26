# lanes.py: list, per softmax path of kernels/in-scope/fa4-1cta.ptx, the score columns whose exponential is the
# FMA-emulated ex2 (clamped by max.f32 ..., 0fC2FE0000 = -127) rather than ex2.approx.ftz.f32.
# usage: python3 -I lanes.py <fa4-1cta.ptx>
# A path is a run of 64 `fma.rn.f32x2` (x = s*c + offset for 128 columns), each followed by the `mov.b64` that unpacks
# its two columns; the next 700 lines are searched for the instruction consuming each column's x.
import re, sys

L = open(sys.argv[1]).read().split('\n')
xs = []
for n, l in enumerate(L):
    m = re.search(r'fma\.rn\.f32x2\s+%rd(\d+), %rd(\d+), %rd(\d+), %rd(\d+);', l)
    if m and n + 1 < len(L):
        m2 = re.search(r'mov\.b64\s+\{%r(\d+), %r(\d+)\}, %rd' + m.group(1) + ';', L[n + 1])
        if m2:
            xs.append((n + 1, int(m2.group(1)), int(m2.group(2))))
runs, cur = [], []
for x in xs:
    if cur and x[0] - cur[-1][0] > 6:
        runs.append(cur)
        cur = []
    cur.append(x)
runs.append(cur)
for r in runs:
    if len(r) != 64:  # an isolated packed FMA elsewhere (the emulated ex2's own polynomial)
        continue
    col = {}
    for k, (_, a, b) in enumerate(r):
        col[a], col[b] = 2 * k, 2 * k + 1
    hw, em = [], []
    for l in L[r[-1][0]:r[-1][0] + 700]:
        m = re.search(r'ex2\.approx\.ftz\.f32\s+%r\d+, %r(\d+);', l)
        if m and int(m.group(1)) in col:
            hw.append(col[int(m.group(1))])
        m = re.search(r'max\.f32\s+%r\d+, %r(\d+), 0fC2FE0000;', l)
        if m and int(m.group(1)) in col:
            em.append(col[int(m.group(1))])
    print('path at line', r[0][0], 'hardware', len(hw), 'emulated', len(em), 'columns', sorted(em))
