"""values.py FILE...: how multimem.ld_reduce.add rounds (T1859), from the bits the harness prints. bf16 results are placed against the
exact sum: `down` and `up` are its two neighbours toward and away from zero, `nearest` the one round-to-nearest-even gives."""
import struct, sys
from collections import Counter
from fractions import Fraction as Q
from itertools import permutations
f32 = lambda b: struct.unpack('<f', struct.pack('<I', b))[0]
f64 = lambda b: struct.unpack('<d', struct.pack('<Q', b))[0]
def unit(q, p):                                          # the unit in the last place of p bits at q
    e = 0
    while abs(q) >= Q(2) ** (e + 1): e += 1
    while abs(q) < Q(2) ** e: e -= 1
    return Q(2) ** (e - p + 1)
def near(q, p):
    if q == 0: return q
    u = unit(q, p); return round(q / u) * u              # Fraction rounds ties to even
def fold(xs, p):
    s = xs[0]
    for x in xs[1:]: s = near(s + x, p)
    return s
for path in sys.argv[1:]:
    c, group, worst = Counter(), {}, Q(0)
    for line in open(path):
        w = line.split()
        if w[:1] == ['in']:
            if w[1:3] == ['0', '0']: group = {}
            group.setdefault(w[1], []).append([int(x, 16) for x in w[3:]])
        elif w[:1] == ['out']:
            if w[2] != '0': c['GPUs disagree'] += w[3:] != first[w[1]]; continue
            if w[1] == '0': first = {}
            first[w[1]] = w[3:]; v = group[w[1]]; got = [int(x, 16) for x in w[3:]]; c['sums'] += 1
            for name, xs, g, p in (('f32', [Q(f32(x[0])) for x in v], Q(f32(got[0])), 24), ('f64', [Q(f64(x[2])) for x in v], Q(f64(got[3])), 53)):
                c[name + ' not the exact sum, nearest'] += g != near(sum(xs), p)
                c[name + ' not nearest at each step, in any order'] += g not in {fold(q, p) for q in permutations(xs)}
            xs = [Q(f32(x[1] << 16)) for x in v]; q = sum(xs)
            c['bf16 .acc::f32 changes the result'] += got[1] != got[2]
            if q == 0: continue
            u, r = unit(q, 8), [Q(f32(h << 16)) for h in (got[1] >> 16, got[1] & 0xffff)]
            c['bf16 halves differ'] += r[0] != r[1]
            for g in r:
                d = abs(g - q) / u; worst = max(worst, d); c['bf16 halves'] += 1
                c['bf16 half not nearest'] += g != near(q, 8); c['bf16 half off by a unit or more'] += d >= 1
    print(path.split('/')[-1], '; '.join(f'{k}: {n}' for k, n in c.items()), f'; worst bf16 error {float(worst):.4f} units')
