"""The registers at the heads of the loops, named, from the walks' statements."""
import re, os
OUT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ST = {}
for f in ['Walk0a', 'Walk0b', 'WalkS', 'WalkR', 'Walk1', 'Walk2', 'Walk3', 'Walk1a', 'Walk1b', 'Walk3a', 'Walk3c', 'Walk3e']:
    s = open(f'{OUT}/{f}.lean').read()
    for m in re.finditer(r'^theorem (\w+) \(h : Setup k d\)(.*?)\n    \(cont : (.*?)\) :\n    (Go.*?) := by', s, re.M | re.S):
        for side, x in (('C', m.group(3)), ('G', m.group(4))):
            i = re.search(r'\[|\((?=\(\d+, [^\n]*:: cnts k\))', x).start(); d = 0
            for j in range(i, len(x)):
                d += {'[': 1, '(': 1, ']': -1, ')': -1}.get(x[j], 0)
                if d == 0: break
            ST[m.group(1), side] = x[i:j + 1]
VARS = ['G', 'it', 'i', 'I', 'P', 'rk', 'μ', 'ρ', 'ω', 'X', 'Y', 'a', 'w', 'v']
def ab(name, key, sub=()):
    b = ST[key]
    for x, y in sub:
        assert x in b, (name, x); b = b.replace(x, y)
    vs = [v for v in VARS if re.search(r'(?<![\w.])' + v + r'(?![\w])', b)]
    return f"abbrev {name} {{k : KLaunch}} (t : Thread k){' (' + ' '.join(vs) + ' : Nat)' if vs else ''} : Regs :=\n  {b}\n"
o = [ab('b0_197', ('w0_head', 'G')), ab('b0_205', ('w0_next', 'G')), ab('b0_257', ('w0_place', 'G')), ab('b0_358', ('w0_loop0_0', 'G'), [('(0, 0)', '(0, rk)')]), ab('b0_274', ('w0_end', 'C')),
     ab('b0_493', ('w0_loop4_0', 'C'), [('(0, 0)', '(0, rk)')]),
     ab('b1_525', ('w1_head', 'G')), ab('b1_526', ('w1_next', 'G')), ab('b1_598', ('w1_open', 'G')), ab('b1_613', ('w1_0e', 'G')), ab('b1_578', ('w1_end', 'C')),
     ab('b2_938', ('w2_head', 'G')), ab('b2_939', ('w2_next', 'G')), ab('b2_986', ('w2_place', 'G')), ab('b2_987', ('w2_loop0', 'G')),
     ab('b2_1082', ('w2_loop4', 'C')), ab('b1_919', ('w1_7e', 'C')),
     ab('bR_1101', ('wR_head', 'G')), ab('bR_1102', ('wR_next', 'G')), ab('bR_1149', ('wR_place', 'G')), ab('bR_1150', ('wR_loop0', 'G')), ab('bR_1206', ('wR_loop4', 'C')),
     ab('b3_1249', ('w3_head', 'G')), ab('b3_1257', ('w3_next', 'G')), ab('b3_1309', ('w3_place', 'G'))]
open(OUT + '/States.lean', 'w').write('''import Kernels.MoeGemmSecond.Walk

/-! # The registers at the heads of the text's loops

Written by `scripts/states.py`. -/

namespace Lachesis.MoeGemmSecond
open Front Flow

''' + '\n'.join(o) + '\nend Lachesis.MoeGemmSecond\n')
