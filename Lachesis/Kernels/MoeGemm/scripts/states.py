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
VARS = ['G', 'it', 'i', 'I', 'P', 'rk', 'μ', 'ρ', 'X', 'Y', 'a', 'w', 'v']
def ab(name, key, sub=()):
    b = ST[key]
    for x, y in sub:
        assert x in b, (name, x); b = b.replace(x, y)
    vs = [v for v in VARS if re.search(r'(?<![\w.])' + v + r'(?![\w])', b)]
    return f"abbrev {name} {{k : KLaunch}} (t : Thread k){' (' + ' '.join(vs) + ' : Nat)' if vs else ''} : Regs :=\n  {b}\n"
o = [ab('b0_197', ('w0_head', 'G')), ab('b0_205', ('w0_next', 'G')), ab('b0_257', ('w0_place', 'G')), ab('b0_360', ('w0_loop0_0', 'G'), [('(0, 0)', '(0, rk)')]), ab('b0_275', ('w0_end', 'C')),
     ab('b0_495', ('w0_loop4_0', 'C'), [('(0, 0)', '(0, rk)')]),
     ab('b1_527', ('w1_head', 'G')), ab('b1_528', ('w1_next', 'G')), ab('b1_600', ('w1_open', 'G')), ab('b1_615', ('w1_0e', 'G')), ab('b1_580', ('w1_end', 'C')),
     ab('b2_940', ('w2_head', 'G')), ab('b2_941', ('w2_next', 'G')), ab('b2_988', ('w2_place', 'G')), ab('b2_989', ('w2_loop0', 'G')),
     ab('b2_1084', ('w2_loop4', 'C')), ab('b1_921', ('w1_7e', 'C')),
     ab('bR_1103', ('wR_head', 'G')), ab('bR_1104', ('wR_next', 'G')), ab('bR_1151', ('wR_place', 'G')), ab('bR_1152', ('wR_loop0', 'G')), ab('bR_1208', ('wR_loop4', 'C')),
     ab('b3_1251', ('w3_head', 'G')), ab('b3_1259', ('w3_next', 'G')), ab('b3_1311', ('w3_place', 'G'))]
open(OUT + '/States.lean', 'w').write('''import Kernels.MoeGemm.Walk

/-! # The registers at the heads of the text's loops

Written by `scripts/states.py`. -/

namespace Lachesis.MoeGemm
open Front Flow

''' + '\n'.join(o) + '\nend Lachesis.MoeGemm\n')
