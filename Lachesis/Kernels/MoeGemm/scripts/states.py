"""The registers at the heads of the loops, named, from the walks' statements."""
import re, os
OUT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
ST = {}
for f in ['Walk0a', 'Walk0b', 'WalkS', 'Walk1', 'Walk2', 'Walk3', 'Walk1a', 'Walk1b', 'Walk3a', 'Walk3c', 'Walk3e']:
    s = open(f'{OUT}/{f}.lean').read()
    for m in re.finditer(r'^theorem (\w+) \(h : Setup k d\)(.*?)\n    \(cont : (.*?)\) :\n    (Go.*?) := by', s, re.M | re.S):
        for side, x in (('C', m.group(3)), ('G', m.group(4))):
            i = x.find('['); d = 0
            for j in range(i, len(x)):
                d += {'[': 1, ']': -1}.get(x[j], 0)
                if d == 0: break
            ST[m.group(1), side] = x[i:j + 1]
VARS = ['G', 'it', 'i', 'I', 'P', 'rk', 'μ', 'ρ', 'X', 'Y', 'a', 'w', 'v']
def ab(name, key, sub=()):
    b = ST[key]
    for x, y in sub:
        assert x in b, (name, x); b = b.replace(x, y)
    vs = [v for v in VARS if re.search(r'(?<![\w.])' + v + r'(?![\w])', b)]
    return f"abbrev {name} {{k : KLaunch}} (t : Thread k){' (' + ' '.join(vs) + ' : Nat)' if vs else ''} : Regs :=\n  {b}\n"
o = [ab('b0_164', ('w0_head', 'G')), ab('b0_172', ('w0_next', 'G')), ab('b0_186', ('w0_place', 'G')), ab('b0_210', ('w0_loop0_0', 'G'), [('[(0, 0)', '[(0, rk)'), ('(12, 0)', '(12, rk)')]), ab('b0_385', ('w0_end', 'C')),
     ab('b0_379', ('w0_loop4_0', 'C'), [('(0, 0)', '(0, rk)'), ('(12, 0)', '(12, rk)')]),
     ab('b1_487', ('w1_head', 'G')), ab('b1_490', ('w1_next', 'G')), ab('b1_516', ('w1_open', 'G')), ab('b1_531', ('w1_0e', 'G')), ab('b1_504', ('w1_end', 'C')),
     ab('b2_856', ('w2_head', 'G')), ab('b2_859', ('w2_next', 'G')), ab('b2_868', ('w2_place', 'G')), ab('b2_869', ('w2_loop0', 'G')),
     ab('b2_965', ('w2_loop4', 'C')), ab('b1_837', ('w1_7e', 'C')),
     ab('b3_1008', ('w3_head', 'G')), ab('b3_1016', ('w3_next', 'G')), ab('b3_1030', ('w3_place', 'G'))]
open(OUT + '/States.lean', 'w').write('''import Kernels.MoeGemm.Walk

/-! # The registers at the heads of the text's loops

Written by `scripts/states.py`. -/

namespace Lachesis.MoeGemm
open Front Flow

''' + '\n'.join(o) + '\nend Lachesis.MoeGemm\n')
