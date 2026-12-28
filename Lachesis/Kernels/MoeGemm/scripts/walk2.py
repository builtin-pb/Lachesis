"""The warp that turns the scales."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from walk import *
OUT = os.path.dirname(D)
P, a, it, LN = Par('P'), A('a'), A('it'), A('(ln t)')
B0 = {0: A('(t.1 % 2)'), 5: A('(k.arg 1)'), 'cnts': None, 14: L(2), 16: LN, 17: L(4294967294), 762: A('t.1'), 763: LN.mul(16), 821: L(10000000), 818: Adr(L(0)), 856: L(0)}
def some(regs, pc):
    r = {q: v for q, v in regs.items() if q in LIVE[pc]}; assert set(r) == LIVE[pc], (pc, LIVE[pc] ^ set(r)); return r
AT = dict(mad=940, loop=941, ld=981, cmp=986, eqs=[1743], found=988, out=1733, val=dict(found=0, next=1, end=1), reg=dict(G=765, pre=764, it=766, i=769, pre2=764))
rest = search('w2', AT, {**B0, 768: L(0), 767: P}, ' {P : Nat}', [], None)
def loop(s0):
    g = lambda s: f'56 * it + 8 * a + {s}'
    r = some({**B0, 764: A('(pre k G)'), 765: A('G'), 766: it, 768: L(s0), 767: P, 816: a.mul(8) + L(s0)}, 989)
    w = Walk(989, r, m='m', cl='4', over={}); w.run(1084)
    facts = []
    for i in range(4):
        s = s0 + i
        facts += [f'({g(s)}) % 8 = {s} := by omega', f'({g(s)}) / 8 = 7 * it + a := by omega', f'({g(s)}) / 4 = 14 * it + 2 * a + {s // 4} := by omega', f'({g(s)} + 3) / 4 = 14 * it + 2 * a + {(s + 3) // 4} := by omega', f"((({g(s)}) % 4 = 0) = {'True' if s % 4 == 0 else 'False'}) := {'eq_true' if s % 4 == 0 else 'eq_false'} (by omega)"]
    pre = ['have hl : ln t < 32 := Nat.mod_lt _ (by decide)'] + [f'have e{i} : {f}' for i, f in enumerate(facts)] + ['simp only [step2, ' + ', '.join(f'e{i}' for i in range(len(facts))) + ', List.cons_append, List.nil_append, List.append_assoc, ↓reduceIte]']
    F = ' ++ ('.join(f'step2 t.1 ({g(s0 + i)})' for i in range(4)) + ' ++ F)))'
    return w.theorem(f'w2_loop{s0}', f'{{m : Nat}} {{G it a P : Nat}} (ha : a < 7) (hP : P = (7 * it + a) % 2) (hm : m = 6 + 2 * (14 * it + 2 * a + {s0 // 4}))', F, pre=pre)
def turn():
    out = []
    for last in (0, 1):
        w = Walk(1084, some({**B0, 764: A('(pre k G)'), 765: A('G'), 766: it, 768: A('s'), 767: P, 816: A('v')}, 1084), m='m', cl='4', over={1084: last, 939: (it + L(1), '((a_add ..).trans (by omega))')}); w.run(940 if last else 989)
        out.append(w.theorem(f"w2_{'leave' if last else 'again'}", '{m : Nat} {G it s P v : Nat} ' + ('(hv : v = 56) (hb : it < 2 ^ 24)' if last else '(hv : v < 56)'), 'F'))
    w = Walk(988, some({**B0, 764: A('(pre k G)'), 765: A('G'), 766: it, 768: L(0), 767: P}, 988), m='m', cl='4'); w.run(989)
    out.append(w.theorem('w2_place', '{m : Nat} {G it P : Nat}', 'F'))
    return out
open(OUT + '/Walk2.lean', 'w').write(HEAD % ('Walk', 'The warp that turns the scales', 'walk2.py') + '\n'.join(rest + [loop(0), loop(4)] + turn()) + TAIL)
