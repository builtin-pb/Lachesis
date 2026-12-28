"""The warp that turns the scales."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from walk import *
OUT = os.path.dirname(D)
P, a, it, LN = Par('P'), A('a'), A('it'), A('(ln t)')
B0 = {0: A('(t.1 % 2)'), 5: A('(k.arg 1)'), 'cnts': None, 14: L(2), 16: LN, 17: L(4294967294), 760: A('t.1'), 761: LN.mul(16), 819: L(10000000), 816: Adr(L(0)), 854: L(0)}
def some(regs, pc):
    r = {q: v for q, v in regs.items() if q in LIVE[pc]}; assert set(r) == LIVE[pc], (pc, LIVE[pc] ^ set(r)); return r
AT = dict(mad=938, loop=939, ld=979, cmp=984, eqs=[1740], found=986, out=1730, val=dict(found=0, next=1, end=1), reg=dict(G=763, pre=762, it=764, i=767, pre2=762))
rest = search('w2', AT, {**B0, 766: L(0), 765: P}, ' {P : Nat}', [], None)
def loop(s0):
    g = lambda s: f'16 * it + 8 * a + {s}'
    r = some({**B0, 762: A('(pre k G)'), 763: A('G'), 764: it, 766: L(s0), 765: P, 814: a.mul(8) + L(s0)}, 987)
    w = Walk(987, r, m='m', cl='4', over={}); w.run(1082)
    facts = []
    for i in range(4):
        s = s0 + i
        facts += [f'({g(s)}) % 8 = {s} := by omega', f'({g(s)}) / 8 = 2 * it + a := by omega', f'({g(s)}) / 4 = 4 * it + 2 * a + {s // 4} := by omega', f'({g(s)} + 3) / 4 = 4 * it + 2 * a + {(s + 3) // 4} := by omega', f"((({g(s)}) % 4 = 0) = {'True' if s % 4 == 0 else 'False'}) := {'eq_true' if s % 4 == 0 else 'eq_false'} (by omega)"]
    pre = ['have hl : ln t < 32 := Nat.mod_lt _ (by decide)'] + [f'have e{i} : {f}' for i, f in enumerate(facts)] + ['simp only [step2, ' + ', '.join(f'e{i}' for i in range(len(facts))) + ', List.cons_append, List.nil_append, List.append_assoc, ↓reduceIte]']
    F = ' ++ ('.join(f'step2 t.1 ({g(s0 + i)})' for i in range(4)) + ' ++ F)))'
    return w.theorem(f'w2_loop{s0}', f'{{m : Nat}} {{G it a P : Nat}} (ha : a < 2) (hP : P = (2 * it + a) % 2) (hm : m = 6 + 2 * (4 * it + 2 * a + {s0 // 4}))', F, pre=pre)
def turn():
    out = []
    for last in (0, 1):
        w = Walk(1082, some({**B0, 762: A('(pre k G)'), 763: A('G'), 764: it, 766: A('s'), 765: P, 814: A('v')}, 1082), m='m', cl='4', over={1082: last, 937: (it + L(1), '((a_add ..).trans (by omega))')}); w.run(938 if last else 987)
        out.append(w.theorem(f"w2_{'leave' if last else 'again'}", '{m : Nat} {G it s P v : Nat} ' + ('(hv : v = 16) (hb : it < 2 ^ 24)' if last else '(hv : v < 16)'), 'F'))
    w = Walk(986, some({**B0, 762: A('(pre k G)'), 763: A('G'), 764: it, 766: L(0), 765: P}, 986), m='m', cl='4'); w.run(987)
    out.append(w.theorem('w2_place', '{m : Nat} {G it P : Nat}', 'F'))
    return out
open(OUT + '/Walk2.lean', 'w').write(HEAD % ('Walk', 'The warp that turns the scales', 'walk2.py') + '\n'.join(rest + [loop(0), loop(4)] + turn()) + TAIL)
