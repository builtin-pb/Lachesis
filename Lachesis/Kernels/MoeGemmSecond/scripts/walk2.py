"""The warp that turns the scales."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from walk import *
OUT = os.path.dirname(D)
it, LN = A('it'), A('(ln t)')
B0 = {0: A('(t.1 % 2)'), 5: A('(k.arg 1)'), 11: A('(k.arg 0)'), 15: L(2), 17: LN, 18: L(4294967294), 673: A('t.1'), 676: Adr(LN.mul(16)), 681: Adr(LN.mul(16) + L(204800)), 682: Adr(LN.mul(16) + L(208896))}
def some(regs, pc):
    r = {q: v for q, v in regs.items() if q in LIVE[pc]}; assert set(r) == LIVE[pc], (pc, LIVE[pc] ^ set(r)); return r
AT = dict(head=858, loop=861, ld=863, cmp=868, eqs=[871], found=875, out=1527, val=dict(found=1, next=0, end=0), reg=dict(I=680, G=683, pre=679, it=684, i=686, pre2=679))
rest = search('w2', AT, B0, '', [], None)
CUT = [875, 932, 988, 1017, 1045]
def quarter(z, r):
    g = lambda s: f'16 * it + {s}'
    w = Walk(CUT[z], r, m='m', cl='4', over={}); w.run(CUT[z + 1])
    facts = []
    for i in range(4):
        s = 4 * z + i
        facts += [f'({g(s)}) % 8 = {s % 8} := by omega', f'({g(s)}) / 8 = 2 * it + {s // 8} := by omega', f'({g(s)}) / 4 = 4 * it + {z} := by omega', f'({g(s)} + 3) / 4 = 4 * it + {(s + 3) // 4} := by omega', f"((({g(s)}) % 4 = 0) = {'True' if s % 4 == 0 else 'False'}) := {'eq_true' if s % 4 == 0 else 'eq_false'} (by omega)"] + ([f'(4 * it + {z}) % 4 = {z} := by omega'] if i == 0 else [])
    pre = ['have hl : ln t < 32 := Nat.mod_lt _ (by decide)'] + [f'have e{i} : {f}' for i, f in enumerate(facts)] + ['simp only [step2, pick, ' + ', '.join(f'e{i}' for i in range(len(facts))) + ', List.getD_cons_zero, List.getD_cons_succ, List.cons_append, List.nil_append, List.append_assoc, ↓reduceIte]']
    F = ' ++ ('.join(f'step2 t.1 ({g(4 * z + i)})' for i in range(4)) + ' ++ F)))'
    return w.theorem(f'w2_quarter{z}', f'{{m : Nat}} {{G it : Nat}} (hm : m = 6 + 2 * (4 * it + {z}))', F, pre=pre), w.r
r = some({**B0, 679: A('(pre k G)'), 683: A('G'), 684: it}, 875)
qs = []
for z in range(4):
    q, r = quarter(z, r); qs.append(q)
w = Walk(1045, r, m='m', cl='4'); w.run(858)
rest.append(w.theorem('w2_leave', '{m : Nat} {G it : Nat}', 'F'))
open(OUT + '/Walk2.lean', 'w').write(HEAD % ('Walk', 'The warp that turns the scales', 'walk2.py') + '\n'.join(rest + qs) + TAIL)
