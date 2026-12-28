"""The elected lane that relays the local FULL completion to the leader."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from walk import *
OUT = os.path.dirname(D)
P, a, it = Par('P'), A('a'), A('it')
B0 = {'cnts': None, 14: L(1), 903: A('t.1')}
AT = dict(mad=1101, loop=1102, ld=1142, cmp=1147, eqs=[1745], found=1149, out=1730, val=dict(found=0, next=1, end=1), reg=dict(G=904, pre=902, it=905, i=908, pre2=902))
rest = search('wR', AT, {**B0, 907: L(0), 906: P}, ' {P : Nat}', [], None)
CMN = {**B0, 902: A('(pre k G)'), 904: A('G'), 905: it, 906: P}

def loop(s0):
    g = lambda s: f'16 * it + 8 * a + {s}'
    w = Walk(1150, {**CMN, 907: L(s0), 955: a.mul(8) + L(s0)}, m='7', cl='4')
    w.run(1206)
    facts = []
    for s in range(s0, s0 + 4):
        facts += [f'({g(s)}) % 8 = {s} := by omega', f'({g(s)}) / 8 = 2 * it + a := by omega']
    pre = [f'have e{i} : {f}' for i, f in enumerate(facts)] + ['simp only [stepR, ' + ', '.join(f'e{i}' for i in range(len(facts))) + ', List.cons_append, List.nil_append, List.append_assoc]']
    F = ' ++ ('.join(f'stepR t.1 ({g(s)})' for s in range(s0, s0 + 4)) + ' ++ F)))'
    return w.theorem(f'wR_loop{s0}', '{G it a P : Nat} (ha : a < 2) (hP : P = (2 * it + a) % 2)', F, pre=pre)

def turn():
    out = []
    for last in (0, 1):
        w = Walk(1206, {**CMN, 907: A('s'), 955: A('v')}, m='7', cl='4', over={1206: last, 1100: (it + L(1), '((a_add ..).trans (by omega))')})
        w.run(1101 if last else 1150)
        out.append(w.theorem('wR_leave' if last else 'wR_again', '{G it s P v : Nat} ' + ('(hv : v = 16) (hb : it < 2 ^ 24)' if last else '(hv : v < 16)'), 'F'))
    w = Walk(1149, {**CMN, 907: L(0)}, m='7', cl='4'); w.run(1150)
    out.append(w.theorem('wR_place', '{G it P : Nat}', 'F'))
    return out

def enter(e):
    w = Walk(499, {5: A('(k.arg 1)'), 'cnts': None, 11: L(1), 14: L(1), 16: A('(ln t)'), 17: L(4294967293), 3: A('t.1'), 10: L(2621440)}, m='6', cl='4', opts={'e': e})
    w.run(1101 if e else 1730)
    return w.theorem('wR_enter' if e else 'wR_skip', f'{{W : Nat}} (he : (if W = ln t then 1 else 0) = {e}) (hW : W = Elected k t.1 (wp t))', '⟨0, 52, 6, .elect 1088⟩ :: F')

open(OUT + '/WalkR.lean', 'w').write(HEAD % ('Walk', 'The relay of FULL completions', 'walkr.py') + '\n'.join(rest + [loop(0), loop(4)] + turn() + [enter(1), enter(0)]) + TAIL)
