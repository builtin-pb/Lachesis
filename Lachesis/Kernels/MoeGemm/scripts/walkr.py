"""The elected lane that relays the local FULL completion to the leader."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from walk import *
OUT = os.path.dirname(D)
P, a, it = Par('P'), A('a'), A('it')
B0 = {'cnts': None, 14: L(1), 905: A('t.1')}
AT = dict(mad=1103, loop=1104, ld=1144, cmp=1149, eqs=[1748], found=1151, out=1733, val=dict(found=0, next=1, end=1), reg=dict(G=906, pre=904, it=907, i=910, pre2=904))
rest = search('wR', AT, {**B0, 909: L(0), 908: P}, ' {P : Nat}', [], None)
CMN = {**B0, 904: A('(pre k G)'), 906: A('G'), 907: it, 908: P}

def loop(s0):
    g = lambda s: f'56 * it + 8 * a + {s}'
    w = Walk(1152, {**CMN, 909: L(s0), 957: a.mul(8) + L(s0)}, m='7', cl='4')
    w.run(1208)
    facts = []
    for s in range(s0, s0 + 4):
        facts += [f'({g(s)}) % 8 = {s} := by omega', f'({g(s)}) / 8 = 7 * it + a := by omega']
    pre = [f'have e{i} : {f}' for i, f in enumerate(facts)] + ['simp only [stepR, ' + ', '.join(f'e{i}' for i in range(len(facts))) + ', List.cons_append, List.nil_append, List.append_assoc]']
    F = ' ++ ('.join(f'stepR t.1 ({g(s)})' for s in range(s0, s0 + 4)) + ' ++ F)))'
    return w.theorem(f'wR_loop{s0}', '{G it a P : Nat} (ha : a < 7) (hP : P = (7 * it + a) % 2)', F, pre=pre)

def turn():
    out = []
    for last in (0, 1):
        w = Walk(1208, {**CMN, 909: A('s'), 957: A('v')}, m='7', cl='4', over={1208: last, 1102: (it + L(1), '((a_add ..).trans (by omega))')})
        w.run(1103 if last else 1152)
        out.append(w.theorem('wR_leave' if last else 'wR_again', '{G it s P v : Nat} ' + ('(hv : v = 56) (hb : it < 2 ^ 24)' if last else '(hv : v < 56)'), 'F'))
    w = Walk(1151, {**CMN, 909: L(0)}, m='7', cl='4'); w.run(1152)
    out.append(w.theorem('wR_place', '{G it P : Nat}', 'F'))
    return out

def enter(e):
    w = Walk(501, {5: A('(k.arg 1)'), 'cnts': None, 11: L(1), 14: L(1), 16: A('(ln t)'), 17: L(4294967293), 3: A('t.1'), 10: L(2621440)}, m='6', cl='4', opts={'e': e})
    w.run(1103 if e else 1733)
    return w.theorem('wR_enter' if e else 'wR_skip', f'{{W : Nat}} (he : (if W = ln t then 1 else 0) = {e}) (hW : W = Elected k t.1 (wp t))', '⟨0, 52, 6, .elect 1090⟩ :: F')

open(OUT + '/WalkR.lean', 'w').write(HEAD % ('Walk', 'The relay of FULL completions', 'walkr.py') + '\n'.join(rest + [loop(0), loop(4)] + turn() + [enter(1), enter(0)]) + TAIL)
