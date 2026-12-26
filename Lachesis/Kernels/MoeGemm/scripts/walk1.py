"""The warp that multiplies."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from walk import *
OUT = os.path.dirname(D)
P, a, it, LN = Par('P'), A('a'), A('it'), A('(ln t)')
LA, LB = A('(if ln t < 8 then 576 + 512 * ln t else 0)'), A('(if ln t < 8 then 4672 + 1024 * ln t else 0)')
AA = A('(it % 2)')
B0 = {0: L(0), 5: A('(k.arg 1)'), 11: A('(k.arg 0)'), 12: L(0), 15: L(1), 17: LN, 18: L(4294967293), 377: LA, 380: LB, 383: A('t.1')}
def some(regs, pc):
    r = {q: v for q, v in regs.items() if q in LIVE[pc]}; assert set(r) == LIVE[pc], (pc, LIVE[pc] ^ set(r)); return r
AT = dict(head=487, loop=490, ld=492, cmp=497, eqs=[500], found=516, out=504, val=dict(found=1, next=0, end=0), reg=dict(I=381, G=386, pre=382, it=387, i=389, pre2=382))
rest = search('w1', AT, {**B0, 384: L(0), 385: P, 381: A('I')}, ' {P : Nat}', [], None)
CMN = {**B0, 382: A('(pre k G)'), 386: A('G'), 387: it, 420: AA.mul(128), 421: Adr(AA.mul(8) + L(213184))}
START = [531, 615, 685, 755, 837]
def quarter(s, e, case):
    """`case`: 0, a tile's first step; 1, its last; 2, any other."""
    u = s % 4; g = f'56 * it + 8 * a + {s}'
    j = L(s) if case == 0 else a.mul(8) + L(s)
    sreg, preg = {0: (384, 385), 1: (384, 385), 2: (493, 496), 3: (550, 553)}[u]
    regs = {**CMN, 422: (L(0) if case == 0 else a.mul(8) + L(s - u))}
    if u == 0: regs.update({384: L(s), 385: P})
    else: regs.update({sreg: L(s - 1), preg: P})
    if u: regs.update({423: L(0)}) if False else None
    r = some(regs, START[u])
    over = {}; acc = {}
    if u == 0:
        if case != 0: over[576] = (L(1), '((a_ne ..).trans (ind_one (by omega)))'); over[577] = L(1); over[581] = L(1)
        acc[582] = '(decide_eq_false (by omega))' if case == 0 else '(decide_eq_true (by omega))'
    if u == 3: over[824] = 0 if case == 1 else 1
    w = Walk(START[u], r, m='m', cl='4', over=over, opts={'e': e, 'acc': acc}); w.run(START[u + 1])
    facts = [f'({g}) % 8 = {s} := by omega', f'({g}) / 8 = 7 * it + a := by omega', f'({g}) / 56 = it := by omega', f'({g}) % 4 = {u} := by omega', f"((8 * a + {s} = 55) = {'True' if case == 1 else 'False'}) := {'eq_true' if case == 1 else 'eq_false'} (by omega)", f'({g}) % 56 = 8 * a + {s} := by omega']
    if u: facts.append(f'(({u} : Nat) = 0) = False := eq_false (by decide)')
    pre = ['have hl : ln t < 32 := Nat.mod_lt _ (by decide)'] + [f'have e{i} : {f}' for i, f in enumerate(facts)] + ['simp only [step1b, only, hE, ' + ', '.join(f'e{i}' for i in range(len(facts))) + ', List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]']
    hyp = {0: '(ha : a = 0)', 1: '(ha : a = 6)', 2: '(ha : a < 7)'}[case]
    if case == 2 and s == 0: hyp = '(ha : 0 < a ∧ a < 7)'
    if case == 2 and s == 7: hyp = '(ha : a < 6)'
    hE = ('(hr : t.1.val % 2 = 0) (hE : e) (he : (if W = ln t then 1 else 0) = 1)' if e else '(hE : ¬e) (he : (if W = ln t then 1 else 0) = 0)')
    return w.theorem(f"w1_{s}{'e' if e else 'n'}{'fl'[case] if case < 2 else ''}", f'{{m : Nat}} {{G it a P W : Nat}} {{e : Prop}} [Decidable e] {hE} (hW : W = Elected k t.1 (wp t)) {hyp} (hP : P = (7 * it + a) % 2) (hm : m = 6 + 8 * ({g}) + it)', f'step1b e ({g}) ++ F', pre=pre)
qs = []
for e in (1, 0):
    for s in range(8):
        for c in ([0, 2] if s == 0 else [1, 2] if s == 7 else [2]): qs.append(quarter(s, e, c))
def other():
    out = []
    w = Walk(516, some({**CMN, 384: L(0), 385: P}, 516), m='m', cl='4', over={516: (A('(it / 2)'), '((a_shr_div (P := 2) (by decide)).trans (by omega))'), 517: (A('(4294967295 - it / 2)'), '((a_not ..).trans (by omega))'), 518: (A('(1 - it / 2 % 2)'), '((a_low (k := 1) rfl (by decide)).trans (by omega))'),
        520: (AA.mul(8), '((a_bit (k := 3) rfl (by decide)).trans (by omega))'), 528: (AA.mul(128), '((a_bit (k := 7) rfl (by decide)).trans (by omega))')})
    w.run(531)
    out.append(w.theorem('w1_open', '{m q : Nat} {G it P : Nat} (hb : it < 2 ^ 24)', '⟨1, q, m, .wait (temptyAt (it % 2)) (odd (it / 2)) .cluster⟩ :: ⟨1, q + 1, m, .fence .tcAfter⟩ :: F'))
    for last in (0, 1):
        w = Walk(837, some({**CMN, 607: L(7) if last else A('s'), 610: P, 422: A('v')}, 837) if last else some({**CMN, 607: A('s'), 610: P, 422: A('v')}, 837), m='m', cl='4', over={}) if False else None
    for s in (3, 7):
        for last in ((0, 1) if s == 7 else (0,)):
            w = Walk(837, some({**CMN, 607: L(s), 610: P, 422: A('v')}, 837), m='m', cl='4', over={844: last}); w.run(487 if last else 531)
            out.append(w.theorem(f"w1_{'leave' if last else 'again%d' % s}", '{m : Nat} {G it P v : Nat} (hP : P < 2) ' + ('(hv : v = 52)' if last else '(hv : v < 52)'), 'F'))
    for z in (0, 1):
        I_ = A('I') if z else L(4294967295)
        w = Walk(504, some({**B0, 381: I_}, 504), m='m', cl='4', over={504: (L(0), '(ltS (by omega))'), 506: (A('(I / 2)'), '((a_shr_div (P := 2) (by decide)).trans (by omega))'), 507: (A('(I / 2 % 2)'), '((a_low (k := 1) rfl (by decide)).trans (by omega))'), 509: (A('(I % 2)').mul(8), '((a_bit (k := 3) rfl (by decide)).trans (by omega))')} if z else {})
        w.run(1451)
        out.append(w.theorem(f'w1_drain{z}', '{m q : Nat} {I : Nat} (hb : I < 2 ^ 24)' if z else '{m : Nat}', '⟨1, q, m, .wait (temptyAt (I % 2)) (odd (I / 2 + 1)) .cluster⟩ :: F' if z else 'F'))
    w = Walk(465, some({q: v for q, v in B0.items() if q not in (377, 380, 383)} | {3: A('t.1'), 10: L(2621440)}, 465), m='m', cl='4', over={474: (A('(if ln t < 8 then 1 else 0)'), '(ltIf (by omega) (by decide))'), 477: (LA, '(selIf (Nat.add_comm _ _))'), 480: (LB, '(selIf (Nat.add_comm _ _))')})
    w.run(487)
    out.append(w.theorem('w1_enter', '{m : Nat}', 'F', pre=['have hl : ln t < 32 := Nat.mod_lt _ (by decide)']).replace('Go k d t (n +', 'Go k d t (n +').replace('(h : Setup k d)', '(h : Setup k d) (hr : t.1.val % 2 = 0)'))
    w = Walk(465, some({0: L(1), 5: A('(k.arg 1)'), 11: A('(k.arg 0)'), 12: L(1), 15: L(1), 17: LN, 18: L(4294967293), 3: A('t.1'), 10: L(2621440)}, 465), m='m', cl='4'); w.run(1451)
    out.append(w.theorem('w1_skip', '{m : Nat}', 'F'))
    return out
T = lambda t: HEAD % ('Walk', t, 'walk1.py')
for i, (x, y) in enumerate([(0, 5), (5, 10), (10, 15), (15, 20)]): open(OUT + f'/Walk1{"abcd"[i]}.lean', 'w').write(T('A step of the warp that multiplies') + '\n'.join(qs[x:y]) + TAIL)
open(OUT + '/Walk1.lean', 'w').write(T('The warp that multiplies: its tiles') + '\n'.join(rest + other()) + TAIL)
