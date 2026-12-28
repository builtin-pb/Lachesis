"""The warp that multiplies."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from walk import *
OUT = os.path.dirname(D)
P, a, it, LN = Par('P'), A('a'), A('it'), A('(ln t)')
LA, LB = A('(if ln t < 8 then 576 + 512 * ln t else 0)'), A('(if ln t < 8 then 4672 + 1024 * ln t else 0)')
AA = A('(it % 2)')
B0 = {5: A('(k.arg 1)'), 'cnts': None, 11: L(0), 14: L(1), 16: LN, 17: L(4294967293), 416: LA, 419: LB, 421: A('t.1')}
def some(regs, pc):
    r = {q: v for q, v in regs.items() if q in LIVE[pc]}; assert set(r) == LIVE[pc], (pc, LIVE[pc] ^ set(r)); return r
AT = dict(mad=525, loop=526, ld=566, cmp=571, eqs=[574], found=598, out=578, val=dict(found=1, next=0, end=0), reg=dict(G=422, pre=420, it=423, i=427, pre2=420))
rest = search('w1', AT, {**B0, 425: L(0), 424: P}, ' {P : Nat}', [], None)
CMN = {**B0, 420: A('(pre k G)'), 422: A('G'), 423: it, 505: AA.mul(128), 506: Adr(AA.mul(8) + L(213184))}
START = [613, 697, 767, 837, 919]
def quarter(s, e, case):
    """`case`: 0, a tile's first step; 1, its last; 2, any other."""
    u = s % 4; g = f'16 * it + 8 * a + {s}'
    j = L(s) if case == 0 else a.mul(8) + L(s)
    sreg, preg = {0: (425, 424), 1: (425, 424), 2: (578, 581), 3: (635, 638)}[u]
    regs = {**CMN, 507: (L(0) if case == 0 else a.mul(8) + L(s - u))}
    if u == 0: regs.update({425: L(s), 424: P})
    else: regs.update({sreg: L(s - 1), preg: P})
    r = some(regs, START[u])
    over = {}; acc = {}
    if u == 0:
        if case != 0: over[658] = (L(1), '((a_ne ..).trans (ind_one (by omega)))'); over[659] = L(1); over[663] = L(1)
        acc[664] = '(decide_eq_false (by omega))' if case == 0 else '(decide_eq_true (by omega))'
    if u == 3: over[906] = 0 if case == 1 else 1
    w = Walk(START[u], r, m='m', cl='4', over=over, opts={'e': e, 'acc': acc}); w.run(START[u + 1])
    facts = [f'({g}) % 8 = {s} := by omega', f'({g}) / 8 = 2 * it + a := by omega', f'({g}) / 16 = it := by omega', f'({g}) % 4 = {u} := by omega', f"((8 * a + {s} = 15) = {'True' if case == 1 else 'False'}) := {'eq_true' if case == 1 else 'eq_false'} (by omega)", f'({g}) % 16 = 8 * a + {s} := by omega']
    if u: facts.append(f'(({u} : Nat) = 0) = False := eq_false (by decide)')
    pre = ['have hl : ln t < 32 := Nat.mod_lt _ (by decide)'] + [f'have e{i} : {f}' for i, f in enumerate(facts)] + ['simp only [step1b, only, hE, ' + ', '.join(f'e{i}' for i in range(len(facts))) + ', List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]']
    hyp = {0: '(ha : a = 0)', 1: '(ha : a = 1)', 2: '(ha : a < 2)'}[case]
    if case == 2 and s == 0: hyp = '(ha : 0 < a ∧ a < 2)'
    if case == 2 and s == 7: hyp = '(ha : a < 1)'
    hE = ('(hr : t.1.val % 2 = 0) (hE : e) (he : (if W = ln t then 1 else 0) = 1)' if e else '(hE : ¬e) (he : (if W = ln t then 1 else 0) = 0)')
    return w.theorem(f"w1_{s}{'e' if e else 'n'}{'fl'[case] if case < 2 else ''}", f'{{m : Nat}} {{G it a P W : Nat}} {{e : Prop}} [Decidable e] {hE} (hW : W = Elected k t.1 (wp t)) {hyp} (hP : P = (2 * it + a) % 2) (hm : m = 6 + 8 * ({g}) + it)', f'step1b e ({g}) ++ F', pre=pre)
qs = []
for e in (1, 0):
    for s in range(8):
        for c in ([0, 2] if s == 0 else [1, 2] if s == 7 else [2]): qs.append(quarter(s, e, c))
def other():
    out = []
    w = Walk(598, some({**CMN, 425: L(0), 424: P}, 598), m='m', cl='4', over={598: (A('(it / 2)'), '((a_shr_div (P := 2) (by decide)).trans (by omega))'), 599: (A('(4294967295 - it / 2)'), '((a_not ..).trans (by omega))'), 600: (A('(1 - it / 2 % 2)'), '((a_low (k := 1) rfl (by decide)).trans (by omega))'),
        602: (AA.mul(8), '((a_bit (k := 3) rfl (by decide)).trans (by omega))'), 610: (AA.mul(128), '((a_bit (k := 7) rfl (by decide)).trans (by omega))')})
    w.run(613)
    out.append(w.theorem('w1_open', '{m q : Nat} {G it P : Nat} (hb : it < 2 ^ 24)', '⟨1, q, m, .wait (temptyAt (it % 2)) (odd (it / 2)) .relaxed .cluster⟩ :: ⟨1, q + 2, m, .fence .tcAfter⟩ :: F'))
    for s in (3, 7):
        for last in ((0, 1) if s == 7 else (0,)):
            w = Walk(919, some({**CMN, 692: L(s), 695: P, 507: A('v')}, 919), m='m', cl='4', over={926: last, 522: (it + L(1), '((a_add ..).trans (by omega))'), 523: 0}); w.run(525 if last else 613)
            out.append(w.theorem(f"w1_{'leave' if last else 'again%d' % s}", '{m : Nat} {G it P v : Nat} (hP : P < 2) ' + ('(hv : v = 12) (hb : it < 2 ^ 24) (hG : G < 32)' if last else '(hv : v < 12)'), 'F'))
    w = Walk(499, some({q: v for q, v in B0.items() if q not in (418, 421, 423)} | {3: A('t.1'), 10: L(2621440)}, 499), m='m', cl='4', over={508: (A('(if ln t < 8 then 1 else 0)'), '(ltIf (by omega) (by decide))'), 511: (LA, '(selIf (Nat.add_comm _ _))'), 514: (LB, '(selIf (Nat.add_comm _ _))')})
    w.run(525)
    out.append(w.theorem('w1_enter', '{m : Nat}', 'F', pre=['have hl : ln t < 32 := Nat.mod_lt _ (by decide)']).replace('(h : Setup k d)', '(h : Setup k d) (hr : t.1.val % 2 = 0)'))
    w = Walk(578, {14: L(1), 423: it}, m='6 + 129 * it', cl='4', over={
        578: (A('(it / 2)'), '((a_shr_div (P := 2) (by decide)).trans (by omega))'),
        579: (A('(4294967295 - it / 2)'), '((a_not ..).trans (by omega))'),
        580: (A('(1 - it / 2 % 2)'), '((a_low (k := 1) rfl (by decide)).trans (by omega))'),
        582: (AA.mul(8), '((a_bit (k := 3) rfl (by decide)).trans (by omega))'),
        589: (A('((it + 1) / 2)'), '((a_shr_div (P := 2) (by decide)).trans (by omega))'),
        590: (A('(4294967295 - (it + 1) / 2)'), '((a_not ..).trans (by omega))'),
        591: (A('(1 - (it + 1) / 2 % 2)'), '((a_low (k := 1) rfl (by decide)).trans (by omega))'),
        593: (A('((it + 1) % 2)').mul(8), '((a_bit (k := 3) rfl (by decide)).trans (by omega))')})
    w.run(1730)
    out.append(w.theorem('w1_drain', '{it : Nat} (hb : it < 2 ^ 24)', 'tail1 it ++ F', pre=['simp only [tail1, List.cons_append, List.nil_append]']))
    return out
T = lambda t: HEAD % ('Walk', t, 'walk1.py')
for i, (x, y) in enumerate([(0, 5), (5, 10), (10, 15), (15, 20)]): open(OUT + f'/Walk1{"abcd"[i]}.lean', 'w').write(T('A step of the warp that multiplies') + '\n'.join(qs[x:y]) + TAIL)
open(OUT + '/Walk1.lean', 'w').write(T('The warp that multiplies: its tiles') + '\n'.join(rest + other()) + TAIL)
