"""Warp 14, which turns the scales."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from walk import *
B, i, q, j, S, LN = A('B'), A('i'), A('q'), A('j'), A('(sp k t.1 i)'), A('(ln t)')
TB = '{B i : Nat} (hB : B = t.1.val + 148 * i) (hb : B < pairs k)'
C = {3: A('(rows k)'), 4: A('(keys k)'), 6: A('(k.arg 3)'), 7: A('(k.arg 4)'), 19: LN, 478: A('(pairs k)'), 480: A('(k.arg 3)'), 481: A('(k.arg 4)'), 482: A('(rows k - 1)'), 483: LN.mul(16)}
out = []
LNH = ['have hln : ln t < 32 := Nat.mod_lt _ (by decide)']
def ent(e, d): return f'simp only [{d}, turn, only, hE, ↓reduceIte, List.cons_append, List.nil_append, List.append_assoc]'
QS = {484: A('(i / 3 % 2)'), 485: A('(i % 3)')}
KS = lambda x: {486: A(f'({x} / 3 % 2)'), 487: A(f'({x} % 3)')}
for e in (1, 0):
    ov, gl = spans(645, 0, 'B')
    w = Walk(642, {**C, **QS, **KS('j'), 14: B}, over=ov, opts={'gl': gl}, e=bool(e)).run(707)
    out.append(w.theorem(f'w14_head{e}', TB + ' {j : Nat} (hm : m = 5 + 3 * i + 5 * pre k t.1 i)', 'head14 k t.1 e i ++ F', pre=LNH + SPANS + HSP + [ent(e, 'head14')]))
R707 = {**C, **QS, **KS('j'), 14: B + L(148), 518: A('(hi k B - lo k B + 383)'), 526: LN.mul(4)}
for z in (0, 1):
    w = Walk(707, R707, over={707: 1 - z, **splits(709)}).run(714 if z else 634)
    out.append(w.theorem(f'w14_has{z}', TB + ' {j : Nat} ' + ('(hs : 0 < sp k t.1 i)' if z else '(hs : sp k t.1 i = 0)'), 'F', pre=SPANS[:1] + HSP))
for e in (1, 0):
    r = {**C, **QS, 14: B + L(148), 526: LN.mul(4), 553: S, 554: q, 555: A('(j / 3 % 2)'), 556: A('(j % 3)')}
    w = Walk(714, r, over=ring(715, 'j', 714, 718, 719, 716, '(j + 1)', 717), e=bool(e)).run(789)
    out.append(w.theorem(f'w14_split{e}', TB + ' {j q : Nat} (hq : q < sp k t.1 i) (hm : m = 5 + 3 * (i + 1) + 5 * j)', 'split14 e i j ++ F', pre=LNH + [ent(e, 'split14')]))
for last in (0, 1):
    r = {**C, **QS, **KS('(j + 1)'), 14: B + L(148), 526: LN.mul(4), 553: S, 554: q}
    w = Walk(789, r, over={790: last}).run(634 if last else 714)
    out.append(w.theorem(f'w14_turn{last}', TB + ' {j q : Nat} ' + ('(hq : q + 1 = sp k t.1 i)' if last else '(hq : q + 1 < sp k t.1 i)'), 'F', pre=['have hS := sp_small h t.1 i']))
for last in (0, 1):
    w = Walk(634, {**C, **QS, **KS('j'), 14: B + L(148)}, over={**ring(635, 'i', 634, 637, 638, 639, '(i + 1)', 640), 636: last}).run(1846 if last else 642)
    out.append(w.theorem(f'w14_next{last}', TB + ' {j : Nat} ' + ('(hn : pairs k ≤ B + 148)' if last else '(hn : B + 148 < pairs k)'), 'F', pre=['have hsm := small h; have hpp := pairs_eq (k := k)']))
write('Walk14', 'Walk', 'Warp 14: the scales are turned', 'walk14.py', out)
