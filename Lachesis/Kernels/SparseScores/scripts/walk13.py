"""Warps 12 and 13, which have the copies made."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from walk import *
B, i, q, j, S = A('B'), A('i'), A('q'), A('j'), A('(sp k t.1 i)')
TB = '{B i : Nat} (hB : B = t.1.val + 148 * i) (hb : B < pairs k)'
P = 4398046511104
R1 = A('(rows k - 1)')
COM = {3: A('(rows k)'), 4: A('(keys k)'), 6: A('(k.arg 3)'), 7: A('(k.arg 4)'), 14: B}
def flat(e, yes, no): return yes if e else no
# ---- warp 13
def r13(at, B=B, i=i, j=None, q=None):
    r = {**COM, 14: B, 86: A('(pairs k)'), 88: A('(k.arg 3)'), 89: A('(k.arg 4)'), 90: R1, 94: L(2621440 + P)}
    return r
out = []
def ent(e): return 'simp only [%s, only, hE, ↓reduceIte, List.cons_append, List.nil_append, List.append_assoc]'
NXT = lambda x: A(f'({x} + 148)')
# head: 533 -> 531 (no split) or 567
for z in (0, 1):
    ov, gl = spans(536, 0, 'B'); ov[560] = 1 - z
    if z: ov.update(splits(562))
    w = Walk(533, {**r13(0), 95: A('(j / 3 % 2)'), 96: A('(j % 3)')}, over=ov, opts={'gl': gl}).run(567 if z else 531)
    out.append(w.theorem(f'w13_head{z}', TB + ' {j : Nat} ' + ('(hs : 0 < sp k t.1 i)' if z else '(hs : sp k t.1 i = 0)'), 'F', pre=SPANS + HSP))
KEY = ['have hsm := small h; have hkey := key_lt h hq; rw [← hB] at hkey; have h4 : lo k B % 4 = 0 := by rw [lo_eq]; omega']
for e in (1, 0):
    r = {**r13(0), 14: B + L(148), 432: A('(lo k B)'), 437: S, 438: q, 439: A('(j / 3 % 2)'), 440: A('(j % 3)')}
    w = Walk(567, r, over={**ring(568, 'j', 567, 571, 572, 569, '(j + 1)', 570), 581: (A('(1 - j / 3 % 2)'), '(a_flip (by omega) (by decide))')}, e=bool(e)).run(608)
    out.append(w.theorem(f'w13_split{e}', TB + ' {j q : Nat} (hq : q < sp k t.1 i) (hm : m = 5 + 2 * j)', 'split13 e i j ++ F', pre=KEY + [ent(e) % 'split13']))
for last in (0, 1):
    r = {**r13(0), 14: B + L(148), 432: A('(lo k B)'), 437: S, 438: q, 95: A('((j + 1) / 3 % 2)'), 96: A('((j + 1) % 3)')}
    w = Walk(608, r, over={609: last}).run(531 if last else 567)
    out.append(w.theorem(f'w13_turn{last}', TB + ' {j q : Nat} ' + ('(hq : q + 1 = sp k t.1 i)' if last else '(hq : q + 1 < sp k t.1 i)'), 'F', pre=['have hsm := small h; have hkey := key_lt h (q := q) (i := i) (c := t.1) (by omega); rw [← hB] at hkey; have hS := sp_small h t.1 i']))
for last in (0, 1):
    r = {**r13(0), 14: B + L(148), 95: A('(j / 3 % 2)'), 96: A('(j % 3)')}
    w = Walk(531, r, over={531: last}).run(1846 if last else 533)
    out.append(w.theorem(f'w13_next{last}', TB + ' {j : Nat} ' + ('(hn : pairs k ≤ B + 148)' if last else '(hn : B + 148 < pairs k)'), 'F', pre=['have hsm := small h; have hpp := pairs_eq (k := k)']))
write('Walk13', 'Walk', 'Warp 13: the copies of the keys', 'walk13.py', out)
