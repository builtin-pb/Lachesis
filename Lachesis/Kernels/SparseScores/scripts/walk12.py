"""Warp 12, which has the queries, the weights and all scales copied."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from walk import *
B, i, q, j, S = A('B'), A('i'), A('q'), A('j'), A('(sp k t.1 i)')
TB = '{B i : Nat} (hB : B = t.1.val + 148 * i) (hb : B < pairs k)'
P = 4398046511104
C = {3: A('(rows k)'), 4: A('(keys k)'), 6: A('(k.arg 3)'), 7: A('(k.arg 4)'), 281: A('(pairs k)'), 283: A('(k.arg 3)'), 284: A('(k.arg 4)'), 285: A('(rows k - 1)'), 289: L(2359296 + P), 293: L(2097152 + P), 297: L(3145728 + P), 301: L(2883584 + P)}
out = []
def ent(e, d): return f'simp only [{d}, only, hE, ↓reduceIte, List.cons_append, List.nil_append, List.append_assoc]'
QS = {302: A('(i / 3 % 2)'), 303: A('(i % 3)')}
KS = lambda x: {304: A(f'({x} / 3 % 2)'), 305: A(f'({x} % 3)')}
flip = lambda x: (A(f'(1 - {x} / 3 % 2)'), '(a_flip (by omega) (by decide))')
for e in (1, 0):
    ov, gl = spans(407, 0, 'B'); ov[442] = flip('i')
    w = Walk(404, {**C, **QS, **KS('j'), 14: B}, over=ov, opts={'gl': gl}, e=bool(e)).run(475)
    out.append(w.theorem(f'w12_head{e}', TB + ' {j : Nat} (hm : m = 4 + 3 * i + 2 * pre k t.1 i)', 'head12 k t.1 e i ++ F', pre=SPANS + HSP + [ent(e, 'head12')]))
R475 = {**C, **QS, **KS('j'), 14: B + L(148), 334: A('(lo k B)'), 336: A('(hi k B - lo k B + 383)')}
for z in (0, 1):
    w = Walk(475, R475, over={475: 1 - z, **splits(477)}).run(482 if z else 396)
    out.append(w.theorem(f'w12_has{z}', TB + ' {j : Nat} ' + ('(hs : 0 < sp k t.1 i)' if z else '(hs : sp k t.1 i = 0)'), 'F', pre=SPANS[:1] + HSP))
KEY = ['have hsm := small h; have hkey := key_lt h hq; rw [← hB] at hkey; have h4 : lo k B % 4 = 0 := by rw [lo_eq]; omega']
for e in (1, 0):
    r = {**C, **QS, 14: B + L(148), 334: A('(lo k B)'), 372: S, 373: q, 374: A('(j / 3 % 2)'), 375: A('(j % 3)')}
    w = Walk(482, r, over={**ring(483, 'j', 482, 486, 487, 484, '(j + 1)', 485), 496: flip('j')}, e=bool(e)).run(525)
    out.append(w.theorem(f'w12_split{e}', TB + ' {j q : Nat} (hq : q < sp k t.1 i) (hm : m = 4 + 3 * (i + 1) + 2 * j)', 'split12 e i j ++ F', pre=KEY + [ent(e, 'split12')]))
for last in (0, 1):
    r = {**C, **QS, **KS('(j + 1)'), 14: B + L(148), 334: A('(lo k B)'), 372: S, 373: q}
    w = Walk(525, r, over={526: last}).run(396 if last else 482)
    out.append(w.theorem(f'w12_turn{last}', TB + ' {j q : Nat} ' + ('(hq : q + 1 = sp k t.1 i)' if last else '(hq : q + 1 < sp k t.1 i)'), 'F', pre=['have hS := sp_small h t.1 i']))
for last in (0, 1):
    w = Walk(396, {**C, **QS, **KS('j'), 14: B + L(148)}, over={**ring(397, 'i', 396, 399, 400, 401, '(i + 1)', 402), 398: last}).run(1846 if last else 404)
    out.append(w.theorem(f'w12_next{last}', TB + ' {j : Nat} ' + ('(hn : pairs k ≤ B + 148)' if last else '(hn : B + 148 < pairs k)'), 'F', pre=['have hsm := small h; have hpp := pairs_eq (k := k)']))
write('Walk12', 'Walk', 'Warp 12: the copies of the queries, the weights and the scales', 'walk12.py', out)
