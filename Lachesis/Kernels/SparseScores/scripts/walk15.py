"""Warp 15's elected lane, which multiplies."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from walk import *
B, i, q, j, S = A('B'), A('i'), A('q'), A('j'), A('(sp k t.1 i)')
TB = '{B i : Nat} (hB : B = t.1.val + 148 * i) (hb : B < pairs k)'
C = {3: A('(rows k)'), 4: A('(keys k)'), 6: A('(k.arg 3)'), 7: A('(k.arg 4)'), 102: A('v102'), 111: A('(pairs k)'), 113: A('(k.arg 3)'), 114: A('(k.arg 4)'), 115: A('(rows k - 1)'), 116: L(384), 117: L(396), 118: L(128), 119: L(256), 122: L(64), 125: L(3136)}
out = []
def ent(d): return f'simp only [{d}, third, hs, hx1, hx2, ↓reduceIte, List.cons_append, List.nil_append, List.append_assoc]'
XS = ['have hx1 : ((1 : Nat) = 0) = False := by decide', 'have hx2 : ((2 : Nat) = 0) = False := by decide']
QS = {127: A('(i / 3 % 2)'), 128: A('(i % 3)')}
KS = lambda x: {129: A(f'({x} / 3 % 2)'), 130: A(f'({x} % 3)'), 126: A(f'({x} % 2)')}
end = {}
for z in (0, 1):
    ov, gl = spans(184, 0, 'B'); ov.update(splits(228)); ov[217] = 1 - z
    cp = {227: ('(sfq_desc (s := i % 3) (by omega))', '12352 + 32 * (i % 3)', '196608 + 512 * (i % 3)', '384 + 4 * (i % 3)')}
    w = Walk(182, {**C, **QS, **KS('j'), 14: B}, over=ov, opts={'gl': gl, 'cp': cp}).run(241 if z else 355); end[z] = dict(w.r)
    out.append(w.theoremV(f'w15_head{z}', TB + ' {j : Nat} (hm : m = 5) ' + ('(hz0 : 0 < sp k t.1 i)' if z else '(hz0 : sp k t.1 i = 0)'), 'head15 k t.1 i ++ F',
        pre=SPANS + HSP + [('have hs : (sp k t.1 i = 0) = False := eq_false (by omega)' if z else 'have hs : (sp k t.1 i = 0) = True := eq_true hz0'), ent('head15').replace('third, ', '').replace('hx1, hx2, ', '')]))
R = dict(end[1])
r = {**R, 126: A('(j % 2)'), 184: q, 185: A('(j / 3 % 2)'), 186: A('(j % 3)')}
SK = '(j % 3)'
cp = {pc: (f'(sfk_desc (s := j % 3) (a := {a}) (by omega) (by omega))', f'12448 + 96 * (j % 3) + 32 * {a}', f'198144 + 1536 * (j % 3) + 512 * {a}', f'{396 + 4 * a} + 12 * (j % 3)') for a, pc in enumerate((265, 272, 279))}
mma = {pc: (g, x) for g, ps in enumerate(((285, 291, 297, 303), (312, 316, 320, 324), (333, 337, 341, 345))) for x, pc in enumerate(ps)}
w = Walk(241, r, over={**ring(242, 'j', 241, 245, 246, 243, '(j + 1)', 244), 255: (A('((j + 1) % 2)'), 'pa_flip')}, opts={'cp': cp, 'mma': mma, 'sq': '(i % 3)', 'sk': SK}).run(350)
out.append(w.theoremV('w15_split', '{B i : Nat} {j q : Nat} (hm : m = 5)', 'split15 i j ++ F', pre=XS + [ent('split15').replace('hs, ', '')], heart=4000000))
for last in (0, 1):
    r = {**R, 126: A('((j + 1) % 2)'), 184: q, 129: A('((j + 1) / 3 % 2)'), 130: A('((j + 1) % 3)')}
    w = Walk(350, r, over={351: 1 - last}).run(355 if last else 241)
    out.append(w.theoremV(f'w15_turn{last}', '{B i : Nat} {j q : Nat} ' + ('(hq : q + 1 = sp k t.1 i)' if last else '(hq : q + 1 < sp k t.1 i)'), 'F', pre=['have hS := sp_small h t.1 i']))
for last in (0, 1):
    r = {**{a: v for a, v in end[0].items()}}
    w = Walk(355, r, over={**ring(356, 'i', 355, 361, 362, 363, '(i + 1)', 364), 360: 1 - last}).run(1846 if last else 182)
    out.append(w.theoremV(f'w15_next{last}', '{B i : Nat} (hb : B < pairs k) {j : Nat} (hm : m = 5) ' + ('(hn : pairs k ≤ B + 148)' if last else '(hn : B + 148 < pairs k)'), 'tail15 k t.1 i ++ F', pre=['have hsm := small h; have hpp := pairs_eq (k := k)', 'simp only [tail15, List.cons_append, List.nil_append]']))
write('Walk15', 'Walk', 'Warp 15: the products', 'walk15.py', out)
