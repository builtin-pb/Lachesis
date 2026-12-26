"""The first lines, which every thread goes through, up to its warp's loop."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from walk import *
B = A('t.1.val')
out = []
INITS = [(203520 + 8 * s + 24 * x, c) for s in range(3) for x, c in enumerate((2, 1, 416))] + [(203592 + 8 * s + 24 * x, c) for s in range(3) for x, c in enumerate((2, 1, 1))] + [(203664 + 8 * g + 24 * x, c) for g in range(3) for x, c in enumerate((1, 128))]
il = '[' + ', '.join(f'⟨0, {4 + n}, 2, .init {o} {c}⟩' for n, (o, c) in enumerate(INITS)) + ']'
R1 = (A('(rows k - 1)'), '((a_add ..).trans (by omega))')
def pr(p): return {p: (A('(rows k + 1)'), '((a_add ..).trans (by omega))'), p + 1: (A('(pairs k)'), '((a_shr_div (P := 2) (by decide)).trans (by omega))')}
PRE = ['have hsm := small h; have hpp := pairs_eq (k := k); have hc := h.cta t; have hptr : ptrAt = 203712 := rfl; have hln : ln t = t.2.val % 32 := rfl']
def one(name, w, z, stop, e=None, spec={}, warp=None):
    """Warp `w` (a number, or the letter for one below 12); `z`: is there a task?"""
    sym = w == 'w'; wv = A('w') if sym else L(w)
    ov = {13: (wv, '((a_shr_div (P := 32) (by decide)).trans (by omega))'), **spec}
    if sym:
        ov.update({16: 0, 18: 1, 109: 1, 116: 1, 119: (L(0), '((a_gts ..).trans (ind_zero (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)))'), 121: 0, 123: 0, 795: 0, 800: 1 - z,
            804: (A('w').mul(2097152), '((a_shl (P := 2097152) (by decide)).trans (by omega))'), 805: (A('(w % 4)').mul(2097152), '(warpBits w (by omega))'), 806: A('w').mul(32), 807: A('(w / 4)'), 808: R1, **pr(798)})
        for x in range(7): ov[817 + x] = (A('(w % 4)').mul(2097152) + A('(w / 4)').mul(128) + L(16 * (x + 1)), f'((a_orLow (n := 7) (z := 16384 * (w % 4) + w / 4) (by omega) (by decide) (by omega)).trans (by omega))')
    elif w == 12: ov.update({370: 1 - z, 374: R1, **pr(368)})
    elif w == 13: ov.update({128: 1 - z, 132: R1, **pr(126)})
    elif w == 14: ov.update({618: (L(1), '((a_eq ..).trans (ind_one (by omega)))'), 623: 1 - z, 627: R1, **pr(621)})
    else: ov.update({149: (L(1), '((a_eq ..).trans (ind_one (by omega)))'), 162: 1 - (z or 0), 166: R1, 167: (L(384), '((a_add ..).trans (by omega))'), 168: (L(396), '((a_add ..).trans (by omega))'), 169: (L(128), '((a_add ..).trans (by omega))'), 170: (L(256), '((a_add ..).trans (by omega))'), **pr(160)})
    W_ = Walk(0, {0: B, 1: A('t.2.val'), 2: A('(ln t)')}, over=ov, e=e).run(stop)
    bind = ('{w : Nat} (hw : t.2.val / 32 = w) (hw12 : w < 12)' if sym else f'(hw : t.2.val / 32 = {w})') + ' (hm : m = 0)' + ('' if z is None else ' (hb : t.1.val < pairs k)' if z else ' (hb : pairs k ≤ t.1.val)')
    pre = list(PRE)
    if sym: pre.append('have h13 : (w = 13) = False := eq_false (by omega)'); pre.append('have h14 : (w = 14) = False := eq_false (by omega)'); pre.append('have h15 : (w = 15) = False := eq_false (by omega)'); pre.append('have h12 : (12 ≤ w) = False := eq_false (by omega)')
    ent = 'simp only [start, h13, h14, h15, h12, or_self, ↓reduceIte, List.append_nil, List.cons_append, List.nil_append]' if sym else None
    if not sym:
        E = [f'⟨0, 0, 0, .shfl 14 (fun _ => {w}) 0⟩']
        if w == 13: E.append('⟨0, 1, 1, .elect 49⟩')
        if w == 13 and e: E += il[1:-1].replace('⟩, ', '⟩;; ').split(';; ') + ['⟨0, 40, 2, .fence (.restricted .mbarInit)⟩']
        d = int(w == 13)
        E.append(f'⟨0, 50, {1 + d}, .wbar 108⟩')
        if w == 14: E.append('⟨0, 51, 2, .alloc 114⟩')
        d2 = 3 if w in (13, 14) else 2
        E += [f'⟨0, 52, {d2}, .bar 115 0 0⟩', f'⟨0, 53, {d2 + 1}, .regs 118⟩']
        if w == 14: E.append('⟨0, 54, 5, .ptr⟩')
        if w == 15: E += ['⟨0, 54, 4, .ptr⟩', '⟨0, 55, 4, .elect 155⟩']
        pre.append(f'have hst : start {w} e = [{", ".join(E)}] := by ' + ('unfold start only; simp only [hE, ↓reduceIte]; rfl' if w == 13 else 'rfl'))
        ent = 'rw [hst]; simp only [List.cons_append, List.nil_append]'
    if e is None or stop == 182: bind = '{e : Prop} [Decidable e] ' + bind
    th = W_.theoremV(name, bind, f'start {w} e ++ F', pre=pre + [ent], heart=4000000, start=True) if stop == 182 else W_.theorem(name, bind, f'start {w} e ++ F', pre=pre + [ent], heart=4000000)
    out.append(th)
for z in (0, 1):
    one(f's0_{z}', 'w', z, 827 if z else 1838)
    one(f's12_{z}', 12, z, 404 if z else 1846)
    one(f's13e_{z}', 13, z, 533 if z else 1846, e=True)
    one(f's13n_{z}', 13, z, 533 if z else 1846, e=False)
    one(f's14_{z}', 14, z, 642 if z else 1846)
    one(f's15e_{z}', 15, z, 182 if z else 1846, e=True)
one('s15n', 15, None, 1846, e=False)
write('WalkS', 'Walk', 'The first lines', 'walkS.py', out)
