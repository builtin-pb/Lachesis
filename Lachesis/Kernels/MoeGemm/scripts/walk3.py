"""The warps that store."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from walk import *
OUT = os.path.dirname(D)
it, LN, X, Y = A('it'), A('(ln t)'), A('X'), A('Y')
OUTP = 2621440 + 4398046511104
AA = A('(it % 2)')
R = A('(ρ % (16 * μ) / 16)')
def some(regs, pc):
    r = {q: v for q, v in regs.items() if q in LIVE[pc]}; assert set(r) == LIVE[pc], (pc, LIVE[pc] ^ set(r)); return r
def base(w):
    v = L(w) if w == 4 else A('w'); W4 = L(0) if w == 4 else A('(w - 4)'); ro = A(f'(rowAt {v} (ln t))')
    return {0: A('(t.1 % 2)'), 5: A('(k.arg 1)'), 11: A('(k.arg 0)'), 15: v, 17: LN, 18: W4, 785: A('t.1'), 786: W4.mul(2 ** 21), 800: L(OUTP), 806: Adr(ro), 808: Adr(ro + L(1024)), 810: Adr(ro + L(4096)), 812: Adr(ro + L(5120))}
AT = dict(head=1008, eq=1011, loop=1016, ld=1018, cmp=1023, eqs=[1026], found=1030, out=1451, val=dict(found=1, next=0, end=0), reg=dict(I=814, G=813, pre=815, it=816, i=818, pre2=822, m=827))
rest = []
B3 = {**base(5), 820: L(1), 821: L(32)}
rest = search('w3', AT, B3, ' {w : Nat}', [], None)
rest.append(place(1030, AT['reg'], {**B3, 821: A('G')}, 'w3_place', 1047, {}, ' {w : Nat}', []))
START = [1047, 1109, 1157, 1204, 1252, 1299, 1347, 1394, 1446]
BLK = [1070, 1115, 1163, 1210, 1258, 1305, 1353, 1401]
NE18 = [i for i, x in enumerate(CODE) if x.k == 'alu' and x.op == 'setp (Cmp.ne) 32 false' and x.args == ['reg 18', 'imm 0']]
def tcs(q, W4):
    pcs = {}
    n = 0
    for pc in range(START[q], START[q + 1]):
        if CODE[pc].k == 'tcLd': pcs[pc] = n; n += 1
    assert n == 4
    return lambda pc: ('(32 * %s)' % W4 if pcs[pc] % 2 == 0 else '(32 * %s + 16)' % W4, AA.mul(128) + L(16 * q + (8 if pcs[pc] >= 2 else 0)))
def round_(q, w, e):
    b = base(w); W4 = b[18]; v = b[15]
    regs = {**b, 815: A('(pre k G)'), 816: it, 821: A('G'), 840: R, 843: A('(ρ / (16 * μ) * 16 + ρ % (16 * μ) % 16)'), 844: L(0 if w == 4 else 1), 850: Adr(AA.mul(8)), 856: AA.mul(128) + W4.mul(2 ** 21), 858: Y, 859: X}
    st = START[q]
    for z in LIVE[st] - set(regs):
        x = CODE[[i for i, y in enumerate(CODE) if z in y.dst][0]]
        regs[z] = L(0 if w == 4 else 1) if x.s.startswith('alu (setp (Cmp.ne)') else L(int(x.args[0].split()[1]))
    r = some(regs, st)
    over = {} if w == 4 else {pc: 1 for pc in NE18}
    if q == 0:
        over.update({1048: (A('(it / 2)'), '((a_shr_div (P := 2) (by decide)).trans (by omega))'), 1049: (A('(it / 2 % 2)'), '((a_low (k := 1) rfl (by decide)).trans (by omega))'), 1051: (AA.mul(8), '((a_bit (k := 3) rfl (by decide)).trans (by omega))'),
          1059: (AA.mul(128), '((a_bit (k := 7) rfl (by decide)).trans (by omega))'), 1062: (Y, '((a_mad ..).trans (by omega))'), 1063: (X, '((a_shl (P := 128) (by decide)).trans (by omega))'),
          1072: (AA.mul(128) + W4.mul(2 ** 21) + L(2 ** 20), f'(aOr20 (z := {W4}) (w := {AA.mul(128)}) (by omega) (by omega) (by omega))')})
    nst = [0]
    def store(pc, cx, cy):
        c = nst[0]; nst[0] += 1
        return f'(Within.cast (within_out h hG hT (j := {q}) (c := {c}) (by decide) (by decide)) (by omega) (by omega)) (by omega) (by omega) (by omega)'
    k_ = Walk(st, r, m='m', cl='4', over=over, opts={'e': e, 'tc': tcs(q, W4), 'st': lambda o: f'fun q => {o.c} + rowAt {v} q', 'store': store})
    k_.run(START[q + 1])
    g = f'8 * it + {q}'
    facts = [f'({g}) % 8 = {q} := by omega', f'({g}) / 8 = it := by omega', f'(({q} : Nat) = 7) = {"True" if q == 7 else "False"} := {"eq_true rfl" if q == 7 else "eq_false (by decide)"}', f'(({q} : Nat) = 0) = {"True" if q == 0 else "False"} := {"eq_true rfl" if q == 0 else "eq_false (by decide)"}']
    if w != 4: facts.append('(w = 4) = False := eq_false (by omega)')
    hE = '' if w != 4 else '(hE : e) (he : (if W = ln t then 1 else 0) = 1) (hW : W = Elected k t.1 (wp t))' if e else '(hE : ¬e) (he : (if W = ln t then 1 else 0) = 0) (hW : W = Elected k t.1 (wp t))'
    pre = ['have hl : ln t < 32 := Nat.mod_lt _ (by decide)', 'have hG1 := hG.lt; have hG2 := hT.low; have hG3 := hT.yb; have hG4 := roomM h; have hG5 := hT.eY; have hG6 := h.host.room; have hG9 := hT.eX; have hB9 : G * k.arg 1 = G * M k := rfl; have hB4 := hT.q',
           'have hr0 : rowAt %s (ln t) + 16 ≤ 4096 := (rowAt_lt hl).1' % v,
           'have hx : tileX k (t.1 + 148 * it) = X := by rw [← hi]; exact hT.x', 'have hy : tileY k (t.1 + 148 * it) = Y := by rw [← hi]; exact hT.y'] + [f'have e{i} : {f}' for i, f in enumerate(facts)] + ['simp only [step3, only, ' + ('hE, ' if w == 4 else '') + 'hx, hy, ' + ', '.join(f'e{i}' for i in range(len(facts))) + ', List.cons_append, List.nil_append, List.append_nil, List.append_assoc, ↓reduceIte]']
    ww = '4' if w == 4 else 'w'
    return k_.theorem(f"w3_{q}{'o' if w != 4 else 'e' if e else 'n'}", f"{{m : Nat}}{'' if w == 4 else ' {w : Nat}'} {{i G it μ ρ X Y{' W' if w == 4 else ''} : Nat}} {{e : Prop}} [Decidable e] {hE} (hw : t.2.val / 32 = {ww}){'' if w == 4 else ' (hw5 : 4 < w ∧ w < 8)'} (hi : i = t.1.val + 148 * it) (hb : i < 2 ^ 30) (hG : Here k i G) (hT : TileAt k i G μ ρ X Y) (hm : m = 5 + {12 if w == 4 else 11} * ({g}))", f'step3 k t.1 {ww} e ({g}) ++ F', pre=pre)
qs = [[round_(q, 4, 1) for q in range(8)], [round_(q, 4, 0) for q in range(8)], [round_(q, 5, 0) for q in range(8)]]
def other():
    out = []
    w = Walk(1446, some({**base(5), 815: A('(pre k G)'), 816: it, 821: A('G')}, 1446), m='m', cl='4'); w.run(1008)
    out.append(w.theorem('w3_again', '{m : Nat} {G it w : Nat}', 'F'))
    b = base(5); xo = '((4 * (w % 2) + ln t / 8) ^^^ (ln t % 8))'
    w = Walk(970, some({**{q: b[q] for q in (0, 5, 11, 15, 17, 18)}, 3: A('t.1'), 10: L(2621440)}, 970), m='m', cl='4', over={974: 1, 979: (A('(ln t % 8)'), '((a_low (k := 3) rfl (by decide)).trans (by omega))'), 981: (A('(w % 2)').mul(4), '((a_bit (k := 2) rfl (by decide)).trans (by omega))'),
        982: (A('(ln t / 8)'), '((a_shr_div (P := 8) (by decide)).trans (by omega))'), 985: (A('(ln t % 8)').mul(128), '(aMid (z := ln t) (by omega) (by omega))'), 986: (A(xo), '((a_xor (by omega) (by omega)).trans rfl)'), 994: (A('(w / 2 % 2)').mul(2048), '((a_bit (k := 11) rfl (by decide)).trans (by omega))'),
        995: (A('(rowAt w (ln t))'), '((a_add ..).trans (by unfold rowAt; omega))')}); w.run(1008)
    out.append(w.theorem('w3_enter', '{m q : Nat} {w : Nat} (hw : 4 ≤ w ∧ w < 8)', '⟨0, q, m, .ptr⟩ :: F', pre=['have hl : ln t < 32 := Nat.mod_lt _ (by decide)', 'have hr0 : rowAt w (ln t) + 16 ≤ 4096 := (rowAt_lt hl).1', f'have hxo : {xo} < 2 ^ 3 := Nat.xor_lt_two_pow (by omega) (by omega)']))
    return out
T = lambda t: HEAD % ('Walk', t, 'walk3.py')
n = 0
for z in qs:
    for y in (z[:4], z[4:]): open(OUT + f'/Walk3{"abcdef"[n]}.lean', 'w').write(T('A round of a warp that stores') + '\n'.join(y) + TAIL); n += 1
open(OUT + '/Walk3.lean', 'w').write(T('The warps that store: their tiles') + '\n'.join(rest + other()) + TAIL)
