"""Warps 0 to 11, which add the scores up and store them."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from walk import *
B, i, q, j, S, LN = A('B'), A('i'), A('q'), A('j'), A('(sp k t.1 i)'), A('(ln t)')
TB = '{w : Nat} (hw : wp t = w) (hw12 : w < 12) {B i : Nat} (hB : B = t.1.val + 148 * i) (hb : B < pairs k)'
ONE = '{w : Nat} (hw : wp t = w) (hw12 : w < 12)'
W4, WM = A('(w / 4)'), A('(w % 4)')
tc = lambda x: WM.mul(2097152) + W4.mul(128) + L(16 * x)
F0, F1, L0, L1 = '(first k (rowOf k B 0))', '(first k (rowOf k B 1))', '(last k (rowOf k B 0))', '(last k (rowOf k B 1))'
C = {3: A('(rows k)'), 4: A('(keys k)'), 5: A('(SparseScores.line k)'), 6: A('(k.arg 3)'), 7: A('(k.arg 4)'), 8: A('(Arr.out.addr k)'), 17: A('w'), 623: A('(pairs k)'), 625: A('(k.arg 3)'), 626: A('(k.arg 4)'), 631: A('(rows k - 1)'),
     632: A('w').mul(32) + LN, 636: Adr(W4.mul(8) + L(203664)), 638: tc(0), 639: Adr(W4.mul(8) + L(203688)), **{640 + x: tc(x + 1) for x in range(7)}}
QS = {648: A('(i / 3 % 2)'), 649: A('(i % 3)')}
G = {r: A(f'(g {r})') for r in WTS}
out = []
SMALL = ['have hln : ln t < 32 := Nat.mod_lt _ (by decide); have hsm := small h; have hpp := pairs_eq (k := k); have hhw : t.2.val / 32 = w := hw']
# the head: the spans, the wait, the weights
ov, gl = spans(830, 1, 'B')
w = Walk(827, {**C, **QS, 14: B, 647: A('P')}, over=ov, opts={'gl': gl}).run(1051)
ents = ', '.join(f'⟨1, 128 * hd k t.1 i + 1 + {x}, 4 + 16 * pre k t.1 i, .ld fun _ => wtAt (i % 3) + 4 * {x}⟩' for x in range(64))
gf = '(fun r => (([' + ', '.join(f'({a}, {w.r[a]})' for a in WTS) + '] : Regs).lookup r).getD 0)'
out.append(w.theoremF('w0_head', TB + ' {P : Nat} (hm : m = 4 + 16 * pre k t.1 i)', 'head0 k t.1 i ++ F', heart=4000000, g=gf,
    pre=SMALL + SPANS[:1] + SPANS[1:] + HSP + [f'have hl : ((List.range 64).map fun x => (⟨1, 128 * hd k t.1 i + 1 + x, 4 + 16 * pre k t.1 i, .ld fun _ => wtAt (i % 3) + 4 * x⟩ : Entry)) = [{ents}] := rfl', 'simp only [head0, hl, List.cons_append, List.nil_append]']))
R = {**C, **QS, **G, 14: B + L(148), 647: A('P'), 651: B.mul(2), 656: A(F0), 659: A(L0), 660: B.mul(2) + L(1), 665: A(F1), 668: A(L1), 671: A('(lo k B)'), 673: A('(hi k B - lo k B + 383)'), 676: Adr(A('(i % 3)').mul(8))}
M64 = 18446744073709551616; M32 = 4294967296
base = lambda f, x: f'(Arr.out.addr k + 2 * ((2 * B + {x}) * SparseScores.line k + {M64} - {f})) % {M64}'
K0 = A('w').mul(32) + LN + A('(lo k B)')
off = lambda K, f: A(f'(({K} + {M32} - {f}) % {M32})')
def addrs(p, f, x):
    y = f'((2 * B + {x}) * SparseScores.line k)'
    return {p + 1: (A(y), '(a_wide (by omega) (by omega))'), p + 2: (A(f'(({y} + {M64} - {f}) % {M64})'), '(subMod64 (by omega))'), p + 3: (A(f'(({y} + {M64} - {f}) % {M64} * 2 % {M64})'), '(a_shl (P := 2) (by decide))'), p + 4: (A('(' + base(f, x) + ')'), '((a_add ..).trans (by omega))')}
LOOP = {884: K0, 878: A('(' + base(F0, 0) + ')'), 883: A('(' + base(F1, 1) + ')')}
for z in (0, 1, 2):
    ov = {1051: int(z == 0), **addrs(1053, F0, 0), **addrs(1058, F1, 1), 1064: int(z == 1), 1067: (A('(1 - P)'), '(a_flip (by omega) (by decide))'), 1068: (off(K0, F1), '(subMod (by omega))'), 1069: (off(K0, F0), '(subMod (by omega))'), **splits(1070),
          1072: (A('(sp k t.1 i / 2 * 2)'), '(a_even (by omega))'), 1073: (A(f'({M32} - sp k t.1 i / 2 * 2)'), '(negMod (by omega) (by omega))')}
    w = Walk(1051, R, over=ov).run({0: 1827, 1: 1578, 2: 1076}[z])
    out.append(w.theoremF(f'w0_has{z}', TB + ' {P : Nat} (hP : P < 2) ' + ['(hs : sp k t.1 i = 0)', '(hs : sp k t.1 i = 1)', '(hs : 1 < sp k t.1 i)'][z], 'F', pre=SMALL + SPANS[:1] + HSP))
KEY = ['have hkey := key_lt h (q := q) (i := i) (c := t.1) (by omega); rw [← hB] at hkey; have hS := sp_small h t.1 i; have hs0 := span_ok h B 0; have hs1 := span_ok h B 1; have ho := addr_lt h .out']
K = K0 + q.mul(384)
def st(K=K, P='P', extra={}):
    r = {**R, **LOOP, 886: q, 887: A('(1 - P)'), 888: off(K, F1), 889: off(K, F0), 891: S, 893: A(f'({M32} - sp k t.1 i / 2 * 2 + q)'), 894: K, 895: K + L(384), 1610: K, **{a: A(f'(x {a})') for a in SC}}
    del r[651], r[660], r[671], r[673]
    r.update(extra); return r
PART = 'simp only [%s, take_, List.cons_append, List.nil_append, List.append_assoc]'
TC = lambda first, p: {x: f'128 * (w / 4) + 16 * {first + n}' for n, x in enumerate(p)}
def piece(name, a, b, F, tcs, extra, hyp, P='P'):
    tcm = {**TC(*tcs)}
    w = Walk(a, st(extra=extra), over={1704: (A('(1 - P)'), '(a_flip (by omega) (by decide))'), 1578: (K, '((a_mad ..).trans (by omega))')}, opts={'tc': lambda pc: tcm[pc]}).run(b)
    out.append(w.theoremF(name, TB + ' {P q j gg M : Nat} (hq : q < sp k t.1 i) ' + hyp, F, pre=SMALL + KEY + [PART % F.split()[0]], heart=2000000))
def scored(name, a, b, off_, K, f, l, x, n, jj, sub=None):
    """The comparisons and the store, for the key K of row `2 B + x`."""
    p1 = f'(SparseScores.line k % 2 ^ 32 ≤ {off_} % 2 ^ 32)'; p2 = f'({K} % 2 ^ 32 < {f} % 2 ^ 32)'; p3 = f'({l} % 2 ^ 32 ≤ {K} % 2 ^ 32)'
    c = a + (1 if sub else 0)
    for yes in (1, 0):
        ov = {c: (A(f'(ind {p1})'), '(a_geu ..)'), c + 1: (A(f'(ind {p2})'), '(a_gtu ..)' if 'gt' in CODE[c + 1].op else '(a_ltu ..)'), c + 2: (A(f'(ind {p3})'), '(a_geu ..)'), c + 3: (A(f'(ind ({p1} ∨ {p3}))'), 'ind_or'), c + 4: (A(f'(ind (({p1} ∨ {p3}) ∨ {p2}))'), 'ind_or'),
              c + 5: (1 - yes, '(ind_eq.2 (by omega))' if yes else '(ind_ne.2 (by omega))'), c + 6: (A(f'(2 * {K})'), '((a_wide (by omega) (by omega)).trans (Nat.mul_comm _ _))'), c + 7: (A(f'(cellOf k t.1 w (ln t) i {jj} {x})'), '((a_add ..).trans (cell_val h hB hb hK (by decide) hk))')}
        if sub: ov[a] = sub
        w = Walk(a, st(), over=ov).run(b)
        hyp = f'(hK : keyOf k t.1 w (ln t) i {jj} = {K}) (hk : ' + ('' if yes else '¬') + f'({f} ≤ {K} ∧ {K} < {l}))'
        out.append(w.theoremF(f'{name}_{yes}', TB + ' {P q j gg M : Nat} (hq : ' + ('q + 1' if jj != 'j' else 'q') + ' < sp k t.1 i) (hm : M = m) ' + hyp, f'⟨1, gg + {n}, M, .put (cellOf k t.1 w (ln t) i {jj} {x})⟩ :: F' if yes else 'F',
            pre=SMALL + KEY + (['have hc := cell_ok h (l := ln t) (w := w) (j := ' + jj + f') (x := {x}) (hB ▸ hb) (by decide) (by rw [hK, ← hB]; exact hk)'] if yes else [])))
MA, MB = '(hm : m = M) ', '(hm : m = M + 8) '
piece('p0A', 1076, 1192, 'partA w gg M j 0 ++ F', (0, (1082, 1108, 1134, 1160)), {}, MA + '(hP : P = j % 2)')
scored('p0s', 1192, 1201, off(K, F0), K, F0, L0, 0, 10, 'j')
piece('p0B', 1201, 1313, 'partB w gg M 0 ++ F', (4, (1201, 1227, 1253, 1279)), {}, MB)
scored('p0t', 1313, 1322, off(K, F1), K, F1, L1, 1, 22, 'j')
K2 = K + L(384)
piece('p1A', 1322, 1435, 'partA w gg M j 1 ++ F', (0, (1325, 1351, 1377, 1403)), {}, MA + '(hP : P < 2 ∧ P = (j + 1) % 2)')
scored('p1s', 1435, 1445, off(K2, F0), K2, F0, L0, 0, 10, '(j + 1)', sub=(off(K2, F0), '((a_add ..).trans (by omega))'))
piece('p1B', 1445, 1557, 'partB w gg M 1 ++ F', (4, (1445, 1471, 1497, 1523)), {}, MB)
scored('p1t', 1557, 1567, off(K2, F1), K2, F1, L1, 1, 22, '(j + 1)', sub=(off(K2, F1), '((a_add ..).trans (by omega))'))
piece('p2A', 1578, 1694, 'partA w gg M j 2 ++ F', (0, (1584, 1610, 1636, 1662)), {}, MA + '(hP : P = j % 2)')
scored('p2s', 1694, 1704, off(K, F0), K, F0, L0, 0, 10, 'j', sub=(off(K, F0), '(subMod (by omega))'))
piece('p2B', 1704, 1817, 'partB w gg M 2 ++ F', (4, (1705, 1731, 1757, 1783)), {}, MB + '(hP : P < 2)')
scored('p2t', 1817, 1827, off(K, F1), K, F1, L1, 1, 22, 'j', sub=(off(K, F1), '(subMod (by omega))'))
# after a pair of splits: another, the last one, or none
q2 = q + L(2); KN = K0 + A('(q + 2)').mul(384)
for z in (0, 1, 2):
    mo = lambda f: (off(KN, f), '((a_add ..).trans (by omega))')
    ov = {1567: (A('(q + 2)'), '((a_add ..).trans (by omega))'), 1568: (KN, '((a_add ..).trans (by omega))'), 1569: mo(F1), 1570: mo(F0), 1571: (L(0), '((a_add ..).trans (by omega))') if z else (A(f'({M32} - sp k t.1 i / 2 * 2 + (q + 2))'), '((a_add ..).trans (by omega))'),
          1572: int(z == 0), 1574: (L(int(z == 1)), '((a_low (k := 1) rfl (by decide)).trans (by omega))')}
    w = Walk(1567, st(), over=ov).run({0: 1076, 1: 1578, 2: 1827}[z])
    out.append(w.theoremF(f'p1_turn{z}', TB + ' {P q : Nat} (he : q % 2 = 0) ' + ['(hq : q + 3 < sp k t.1 i)', '(hq : q + 3 = sp k t.1 i)', '(hq : q + 2 = sp k t.1 i)'][z], 'F', pre=SMALL + KEY))
for last in (0, 1):
    w = Walk(1827, {**C, **QS, 14: B + L(148), 647: A('P'), 676: Adr(A('(i % 3)').mul(8))}, over={**ring(1828, 'i', 1827, 1833, 1834, 1835, '(i + 1)', 1836), 1832: 1 - last}).run(1838 if last else 827)
    out.append(w.theoremF(f'w0_next{last}', TB + ' {P : Nat} (hm : m = 4 + 16 * pre k t.1 (i + 1)) ' + ('(hn : pairs k ≤ B + 148)' if last else '(hn : B + 148 < pairs k)'), 'tail0 k t.1 i ++ F', pre=SMALL + ['simp only [tail0, List.cons_append, List.nil_append]']))
for z in (0, 1):
    w = Walk(1838, {17: L(0) if z else A('w')}, over={} if z else {1841: 1}).run(1846)
    out.append(w.theorem(f'w0_fin{z}', '' if z else '{w : Nat} (hw12 : w < 12) (hw0 : w ≠ 0)', f"fin0 {0 if z else 'w'} m ++ F", pre=['simp only [fin0, List.cons_append, List.nil_append' + (', hw0' if not z else '') + ', ↓reduceIte]']))
n = len(out); a, b = 4, next(x for x, y in enumerate(out) if 'theorem p1A' in y); c = next(x for x, y in enumerate(out) if 'theorem p2A' in y); d_ = next(x for x, y in enumerate(out) if 'theorem p1_turn0' in y)
T = 'Warps 0 to 11: '
write('Walk0a', 'Walk', T + 'a task begins, and ends', 'walk0.py', out[:a] + out[d_:])
write('Walk0b', 'Walk', T + 'the first split of a pair', 'walk0.py', out[a:b])
write('Walk0c', 'Walk', T + 'the second split of a pair', 'walk0.py', out[b:c])
write('Walk0d', 'Walk', T + 'the last split of an odd number', 'walk0.py', out[c:d_])
