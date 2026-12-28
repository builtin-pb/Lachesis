"""The warp that listens."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from walk import *
S = A('(steps k)'); FS = A('((g + steps k) % 8)'); FP = A('((g + steps k) / 8 % 2)'); UP = A('((rk k t.1 + 4294967295) % 4294967296)')
out = []
class T(Walk):
    def step(s):
        act = s.o.get('acts', {}).get(s.pc)
        if act: s.entry(act)
        super().step()
def passing(r, read): vs = [q for q in r if q not in read]; return {q: (A(f'x{q}') if q in vs else v) for q, v in r.items()}, '{' + ' '.join(f'x{q}' for q in vs) + ' : Nat} ' if vs else ''
def go(name, pc, stop, regs, read, over, hy, J='0', **o):
    r, vs = passing(regs_at(pc, regs), read); w = T(pc, r, over=over, **o).start(); w.run(stop); out.append(w.theorem(name, vs + hy, pre=('have hz := h.sizes',), J=J)); return w
# the registers of a square's head, and before a step
def head(g8, gp): return {13: A('(K k)'), 1664: UP, 1666: S, 1667: L(2), 1668: L(8), 1669: A('(v % 2)'), 1670: A('(v / 2 % 2)'), 1671: g8, 1672: gp}
HEAD0 = head(A('(g % 8)'), A('(g / 8 % 2)')); STEP = {**head(A('((g + j) % 8)'), A('((g + j) / 8 % 2)')), 1674: A('j')}
out.append(abbrev('hearHead', '(v g : Nat)', regs_at(1896, HEAD0), "The registers at a square's head."))
out.append(abbrev('hearStep', '(v g j : Nat)', regs_at(1899, STEP), 'And before the `j`-th step.'))
# the way in, and the way out of who does not listen
NE0 = {715: Ind('¬rk k t.1 = 0')}
IN = {**NE0, 1883: (L(0), '(a_sar (P := 2 ^ 31) (by omega) (by decide) (by omega))'), 1886: (S, '(a_sar (P := 128) (by omega) (by decide) (by unfold steps; omega))'), 1887: (UP, '(a_add ..)'), 1889: (S, '(a_maxs (by omega) (by omega))')}
w = T(363, {13: A('(K k)'), 16: L(3), 20: L(1), 23: A(RK), 24: L(1), 200: L(15), 299: L(1)}, over=IN).start(); w.run(1896); out.append(w.theorem('hear_in', '', pre=('have hz := h.sizes',)))
w = T(363, {16: L(3), 20: Ind('ln t = el t'), 23: A(RK), 24: A(f'({RK} % 2)'), 299: L(1)}, over={**NE0, 1878: (Ind(f'{RK} % 2 = 0'), '(eqInd (by omega))'), 1879: (Ind(f'{RK} % 2 = 0 ∨ ¬ln t = el t', (True, 'ho')), 'ind_or')}).start()
while w.pc != 1956: w.step()
w.step(); out.append(w.theorem('hear_out', f'(ho : {RK} % 2 = 0 ∨ ¬ln t = el t)', tail=1, F='[]'))
go('hear_a', 1896, 1899, HEAD0, {13}, {1896: (L(0), '((a_lts ..).trans (ind_zero (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)))')}, '')
# a step
F = '(g + j)'; W8 = f'{F} % 8'
AC = {1904: f'.wait (fullAt ({W8})) (odd ({F} / 8 + 1)) .acquire .cta', 1905: '.fence (.restricted (.sharedCta false))', 1907: f'.arrive (lead (rk k t.1)) (fullAt ({W8})) 0 .relaxed .cluster',
      1912: f'.arrive 1 (emptyAt ({W8})) 0 .relaxed .cluster', 1917: f'.arrive 3 (emptyAt ({W8})) 0 .relaxed .cluster'}
for last in (0, 1):
    ov = {1918: A('(j + 1)'), 1920: Ind(f'{W8} = 7'), 1921: FS if last else A('((g + (j + 1)) % 8)'), 1923: FP if last else A('((g + (j + 1)) / 8 % 2)'), 1924: (L(1 - last), f"((a_ne ..).trans ({'ind_zero' if last else 'ind_one'} (by omega)))")}
    go(f'hear_s{last}', 1899, 1926 if last else 1899, STEP, {1664, 1666, 1667, 1668, 1671, 1672, 1674}, ov, f"{{v g j : Nat}} (hr : rk k t.1 % 2 = 1) (hj : {'j + 1 = steps k' if last else 'j + 1 < steps k'})", J='(j + 1)', acts=AC, rank={1907: '(by unfold lead; omega)'})
# the answer read, and the next square
OV = {1951: Ind('v % 2 = 1'), 1952: A('((v + 1) % 2)'), 1954: A('((v + 1) / 2 % 2)')}
RD = {1931: '.wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta', 1934: '.answer (v % 2) v', 1943: '.fence (.proxy (.sp .shared))', 1945: '.fence (.restricted (.sharedCta true))', 1949: '.arrive 0 (backAt (v % 2)) 0 .relaxed .cluster'}
for y in (1, 0):
    go(f'hear_c{y}', 1926, 1896 if y else 1956, HEAD0, {1669, 1670}, OV, f"{{S v : Nat}} (hy : {'' if y else '¬'}more (a v) = true)", J='(S + 1)', acts=RD, ans=('v', '(v % 2)'), more=(bool(y), 'hy'), yes='hy')
open(OUT + '/ListeningLines.lean', 'w').write(HEAD % ('OpenBase', 'The listening warp, line by line', 'listening.py') + '\n'.join(out) + TAIL)
