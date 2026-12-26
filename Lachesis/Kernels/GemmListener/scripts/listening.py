"""The warp that listens."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from walk import *
S = A('(steps k)'); g8, gp = A('(g % 8)'), A('(g / 8 % 2)'); g8n, gpn = A('((g + 1) % 8)'), A('((g + 1) / 8 % 2)'); FS = A('((g + steps k) % 8)'); FP = A('((g + steps k) / 8 % 2)')
out = []
class T(Walk):
    def step(s):
        x = CODE[s.pc]; act = s.o.get('acts', {}).get(s.pc)
        if act: s.entry(act[0], act[1] if len(act) > 1 else 'false')
        super().step()
        # what only the elected lane does
        if act and act[1:] and x.k in ('waitLoop', 'arrive'): s.out[-1] = s.out[-1].replace(' h rfl', ' (hl := fun _ => hq) h rfl', 1)
def passing(r, read): vs = [q for q in r if q not in read]; return {q: (A(f'x{q}') if q in vs else v) for q, v in r.items()}, '{' + ' '.join(f'x{q}' for q in vs) + ' : Nat} ' if vs else ''
def go(name, pc, stop, regs, read, over, hy, pre=('have hz := h.sizes',), J='0', bind='', qe='q', **o):
    r, vs = passing(regs_at(pc, regs), read); w = T(pc, r, over=over, **o).start(); w.run(stop); out.append(w.theorem(name, vs + hy, pre=pre, J=J, bind=bind, qe=qe)); return w
# the registers of a square's head; `p` is the parity of the block's rank
def head(p): return {13: A('(K k)'), 24: L(p), 1617: S, 1618: A('((rk k t.1 + 4294967295) % 4294967296)'), 1620: S, 1626: L(1 - p), 1633: L(1 - p), 1634: A('(v % 2)'), 1635: L(p), 1636: L(p), 1637: A('(v / 2 % 2)'), 1638: g8, 1639: gp}
def step(p): return {**head(p), 1648: A('j'), 1649: A('((g + j) / 8 % 2)'), 1650: A('((g + j) % 8)')}
def by(p, r): return {**r, 24: A(p), **{q: A(f'(1 - {p})') for q in (1626, 1633)}, **{q: A(p) for q in (1635, 1636)}}
out.append(abbrev('hearHead', '(p v g : Nat)', regs_at(1859, by('p', head(0))), "The registers at a square's head, in a block of a rank of parity `p`."))
out.append(abbrev('hearStep', '(p v g j : Nat)', regs_at(1872, by('p', step(0))), 'And before the `j`-th step.'))
# the way in
ZERO = '(a_sar (P := 2 ^ 31) (by omega) (by decide) (by omega))'; LOW1 = '((a_lts ..).trans (ind_zero (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)))'
IN = {688: Ind('¬rk k t.1 = 0'), 1833: (L(0), ZERO), 1836: (S, '(a_sar (P := 128) (by omega) (by decide) (by unfold steps; omega))'), 1837: (A('((rk k t.1 + 4294967295) % 4294967296)'), '(a_add ..)'), 1839: (S, '(a_maxs (by omega) (by omega))')}
for p in (0, 1):
    w = T(360, {13: A('(K k)'), 16: L(3), 23: A(RK), 24: L(p), 197: L(15), 296: L(1)}, over=IN).start(); w.run(1859); out.append(w.theorem(f'hear_in{p}', '', pre=('have hz := h.sizes',)))
# the election, and who is not elected
w = go('hear_a', 1859, 1864, head(0), {13}, {1859: (L(0), LOW1)}, '{v : Nat}', acts={1863: ('.elect',)}, bind='∀ u1863 z1863 : Nat, ', qe='{ q with fl := u1863 != 0 }', split=True)
for f in (1, 0):
    r = {**w.r, 1645: Unk('u', (bool(f), 'hf')), 1644: A('z')}
    go(f'hear_b{f}', 1864, 1872 if f else 1907, r, {q for q in r if str(r[q])[0] != 'x'}, {}, f"{{u z : Nat}} (hf : u {'≠' if f else '='} 0)")
# a step
for p in (0, 1):
    F = '(g + j)'; W8 = f'{F} % 8'
    AC = {1877: (f'.wait (fullAt ({W8})) (odd ({F} / 8 + 1)) .acquire .cluster', 'true'), 1878: ('.fence (.restricted (.sharedCta false))', 'true'), 1881: (f'.arrive (lead (rk k t.1)) (fullAt ({W8})) 0 .relaxed .cluster', 'true'),
          **{1886 + 4 * i: (f'.arrive {i} (emptyAt ({W8})) 0 .relaxed .cluster', 'true') for i in range(4)}}
    for last in (0, 1):
        ov = {1899: A('(j + 1)'), 1901: Ind(f'{W8} = 7'), 1902: A('((g + (j + 1)) % 8)'), 1904: A('((g + (j + 1)) / 8 % 2)'), 1905: (L(1 - last), f"((a_ne ..).trans ({'ind_zero' if last else 'ind_one'} (by omega)))")}
        go(f'hear_s{p}{last}', 1872, 1907 if last else 1872, step(p), {24, 1618, 1620, 1626, 1633, 1635, 1636, 1648, 1649, 1650}, ov, f"{{v g j : Nat}} (hr : rk k t.1 % 2 = {p}) (hq : q.fl = true) (hj : {'j + 1 = steps k' if last else 'j + 1 < steps k'})", J='(j + 1)', acts=AC, lead='(fun _ => hq)', rank={1881: '(by unfold lead; omega)'})
# the counters of the stages over a whole square, the answer read, and the next square
X = '((g % 8 + steps k) / 8 % 2)'
OV = {1907: (Ind('7 < steps k'), '((a_gtu ..).trans (ind_congr (by omega)))'), 1908: Ind('steps k < 8'), 1909: A('(g % 8 + steps k)'), 1910: (Ind('7 < g % 8 + steps k'), '((a_gtu ..).trans (ind_congr (by omega)))'), 1913: A('((g % 8 + steps k) / 8)'), 1914: (A(X), '((a_low (k := 1) rfl (by decide)).trans rfl)'),
      1915: (A(f'(if 7 < steps k then {X} else 0)'), '(selInd rfl)'), 1916: (A(X), '(xorInd (by decide) (by split <;> omega) (by split <;> split <;> omega))'), 1917: (FP, '((xorBits (by omega) (by omega)).trans (by omega))'), 1918: (FS, '((a_low (k := 3) rfl (by decide)).trans (by omega))'),
      1945: Ind('v % 2 = 1'), 1946: A('((v + 1) % 2)'), 1948: A('((v + 1) / 2 % 2)')}
RD = {1919: '.wbar', 1925: '.wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta', 1928: '.answer (v % 2) v', 1937: '.fence (.proxy (.sp .shared))', 1939: '.fence (.restricted (.sharedCta true))', 1943: '.arrive 0 (backAt (v % 2)) 0 .relaxed .cluster'}
for y in (1, 0):
    go(f'hear_c{y}', 1907, 1859 if y else 1950, head(0), {1617, 1634, 1637, 1638, 1639}, OV, f"{{S v g : Nat}} (hy : {'' if y else '¬'}more (a v) = true)", J='(S + 1)', acts={i: (z,) for i, z in RD.items()}, ans=('v', '(v % 2)'), more=(bool(y), 'hy'), yes='hy')
open(OUT + '/ListeningLines.lean', 'w').write(HEAD % ('ListeningBase', 'The listening warp, line by line', 'listening.py') + '\n'.join(out) + TAIL)
