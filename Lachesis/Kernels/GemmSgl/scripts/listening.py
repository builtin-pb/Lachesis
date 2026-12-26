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
def head(p): return {13: A('(K k)'), 24: L(p), 1640: S, 1641: A('((rk k t.1 + 4294967295) % 4294967296)'), 1643: S, 1649: L(1 - p), 1656: L(1 - p), 1660: A('(v % 2)'), 1658: L(p), 1659: L(p), 1661: A('(v / 2 % 2)'), 1657: g8, 1662: gp}
def step(p): return {**head(p), 1671: A('j'), 1672: A('((g + j) / 8 % 2)'), 1673: A('((g + j) % 8)')}
def by(p, r): return {**r, 24: A(p), **{q: A(f'(1 - {p})') for q in (1649, 1656)}, **{q: A(p) for q in (1658, 1659)}}
out.append(abbrev('hearHead', '(p v g : Nat)', regs_at(1690, by('p', head(0))), "The registers at a square's head, in a block of a rank of parity `p`."))
out.append(abbrev('hearStep', '(p v g j : Nat)', regs_at(1703, by('p', step(0))), 'And before the `j`-th step.'))
# the way in
ZERO = '(a_sar (P := 2 ^ 31) (by omega) (by decide) (by omega))'; LOW1 = '((a_lts ..).trans (ind_zero (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)))'
IN = {667: Ind('¬rk k t.1 = 0'), 1664: (L(0), ZERO), 1667: (S, '(a_sar (P := 128) (by omega) (by decide) (by unfold steps; omega))'), 1668: (A('((rk k t.1 + 4294967295) % 4294967296)'), '(a_add ..)'), 1670: (S, '(a_maxs (by omega) (by omega))')}
for p in (0, 1):
    w = T(346, {13: A('(K k)'), 16: L(3), 23: A(RK), 24: L(p), 195: L(15), 283: L(1)}, over=IN).start(); w.run(1690); out.append(w.theorem(f'hear_in{p}', '', pre=('have hz := h.sizes',)))
# the election, and who is not elected
w = go('hear_a', 1690, 1695, head(0), {13}, {1690: (L(0), LOW1)}, '{v : Nat}', acts={1694: ('.elect',)}, bind='∀ u1694 z1694 : Nat, ', qe='{ q with fl := u1694 != 0 }', split=True)
for f in (1, 0):
    r = {**w.r, 1668: Unk('u', (bool(f), 'hf')), 1667: A('z')}
    go(f'hear_b{f}', 1695, 1703 if f else 1738, r, {q for q in r if str(r[q])[0] != 'x'}, {}, f"{{u z : Nat}} (hf : u {'≠' if f else '='} 0)")
# a step
for p in (0, 1):
    F = '(g + j)'; W8 = f'{F} % 8'
    AC = {1708: (f'.wait (fullAt ({W8})) (odd ({F} / 8 + 1)) .acquire .cluster', 'true'), 1709: ('.fence (.restricted (.sharedCta false))', 'true'), 1712: (f'.arrive (lead (rk k t.1)) (fullAt ({W8})) 0 .relaxed .cluster', 'true'),
          **{1717 + 4 * i: (f'.arrive {i} (emptyAt ({W8})) 0 .relaxed .cluster', 'true') for i in range(4)}}
    for last in (0, 1):
        ov = {1730: A('(j + 1)'), 1732: Ind(f'{W8} = 7'), 1733: A('((g + (j + 1)) % 8)'), 1735: A('((g + (j + 1)) / 8 % 2)'), 1736: (L(1 - last), f"((a_ne ..).trans ({'ind_zero' if last else 'ind_one'} (by omega)))")}
        go(f'hear_s{p}{last}', 1703, 1738 if last else 1703, step(p), {24, 1641, 1643, 1649, 1656, 1658, 1659, 1671, 1672, 1673}, ov, f"{{v g j : Nat}} (hr : rk k t.1 % 2 = {p}) (hq : q.fl = true) (hj : {'j + 1 = steps k' if last else 'j + 1 < steps k'})", J='(j + 1)', acts=AC, lead='(fun _ => hq)', rank={1712: '(by unfold lead; omega)'})
# the counters of the stages over a whole square, the answer read, and the next square
X = '((g % 8 + steps k) / 8 % 2)'
OV = {1738: (Ind('7 < steps k'), '((a_gtu ..).trans (ind_congr (by omega)))'), 1739: Ind('steps k < 8'), 1740: A('(g % 8 + steps k)'), 1741: (Ind('7 < g % 8 + steps k'), '((a_gtu ..).trans (ind_congr (by omega)))'), 1744: A('((g % 8 + steps k) / 8)'), 1745: (A(X), '((a_low (k := 1) rfl (by decide)).trans rfl)'),
      1746: (A(f'(if 7 < steps k then {X} else 0)'), '(selInd rfl)'), 1747: (A(X), '(xorInd (by decide) (by split <;> omega) (by split <;> split <;> omega))'), 1748: (FP, '((xorBits (by omega) (by omega)).trans (by omega))'), 1749: (FS, '((a_low (k := 3) rfl (by decide)).trans (by omega))'),
      1776: Ind('v % 2 = 1'), 1777: A('((v + 1) % 2)'), 1779: A('((v + 1) / 2 % 2)')}
RD = {1750: '.wbar', 1756: '.wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta', 1759: '.answer (v % 2) v', 1768: '.fence (.proxy (.sp .shared))', 1770: '.fence (.restricted (.sharedCta true))', 1774: '.arrive 0 (backAt (v % 2)) 0 .relaxed .cluster'}
for y in (1, 0):
    go(f'hear_c{y}', 1738, 1690 if y else 1781, head(0), {1640, 1660, 1661, 1657, 1662}, OV, f"{{S v g : Nat}} (hy : {'' if y else '¬'}more (a v) = true)", J='(S + 1)', acts={i: (z,) for i, z in RD.items()}, ans=('v', '(v % 2)'), more=(bool(y), 'hy'), yes='hy')
open(OUT + '/ListeningLines.lean', 'w').write(HEAD % ('ListeningBase', 'The listening warp, line by line', 'listening.py') + '\n'.join(out) + TAIL)
