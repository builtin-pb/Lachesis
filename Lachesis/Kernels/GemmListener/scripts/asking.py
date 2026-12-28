"""The warp that asks."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from walk import *
LN = A('(ln t)'); s2 = A('(v % 2)'); par = A('(v / 2 % 2)'); back = A('(1 - v / 2 % 2)'); s2n = A('((v + 1) % 2)'); parn = A('((v + 1) / 2 % 2)'); backn = A('(1 - (v + 1) / 2 % 2)')
LOW = Ind('ln t < 4')
HEADR = {133: LN, 609: LOW, 610: back, 611: s2, 612: s2, 613: par, 614: s2, 615: par}
E1 = "(by split <;> omega)"
ACT = {731: '.wait (goAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta', 735: '.arrive 0 (askedAt (v % 2)) 0 .relaxed .cluster', 740: '.wait (backAt (v % 2)) (odd (v / 2)) .relaxed .cluster', 741: '.fence (.restricted (.sharedCluster true))',
       746: '.arrive (ln t) (ansAt (v % 2)) 16 .release .cta', 749: '.elect', 754: '.fence (.thread .release .cta)', 757: '.ask (v % 2)', 769: '.wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta', 772: '.answer (v % 2) v', 781: '.fence (.proxy (.sp .shared))', 783: '.fence (.restricted (.sharedCta true))',
       787: '.arrive 0 (backAt (v % 2)) 0 .relaxed .cluster', 802: '.wait (backAt (V % 2)) (odd (V / 2)) .acquire .cta', 811: '.wait (backAt ((V + 1) % 2)) (odd ((V + 1) / 2)) .acquire .cta'}
class W(Walk):
    def step(s):
        if s.pc in ACT and not (CODE[s.pc].g is not None and s.truth(CODE[s.pc].g)[0] != CODE[s.pc].gs): s.entry(ACT[s.pc], 'true' if s.pc in (754, 757) else 'false')
        super().step()
OV = {}
def mk(pc, regs, **o): return W(pc, regs_at(pc, regs), over=OV, **o).start()
OV = {758: Ind('v % 2 = 1'), 760: Ind('v % 2 = 1'), 761: s2n, 763: backn, 789: Ind('v % 2 = 1'), 790: s2n, 792: parn, 794: parn, 795: s2n,
      804: Ind('V % 2 = 1'), 805: A('((V + 1) % 2)'), 807: A('(1 - (V + 1) / 2 % 2)')}
out = [abbrev('askHead', '(v : Nat)', regs_at(726, HEADR), 'The registers at the head of a round.')]
HY = '(hw : wp t = 1) (hr : rk k t.1 = 0) '
A1 = mk(726, HEADR).run(744); out.append(A1.theorem('ask_a', HY + '{v : Nat}'))
r = A1.r
for yes in (1, 0):
    R = {**r, 609: Ind('ln t < 4', (bool(yes), 'hl'))}
    w = mk(744, R, split=True); w.run(750); out.append(w.theorem(f'ask_b{yes}', HY + f"{{v : Nat}} (hl : {'' if yes else '¬'}ln t < 4)", bind='∀ u749 z749 : Nat, ', qe='{ q with fl := u749 != 0 }'))
R2 = {**w.r, 639: None}
for yes in (1, 0):
    R = {**{q: v for q, v in w.r.items()}, 609: LOW, 639: Unk('u', (bool(yes), 'hf')), 638: A('z')}
    x = mk(750, R, lead='(fun _ => hq)', slot='v % 2')
    if not yes: x.out += ['  refine Go.leave rfl hq ?_', '  refine Go.leave rfl hq ?_']; x.n += 2; x.ents += [(754, 0, ACT[754], 'true'), (757, 0, ACT[757], 'true')]
    x.run(758); out.append(x.theorem(f'ask_c{yes}', HY + f"{{v z u : Nat}} (hf : u {'≠' if yes else '='} 0) (hq : q.fl = {'true' if yes else 'false'})"))
c = x.r
for yes in (1, 0):
    y = mk(758, c, ans=('v', '(v % 2)'), more=(bool(yes), 'hy'), yes='hy')
    y.run(726 if yes else 797)
    out.append(y.theorem(f'ask_d{yes}', HY + f"{{v : Nat}} (hy : {'' if yes else '¬'}more (a v) = true)"))
out.insert(1, abbrev('askEnd', '(V : Nat)', regs_at(797, {610: A('(1 - V / 2 % 2)'), 611: A('(V % 2)')}), 'The registers behind the last round.').replace('{k : KLaunch} (t : Thread k) ', ''))
z = mk(797, {610: A('(1 - V / 2 % 2)'), 611: A('(V % 2)')})
while z.pc != 1956: z.step()
z.step()
out.append(z.theorem('ask_e', HY + '{V : Nat}', V='(V + 1)', tail=1, F='[]'))
z = W(363, {16: L(1), 23: L(0), 133: LN, 299: L(1)}, over={**OV, 718: LOW, 722: L(0), 723: L(0), 724: L(0), 725: L(0)}).start(); z.run(726)
out.append(z.theorem('ask_in', ''))
open(OUT + '/AskingLines.lean', 'w').write(HEAD % ('WalkArith', 'The asking warp, line by line', 'asking.py') + '\n'.join(out) + TAIL)
