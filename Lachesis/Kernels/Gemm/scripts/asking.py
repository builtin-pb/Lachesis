"""The warp that asks."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from walk import *
LN = A('(ln t)'); s2 = A('(v % 2)'); par = A('(v / 2 % 2)'); back = A('(1 - v / 2 % 2)'); s2n = A('((v + 1) % 2)'); parn = A('((v + 1) / 2 % 2)'); backn = A('(1 - (v + 1) / 2 % 2)')
LOW = Ind('ln t < 4')
HEADR = {132: LN, 618: LOW, 619: back, 620: s2, 621: s2, 622: par, 623: s2, 624: par}
E1 = "(by split <;> omega)"
ACT = {743: '.wait (goAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta', 747: '.arrive 0 (askedAt (v % 2)) 0 .relaxed .cluster', 752: '.wait (backAt (v % 2)) (odd (v / 2)) .relaxed .cluster', 753: '.fence (.restricted (.sharedCluster true))',
       758: '.arrive (ln t) (ansAt (v % 2)) 16 .release .cta', 761: '.elect', 766: '.fence (.thread .release .cta)', 769: '.ask (v % 2)', 781: '.wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta', 784: '.answer (v % 2) v', 793: '.fence (.proxy (.sp .shared))', 795: '.fence (.restricted (.sharedCta true))',
       799: '.arrive 0 (backAt (v % 2)) 0 .relaxed .cluster', 814: '.wait (backAt (V % 2)) (odd (V / 2)) .acquire .cta', 823: '.wait (backAt ((V + 1) % 2)) (odd ((V + 1) / 2)) .acquire .cta'}
class W(Walk):
    def step(s):
        if s.pc in ACT and not (CODE[s.pc].g is not None and s.truth(CODE[s.pc].g)[0] != CODE[s.pc].gs): s.entry(ACT[s.pc], 'true' if s.pc in (766, 769) else 'false')
        super().step()
OV = {}
def mk(pc, regs, **o): return W(pc, regs_at(pc, regs), over=OV, **o).start()
OV = {770: Ind('v % 2 = 1'), 772: Ind('v % 2 = 1'), 773: s2n, 775: backn, 801: Ind('v % 2 = 1'), 802: s2n, 804: parn, 806: parn, 807: s2n,
      816: Ind('V % 2 = 1'), 817: A('((V + 1) % 2)'), 819: A('(1 - (V + 1) / 2 % 2)')}
out = [abbrev('askHead', '(v : Nat)', regs_at(738, HEADR), 'The registers at the head of a round.')]
HY = '(hw : wp t = 1) (hr : rk k t.1 = 0) '
A1 = mk(738, HEADR).run(756); out.append(A1.theorem('ask_a', HY + '{v : Nat}'))
r = A1.r
for yes in (1, 0):
    R = {**r, 618: Ind('ln t < 4', (bool(yes), 'hl'))}
    w = mk(756, R, split=True); w.run(762); out.append(w.theorem(f'ask_b{yes}', HY + f"{{v : Nat}} (hl : {'' if yes else '¬'}ln t < 4)", bind='∀ u761 z761 : Nat, ', qe='{ q with fl := u761 != 0 }'))
R2 = {**w.r, 648: None}
for yes in (1, 0):
    R = {**{q: v for q, v in w.r.items()}, 618: LOW, 648: Unk('u', (bool(yes), 'hf')), 647: A('z')}
    x = mk(762, R, lead='(fun _ => hq)', slot='v % 2')
    if not yes: x.out += ['  refine Go.leave rfl hq ?_', '  refine Go.leave rfl hq ?_']; x.n += 2; x.ents += [(766, 0, ACT[766], 'true'), (769, 0, ACT[769], 'true')]
    x.run(770); out.append(x.theorem(f'ask_c{yes}', HY + f"{{v z u : Nat}} (hf : u {'≠' if yes else '='} 0) (hq : q.fl = {'true' if yes else 'false'})"))
c = x.r
for yes in (1, 0):
    y = mk(770, c, ans=('v', '(v % 2)'), more=(bool(yes), 'hy'), yes='hy')
    y.run(738 if yes else 809)
    out.append(y.theorem(f'ask_d{yes}', HY + f"{{v : Nat}} (hy : {'' if yes else '¬'}more (a v) = true)"))
out.insert(1, abbrev('askEnd', '(V : Nat)', regs_at(809, {619: A('(1 - V / 2 % 2)'), 620: A('(V % 2)')}), 'The registers behind the last round.').replace('{k : KLaunch} (t : Thread k) ', ''))
z = mk(809, {619: A('(1 - V / 2 % 2)'), 620: A('(V % 2)')})
while z.pc != 1874: z.step()
z.step()
out.append(z.theorem('ask_e', HY + '{V : Nat}', V='(V + 1)', tail=1, F='[]'))
z = W(381, {16: L(1), 23: L(0), 132: LN, 318: L(1)}, over={**OV, 730: LOW, 734: L(0), 735: L(0), 736: L(0), 737: L(0)}).start(); z.run(738)
out.append(z.theorem('ask_in', ''))
open(OUT + '/AskingLines.lean', 'w').write(HEAD % ('WalkArith', 'The asking warp, line by line', 'asking.py') + '\n'.join(out) + TAIL)
