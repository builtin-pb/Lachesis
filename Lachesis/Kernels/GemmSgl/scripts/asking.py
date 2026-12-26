"""The warp that asks."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from walk import *
LN = A('(ln t)'); s2 = A('(v % 2)'); par = A('(v / 2 % 2)'); back = A('(1 - v / 2 % 2)'); s2n = A('((v + 1) % 2)'); parn = A('((v + 1) / 2 % 2)'); backn = A('(1 - (v + 1) / 2 % 2)')
LOW = Ind('ln t < 4')
HEADR = {127: LN, 561: LOW, 562: back, 563: s2, 564: s2, 565: par, 566: s2, 567: par}
E1 = "(by split <;> omega)"
ACT = {683: '.wait (goAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta', 687: '.arrive 0 (askedAt (v % 2)) 0 .relaxed .cluster', 692: '.wait (backAt (v % 2)) (odd (v / 2)) .relaxed .cluster', 693: '.fence (.restricted (.sharedCluster true))',
       698: '.arrive (ln t) (ansAt (v % 2)) 16 .release .cta', 701: '.elect', 706: '.fence (.thread .release .cta)', 709: '.ask (v % 2)', 721: '.wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta', 724: '.answer (v % 2) v', 733: '.fence (.proxy (.sp .shared))', 735: '.fence (.restricted (.sharedCta true))',
       739: '.arrive 0 (backAt (v % 2)) 0 .relaxed .cluster', 754: '.wait (backAt (V % 2)) (odd (V / 2)) .acquire .cta', 763: '.wait (backAt ((V + 1) % 2)) (odd ((V + 1) / 2)) .acquire .cta'}
class W(Walk):
    def step(s):
        if s.pc in ACT and not (CODE[s.pc].g is not None and s.truth(CODE[s.pc].g)[0] != CODE[s.pc].gs): s.entry(ACT[s.pc], 'true' if s.pc in (706, 709) else 'false')
        super().step()
OV = {}
def mk(pc, regs, **o): return W(pc, regs_at(pc, regs), over=OV, **o).start()
OV = {710: Ind('v % 2 = 1'), 712: Ind('v % 2 = 1'), 713: s2n, 715: backn, 741: Ind('v % 2 = 1'), 742: s2n, 744: parn, 746: parn, 747: s2n,
      756: Ind('V % 2 = 1'), 757: A('((V + 1) % 2)'), 759: A('(1 - (V + 1) / 2 % 2)')}
out = [abbrev('askHead', '(v : Nat)', regs_at(678, HEADR), 'The registers at the head of a round.')]
HY = '(hw : wp t = 1) (hr : rk k t.1 = 0) '
A1 = mk(678, HEADR).run(696); out.append(A1.theorem('ask_a', HY + '{v : Nat}'))
r = A1.r
for yes in (1, 0):
    R = {**r, 561: Ind('ln t < 4', (bool(yes), 'hl'))}
    w = mk(696, R, split=True); w.run(702); out.append(w.theorem(f'ask_b{yes}', HY + f"{{v : Nat}} (hl : {'' if yes else '¬'}ln t < 4)", bind='∀ u701 z701 : Nat, ', qe='{ q with fl := u701 != 0 }'))
R2 = {**w.r, 591: None}
for yes in (1, 0):
    R = {**{q: v for q, v in w.r.items()}, 561: LOW, 591: Unk('u', (bool(yes), 'hf')), 590: A('z')}
    x = mk(702, R, lead='(fun _ => hq)', slot='v % 2')
    if not yes: x.out += ['  refine Go.leave rfl hq ?_', '  refine Go.leave rfl hq ?_']; x.n += 2; x.ents += [(706, 0, ACT[706], 'true'), (709, 0, ACT[709], 'true')]
    x.run(710); out.append(x.theorem(f'ask_c{yes}', HY + f"{{v z u : Nat}} (hf : u {'≠' if yes else '='} 0) (hq : q.fl = {'true' if yes else 'false'})"))
c = x.r
for yes in (1, 0):
    y = mk(710, c, ans=('v', '(v % 2)'), more=(bool(yes), 'hy'), yes='hy')
    y.run(678 if yes else 749)
    out.append(y.theorem(f'ask_d{yes}', HY + f"{{v : Nat}} (hy : {'' if yes else '¬'}more (a v) = true)"))
out.insert(1, abbrev('askEnd', '(V : Nat)', regs_at(749, {562: A('(1 - V / 2 % 2)'), 563: A('(V % 2)')}), 'The registers behind the last round.').replace('{k : KLaunch} (t : Thread k) ', ''))
z = mk(749, {562: A('(1 - V / 2 % 2)'), 563: A('(V % 2)')})
while z.pc != 1781: z.step()
z.step()
out.append(z.theorem('ask_e', HY + '{V : Nat}', V='(V + 1)', tail=1, F='[]'))
z = W(346, {16: L(1), 23: L(0), 127: LN, 283: L(1)}, over={**OV, 670: LOW, 674: L(0), 675: L(0), 676: L(0), 677: L(0)}).start(); z.run(678)
out.append(z.theorem('ask_in', ''))
open(OUT + '/AskingLines.lean', 'w').write(HEAD % ('WalkArith', 'The asking warp, line by line', 'asking.py') + '\n'.join(out) + TAIL)
