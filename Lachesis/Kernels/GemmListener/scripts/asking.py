"""The warp that asks."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from walk import *
LN = A('(ln t)'); s2 = A('(v % 2)'); par = A('(v / 2 % 2)'); back = A('(1 - v / 2 % 2)'); s2n = A('((v + 1) % 2)'); parn = A('((v + 1) / 2 % 2)'); backn = A('(1 - (v + 1) / 2 % 2)')
LOW = Ind('ln t < 4')
HEADR = {130: LN, 582: LOW, 583: back, 584: s2, 585: s2, 586: par, 587: s2, 588: par}
E1 = "(by split <;> omega)"
ACT = {704: '.wait (goAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta', 708: '.arrive 0 (askedAt (v % 2)) 0 .relaxed .cluster', 713: '.wait (backAt (v % 2)) (odd (v / 2)) .relaxed .cluster', 714: '.fence (.restricted (.sharedCluster true))',
       719: '.arrive (ln t) (ansAt (v % 2)) 16 .release .cta', 722: '.elect', 727: '.fence (.thread .release .cta)', 730: '.ask (v % 2)', 742: '.wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta', 745: '.answer (v % 2) v', 754: '.fence (.proxy (.sp .shared))', 756: '.fence (.restricted (.sharedCta true))',
       760: '.arrive 0 (backAt (v % 2)) 0 .relaxed .cluster', 775: '.wait (backAt (V % 2)) (odd (V / 2)) .acquire .cta', 784: '.wait (backAt ((V + 1) % 2)) (odd ((V + 1) / 2)) .acquire .cta'}
class W(Walk):
    def step(s):
        if s.pc in ACT and not (CODE[s.pc].g is not None and s.truth(CODE[s.pc].g)[0] != CODE[s.pc].gs): s.entry(ACT[s.pc], 'true' if s.pc in (727, 730) else 'false')
        super().step()
OV = {}
def mk(pc, regs, **o): return W(pc, regs_at(pc, regs), over=OV, **o).start()
OV = {731: Ind('v % 2 = 1'), 733: Ind('v % 2 = 1'), 734: s2n, 736: backn, 762: Ind('v % 2 = 1'), 763: s2n, 765: parn, 767: parn, 768: s2n,
      777: Ind('V % 2 = 1'), 778: A('((V + 1) % 2)'), 780: A('(1 - (V + 1) / 2 % 2)')}
out = [abbrev('askHead', '(v : Nat)', regs_at(699, HEADR), 'The registers at the head of a round.')]
HY = '(hw : wp t = 1) (hr : rk k t.1 = 0) '
A1 = mk(699, HEADR).run(717); out.append(A1.theorem('ask_a', HY + '{v : Nat}'))
r = A1.r
for yes in (1, 0):
    R = {**r, 582: Ind('ln t < 4', (bool(yes), 'hl'))}
    w = mk(717, R, split=True); w.run(723); out.append(w.theorem(f'ask_b{yes}', HY + f"{{v : Nat}} (hl : {'' if yes else '¬'}ln t < 4)", bind='∀ u722 z722 : Nat, ', qe='{ q with fl := u722 != 0 }'))
R2 = {**w.r, 612: None}
for yes in (1, 0):
    R = {**{q: v for q, v in w.r.items()}, 582: LOW, 612: Unk('u', (bool(yes), 'hf')), 611: A('z')}
    x = mk(723, R, lead='(fun _ => hq)', slot='v % 2')
    if not yes: x.out += ['  refine Go.leave rfl hq ?_', '  refine Go.leave rfl hq ?_']; x.n += 2; x.ents += [(727, 0, ACT[727], 'true'), (730, 0, ACT[730], 'true')]
    x.run(731); out.append(x.theorem(f'ask_c{yes}', HY + f"{{v z u : Nat}} (hf : u {'≠' if yes else '='} 0) (hq : q.fl = {'true' if yes else 'false'})"))
c = x.r
for yes in (1, 0):
    y = mk(731, c, ans=('v', '(v % 2)'), more=(bool(yes), 'hy'), yes='hy')
    y.run(699 if yes else 770)
    out.append(y.theorem(f'ask_d{yes}', HY + f"{{v : Nat}} (hy : {'' if yes else '¬'}more (a v) = true)"))
out.insert(1, abbrev('askEnd', '(V : Nat)', regs_at(770, {583: A('(1 - V / 2 % 2)'), 584: A('(V % 2)')}), 'The registers behind the last round.').replace('{k : KLaunch} (t : Thread k) ', ''))
z = mk(770, {583: A('(1 - V / 2 % 2)'), 584: A('(V % 2)')})
while z.pc != 1950: z.step()
z.step()
out.append(z.theorem('ask_e', HY + '{V : Nat}', V='(V + 1)', tail=1, F='[]'))
z = W(360, {16: L(1), 23: L(0), 130: LN, 296: L(1)}, over={**OV, 691: LOW, 695: L(0), 696: L(0), 697: L(0), 698: L(0)}).start(); z.run(699)
out.append(z.theorem('ask_in', ''))
open(OUT + '/AskingLines.lean', 'w').write(HEAD % ('WalkArith', 'The asking warp, line by line', 'asking.py') + '\n'.join(out) + TAIL)
