"""The warp that loads: its walks, one for all ranks, and what joins them."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from walk import *
S, S8 = A('(steps k)'), A('(min (steps k) 8)'); PG = 4398046511104 + 262144
FR, FC, SL = A('(firstRow k t.1 a v)'), A('(firstCol k t.1 a v)'), A('(slice k t.1 a v)')
CX, CY, RO, RH = A('(cx k t.1 % 2)'), A('(cy k t.1 % 2)'), A('(rk k t.1 % 2)'), A('(rk k t.1 / 2)')
g8, gp = A('(g % 8)'), A('(1 - g / 8 % 2)'); g8n, gpn = A('((g + 1) % 8)'), A('(1 - (g + 1) / 8 % 2)')
MASK = A('(5 * 2 ^ (rk k t.1 % 2))'); ROW, COL = FR + RO.mul(128) + RH.mul(64), FC + RO.mul(64)
FIX = {10: L(262144), 23: A(RK), 191: MASK, 192: CX, 193: CY, 210: L(0), 265: Ind('¬turned k'), 288: S, 289: S8, 290: A('(K k)') + L(254), 295: L(PG + 128), 296: L(PG + 384), 189: RH.mul(8192),
       303: S8, 304: A('(steps k - min (steps k) 8)'), 305: A('((4294967297 - min (steps k) 8) % 4294967296)'), 309: RO.mul(128) + RH.mul(64), 311: RO.mul(64), 314: A('x')}
# the counters of the turns with the asking warp, which only the first block moves
def T4(v): return {317: A(f'(if rk k t.1 = 0 then {v} % 2 else 0)'), 318: A(f'(if rk k t.1 = 0 then 1 - {v} / 2 % 2 else 1)')}
MID = {**FIX, 209: SL, 315: A('(v % 2)'), 316: A('(v / 2 % 2)'), **T4('(v + 1)'), 336: ROW, 338: COL}
HEADR = {**FIX, 212: A('(down2 k t.1 a v)'), 208: A('(across2 k t.1 a v)'), 209: SL, 312: gp, 315: A('(v % 2)'), 316: A('(v / 2 % 2)'), 313: g8, **T4('v')}
LO1 = {340: A('j').mul(128), 341: A('((4294967297 - min (steps k) 8 + j) % 4294967296)')}
FILL = {1: {**MID, 312: gp, **LO1, 342: g8}, 2: {**MID, 312: gp, 339: A('j'), 371: S, 372: g8}}
DONE = {l: {**r, 312: gpn, 313: g8n} for l, r in FILL.items()}
class T(Walk):
    def step(s):
        act = s.o.get('acts', {}).get(s.pc)
        if act: s.entry(act[0], act[1] if len(act) > 1 else 'false')
        super().step()
SZ = ('have hz := h.sizes',)
FI = ('have hfr : firstRow k t.1 a v % 256 = 0 ∧ firstRow k t.1 a v < 4294967296 := first_row', 'have hfc : firstCol k t.1 a v % 128 = 0 ∧ firstCol k t.1 a v < 4294967296 := first_col')
def passing(pc, regs, read):
    r = regs_at(pc, regs); vs = [q for q in r if q not in read]
    return {q: (A(f'x{q}') if q in vs else v) for q, v in r.items()}, '{' + ' '.join(f'x{q}' for q in vs) + ' : Nat} ' if vs else ''
def go(name, pc, stop, regs, read, over, hy, pre=SZ, J='0', bind='', qe='q', left=(), **o):
    r, vs = passing(pc, regs, read); w = T(pc, r, over=over, **o).start()
    for i in left: w.out.append('  refine Go.leave rfl hq ?_'); w.n += 1; w.ents.append((i, 0, o['acts'][i][0], 'true'))
    w.run(stop); out.append(w.theorem(name, vs + hy, pre=pre, J=J, bind=bind, qe=qe)); return w

# ---- a stage filled ----
out = ['''/-- The mask of the blocks of like parity, as the text has it. -/
theorem like_lt {r : Nat} : 5 * 2 ^ (r % 2) < 16 := by rcases Nat.mod_two_eq_zero_or_one r with e | e <;> rw [e] <;> decide
theorem like_mask {r : Nat} : [r % 2, r % 2 + 2] = (List.range 4).filter (5 * 2 ^ (r % 2)).testBit := by rcases Nat.mod_two_eq_zero_or_one r with e | e <;> rw [e] <;> rfl
''']
UP, DN = {}, {}
for loop, b in ((1, 410), (2, 456)):
    i = b + 29 + loop; J = '(j + 1)'
    acts = {b + 5: ('.wait (emptyAt (g % 8)) (odd (g / 8)) .relaxed .cluster',), b + 6: ('.fence (.restricted (.sharedCluster false))',), b + 9: (f'.arrive {RK} (fullAt (g % 8)) 24576 .relaxed .cluster',), b + 18: ('.elect',),
            i: (f'.load [rk k t.1 % 2, rk k t.1 % 2 + 2] (rowsAt (g % 8) + 8192 * (rk k t.1 / 2)) (fullAt (g % 8)) .tokens (128 * j) {ROW} (slice k t.1 a v)', 'true'), i + 5: (f'.load [{RK}] (colsAt (g % 8)) (fullAt (g % 8)) .weight (128 * j) {COL} (slice k t.1 a v)', 'true')}
    loads = {i: dict(rule=f'Go.loadTo (u := {MASK})', ds='[rk k t.1 % 2, rk k t.1 % 2 + 2]', p=128, arr='(.inl ⟨rfl, rfl⟩)', mask='rfl like_lt like_mask (List.cons_ne_nil _ _)'), i + 5: dict(rule='Go.loadMate', ds=f'[{RK}]', p=384, arr='(.inr ⟨rfl, rfl⟩)', mask='rfl')}
    ov = {b + 23 + loop: (A('(16384 * (g % 8) + 8192 * (rk k t.1 / 2))'), '(below (j := 14) (by omega) (by omega) (by omega) (by omega))'), b + 11: Ind('g % 8 = 7'), b + 12: g8n, b + 14: gpn}
    for e in (1, 0):
        w = go(f'load{loop}_a{e}', b, b + 19, {**FILL[loop], 314: L(1 - e)}, {314, 312, 342, 372}, ov, '{v j g : Nat} ', J=J, acts=acts, split=True, bind=f'∀ u{b+18} z{b+18} : Nat, ', qe=f'{{ q with fl := u{b+18} != 0 }}'); UP[loop, e] = w
    r = {**DONE[loop], **{q: v for q, v in w.r.items() if not str(v).startswith('x') and q != 314}}
    for f in (1, 0):
        r.update({CODE[b + 18].dst[1]: Unk('u', (bool(f), 'hf')), CODE[b + 18].dst[0]: A('z')})
        DN[loop, f] = go(f'load{loop}_b{f}', b + 19, 446 if loop == 1 else 493, r, {q for q in r if q > 318} | {313, 189, 191, 295, 296, 209}, ov, f"{{v j g u z : Nat}} (hj : j < steps k) (hs : slice k t.1 a v < 2 ^ 31) (hf : u {'≠' if f else '='} 0) (hq : q.fl = {'true' if f else 'false'})",
                         pre=SZ + FI, J=J, acts=acts, lead='(fun _ => hq)', fl='hq', load=loads, left=() if f else (i, i + 5))
open(OUT + '/LoadingLines.lean', 'w').write(HEAD % ('LoadingBase', 'The loading warp: a stage filled', 'loading.py') + '\n'.join(out) + TAIL)

# ---- between the fillings: registers that only pass through are variables ----
out = []
C = {446: A('((4294967297 - min (steps k) 8 + (j + 1)) % 4294967296)')}; C = {446: (C[446], '((a_add ..).trans (by omega))')}
les = lambda v: (L(v), f"((a_les ..).trans ({'ind_one' if v else 'ind_zero'} (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)))")
go('load_next1', 446, 410, DONE[1], {340, 341, 313, 303}, {**C, 448: L(1)}, '{j g : Nat} (hj : j + 1 < min (steps k) 8)')
go('load_out1', 446, 498, DONE[1], {340, 341, 313, 303, 288, 289, 210}, {**C, 448: L(0), 452: les(1)}, '{j g : Nat} (hj : j + 1 = min (steps k) 8) (h8 : steps k ≤ 8)')
go('load_on', 446, 456, DONE[1], {340, 341, 313, 303, 288, 289, 304}, {**C, 448: L(0), 450: (A('(j + 1)'), '((a_mov ..).trans hj.symm)'), 452: les(0), 454: (S, '((a_add ..).trans (by omega))')}, '{j g : Nat} (hj : j + 1 = min (steps k) 8) (h8 : 8 < steps k)')
go('load_next2', 493, 456, DONE[2], {339, 371, 313}, {494: L(1)}, '{j g : Nat} (hj : j + 1 < steps k)')
go('load_out2', 493, 498, DONE[2], {339, 371, 313, 210}, {494: L(0)}, '{j g : Nat} (hj : j + 1 = steps k)')
# the answer read, and the next square
RD = {504: '.wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta', 507: '.answer (v % 2) v', 516: '.fence (.proxy (.sp .shared))', 517: '.fence (.restricted (.sharedCta true))', 521: '.arrive 0 (backAt (v % 2)) 0 .relaxed .cluster', 498: '.wbar'}
RD = {i: (z,) for i, z in RD.items()}
FULL = {**MID, 312: gp, 313: g8, 401: L(1)}; H0, H1 = '(bits (a v) 0 32 / 2)', '(bits (a v) 32 16 / 2)'
for tn in (1, 0):
    dn, ac = [f"(by simp only [a_add, {f}, corner, ht, ite_{'true' if tn else 'false'}])" for f in ('down2', 'across2')]; sh = '((a_shr_div (P := 1) (by decide)).trans (by omega))'
    ov = {576: (A(H0), '(half (by omega))'), 580: (A(H1), '(half (by omega))'), 577: (A(H0), sh), 581: (A(H1), sh), 583: (A(f'(ofInt 32 (({H1} : Nat) - ({H0} : Nat) : Int))'), '(a_sub ..)'), 585: (A(f'(ofInt 32 (({H0} : Nat) - ({H1} : Nat) : Int))'), '(a_sub ..)'),
          584: (A(f'(2 * {H1} + bits (a v) 0 32 % 2)'), '(turnd rfl (by omega))'), 586: (A(f'(2 * {H0} + bits (a v) 32 16 % 2)'), '(turnd rfl (by omega))'), 588: (A('(down2 k t.1 a (v + 1))'), dn), 589: (A('(across2 k t.1 a (v + 1))'), ac),
          591: Ind('v % 2 = 1'), 592: A('((v + 1) % 2)'), 594: A('((v + 1) / 2 % 2)')}
    pre = ('have hh := h.half', 'have hx1 : bits (a v) 0 32 < 4294967296 := bits_lt; have hx2 : bits (a v) 32 16 < 65536 := bits_lt')
    for y in (1, 0):
        go(f"load_{'read' if y else 'last'}{tn}", 498, 382 if y else 596, {**FULL, 265: Ind('¬turned k', (not tn, '(not_not_intro ht)' if tn else 'ht'))}, {315, 316, 192, 193, 210, 265, 401, 10}, ov if y else {q: ov[q] for q in (591, 592, 594)}, f"{{S v : Nat}} (ht : {'' if tn else '¬'}turned k) (hy : {'' if y else '¬'}more (a v) = true)", pre=pre if y else pre[:1], J='(S + 1)', acts=RD, ans=('v', '(v % 2)'), more=(bool(y), 'hy'), yes='hy')
# the way in
PL = ('have hpl := (h.place t.1.isLt).2.2.2',)
bit = lambda j: f'((a_bit (k := {j}) rfl (by decide)).trans (by omega))'; shl = lambda p: f'((a_shl (P := {p}) (by decide)).trans rfl)'
ov = {348: (L(0), '(a_sar (P := 2 ^ 31) (by omega) (by decide) (by omega))'), 351: (S, '(a_sar (P := 128) (by omega) (by decide) (by unfold steps; omega))'), 352: (S8, '((a_min (by omega) (by omega)).trans (by omega))'), 362: (A('(K k - 1)'), '((a_add ..).trans (by omega))'), 363: L(1),
      365: (A('(min (steps k) 8 - 1)'), '((a_add ..).trans (by omega))'), 366: (S8, '((a_add ..).trans (by omega))'), 367: FIX[304], 368: (FIX[305], '(a_neg (by omega) (by omega))'), 369: RH.mul(64), 370: (A('(cx k t.1 * 128 % 2 ^ 32)'), shl(128)), 371: (RO.mul(128), bit(7)), 372: (FIX[309], '(above (j := 7) (by omega) (by omega) (by omega) (by omega))'),
      373: (A('(cx k t.1 * 64 % 2 ^ 32)'), shl(64)), 374: (FIX[311], bit(6))}
OP = {8: A('x8'), 9: A('x9'), 10: L(262144), 13: A('(K k)'), 23: A(RK), 187: A('(cx k t.1)'), 189: RH.mul(8192), 191: MASK, 192: CX, 193: CY, 208: A('(across2 k t.1 (fun _ => 0) 0)'), 209: L(0), 210: L(0), 212: A('(down2 k t.1 (fun _ => 0) 0)'), 265: Ind('¬turned k'), 283: L(0)}
for e in (1, 0):
    w = T(346, {**OP, 49: L(e)}, over=ov).start(); w.run(382); out.append(w.theorem(f'load_in{e}', '{x8 x9 : Nat}', pre=SZ + PL))
# a square's head
DV = '(down2 k t.1 a v)'; ADD = f'(({DV} + {DV} / 2 ^ 31) % 2 ^ 32)'
for r0 in (1, 0):
    ov = {382: (Ind(f'¬{RK} = 0', (not r0, '(not_not_intro hr)' if r0 else 'hr')), '(neInd (by omega))'), 393: Ind('v % 2 = 1'), 394: A('((v + 1) % 2)'), 396: A('(1 - (v + 1) / 2 % 2)'), 397: L(0), 398: A(f'({DV} / 2 ^ 31)'), 399: (A(ADD), '(a_add ..)'), 400: (A(f'({ADD} * 128 % 2 ^ 32)'), '(a_shl (P := 128) (by decide))'), 401: (FR, '((highs (by omega)).trans rfl)'),
          402: (ROW, '(above (j := 8) (by omega) (by omega) (by omega) (by omega))'), 403: (FC, '((a_shl (P := 128) (by decide)).trans rfl)'), 404: (COL, '(below (j := 7) (by omega) (by omega) (by omega) (by omega))')}
    r = {**HEADR, 317: A('(v % 2)'), 318: A('(1 - v / 2 % 2)')}
    go(f'load_head{r0}', 382, 410, r, {23, 309, 311, 212, 208, 313, 290, 305} | ({317, 318} if r0 else set()), ov, f"{{v g : Nat}} (hr : {'' if r0 else '¬'}{RK} = 0)", pre=SZ + FI + (f'have hdv : {DV} < 4294967296 := Nat.mod_lt _ (by decide)',),
       acts={389: ('.wait (askedAt (v % 2)) (odd (v / 2)) .acquire .cta',), 391: ('.arrive 0 (goAt (v % 2)) 0 .release .cta',)}, rank={391: 'hr.symm'})
# the end
ov = {}; acts = {601 + 9 * i: (f'.wait (emptyAt ((g + {i}) % 8)) (odd ((g + {i}) / 8)) .relaxed .cluster',) for i in range(8)}
for i in range(7):
    b = 602 + 9 * i; ov[b + 1] = Ind(f'(g + {i}) % 8 = 7'); ov[b + 2] = A(f'((g + {i + 1}) % 8)'); ov[b + 4] = A(f'(1 - (g + {i + 1}) / 8 % 2)')
w = T(596, {312: gp, 313: g8}, over=ov, acts=acts).start()
while w.pc != 1781: w.step()
w.step(); out.append(w.theorem('load_end', '{V g : Nat}', V='(V + 1)', tail=1, F='[]')); NE = w.n
open(OUT + '/LoadingRest.lean', 'w').write(HEAD % ('LoadingBase', 'The loading warp: between the fillings, the answer read, and the end', 'loading.py') + '\n'.join(out) + TAIL)

# ---- joined ----
def ab(nm, pc, r): return f'abbrev l{nm} {{k : KLaunch}} (t : Thread k) (a : Nat → Nat) (x v g j : Nat) : Regs :=\n  [' + ', '.join(f'({q}, {v})' for q, v in regs_at(pc, r).items()) + ']\n'
def ents(ws):
    es = []; dm = 0
    for w in ws:
        for l, m, act, lead in w.ents: es.append(f'⟨v + 1, j + 1, {l}, {"m" if m + dm == 0 else f"m + {m + dm}"}, {act}, {lead}⟩')
        dm += w.dm
    return '[' + ', '.join(es) + ']'
o = [ab('Fill1', 410, FILL[1]), ab('Out1', 446, DONE[1]), ab('Fill2', 456, FILL[2]), ab('Out2', 493, DONE[2]), ab('Full', 498, FULL), ab('Head', 382, HEADR)]
for loop, b in ((1, 410), (2, 456)):
    for e in (1, 0): o.append(f"theorem ent{loop}_{e} (hw : {'' if e else '¬'}ln t = el t) {{v j g : Nat}} : load1 k t.1 (ln t) (el t) a v j g m {b} =\n    {ents([UP[loop, e], DN[loop, 1]])} := by\n  unfold load1; simp only [hw, ite_true, ite_false]; rfl\n")
    nb = max(DN[loop, 1].n, DN[loop, 0].n); pc = 446 if loop == 1 else 493; C_ = UP[loop, 1].n + nb
    o.append(f"""theorem fill{loop} (h : Setup k d) {{v j g x : Nat}} (hx : x = if ln t = el t then 0 else 1) (hj : j < steps k) (hs : slice k t.1 a v < 2 ^ 31)
    (cont : ∀ q' : St, Go k d t a n {pc} (m + 1) 2 q' (lOut{loop} t a x v g j) F) :
    Go k d t a (n + {C_}) {b} m 2 q (lFill{loop} t a x v g j) (load1 k t.1 (ln t) (el t) a v j g m {b} ++ F) := by
  have tail (u z : Nat) :=
    let c := cont {{ q with fl := u != 0 }}
    show Go k d t a (n + {nb}) _ _ _ {{ q with fl := u != 0 }} _ _ from
    dite (u = 0) (fun hu => (load{loop}_b0 (g := g) (z := z) h hj hs hu (by simp [hu]) c).mono (by omega)) (fun hu => (load{loop}_b1 (g := g) (z := z) h hj hs hu (by simpa using hu) c).mono (by omega))
  by_cases hw : ln t = el t
  · rw [ent{loop}_1 hw]; obtain rfl : x = 0 := by rw [hx, ite_eq_left hw]
    exact (load{loop}_a1 h tail).mono (by omega)
  · rw [ent{loop}_0 hw]; obtain rfl : x = 1 := by rw [hx, ite_eq_right hw]
    exact (load{loop}_a0 h tail).mono (by omega)
""")
open(OUT + '/LoadingFill.lean', 'w').write(HEAD % ('LoadingLines', 'The loading warp: a stage filled, whichever lane is elected', 'loading.py') + '\n'.join(o) + TAIL)
print('steps', {q: w.n for q, w in {**UP, **{(l, f, 'b'): w for (l, f), w in DN.items()}}.items()}, NE)
