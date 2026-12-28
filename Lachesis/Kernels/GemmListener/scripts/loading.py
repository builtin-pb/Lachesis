"""The warp that loads: its walks, one for all ranks, and what joins them."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from walk import *
S, S8 = A('(steps k)'), A('(min (steps k) 8)'); PG = 4398046511104 + 262144
FR, FC, SL = A('(firstRow k t.1 a v)'), A('(firstCol k t.1 a v)'), A('(slice k t.1 a v)')
CX, CY, RO, RH = A('(cx k t.1 % 2)'), A('(cy k t.1 % 2)'), A('(rk k t.1 % 2)'), A('(rk k t.1 / 2)')
g8, gp = A('(g % 8)'), A('(1 - g / 8 % 2)'); g8n, gpn = A('((g + 1) % 8)'), A('(1 - (g + 1) / 8 % 2)')
MASK = A('(5 * 2 ^ (rk k t.1 % 2))'); ROW, COL = FR + RO.mul(128) + RH.mul(64), FC + RO.mul(64)
FIX = {10: L(262144), 23: A(RK), 196: MASK, 197: CX, 198: CY, 222: L(0), 281: A('(field k 1968 4)'), 306: S, 307: S8, 308: A('(K k)') + L(254), 313: L(PG + 128), 314: L(PG + 384), 316: Adr(RK, RH.mul(8192)),
       323: S8, 324: A('(steps k - min (steps k) 8)'), 325: A('((4294967297 - min (steps k) 8) % 4294967296)'), 329: RO.mul(128) + RH.mul(64), 331: RO.mul(64), 334: A('x')}
# the counters of the turns with the asking warp, which only the first block moves
def T4(v): return {337: A(f'(if rk k t.1 = 0 then {v} % 2 else 0)'), 338: A(f'(if rk k t.1 = 0 then 1 - {v} / 2 % 2 else 1)')}
MID = {**FIX, 221: SL, 333: A('(v % 2)'), 335: A('(v / 2 % 2)'), **T4('(v + 1)'), 356: ROW, 358: COL}
HEADR = {**FIX, 224: A('(down2 k t.1 a v)'), 220: A('(across2 k t.1 a v)'), 221: SL, 332: gp, 333: A('(v % 2)'), 335: A('(v / 2 % 2)'), 336: g8, **T4('v')}
LO1 = {366: A('j').mul(128), 367: A('((4294967297 - min (steps k) 8 + j) % 4294967296)')}
FILL = {1: {**MID, 332: gp, **LO1, 368: g8}, 2: {**MID, 332: gp, 365: A('j'), 408: S, 409: g8}}
DONE = {l: {**r, 332: gpn, 336: g8n} for l, r in FILL.items()}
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
for loop, b in ((1, 437), (2, 494)):
    i = b + 33 + loop; J = '(j + 1)'
    acts = {b + 5: ('.wait (emptyAt (g % 8)) (odd (g / 8)) .relaxed .cluster',), b + 6: ('.fence (.restricted (.sharedCluster false))',), b + 9: (f'.arrive {RK} (fullAt (g % 8)) 24576 .relaxed .cluster',), b + 19: ('.query (emptyAt ((g + 1) % 8)) (odd ((g + 1) / 8)) .cta',), b + 24: ('.elect',),
            i: (f'.load [rk k t.1 % 2, rk k t.1 % 2 + 2] (rowsAt (g % 8) + 8192 * (rk k t.1 / 2)) (fullAt (g % 8)) .tokens (128 * j) {ROW} (slice k t.1 a v)', 'true'), i + 6: (f'.load [{RK}] (colsAt (g % 8)) (fullAt (g % 8)) .weight (128 * j) {COL} (slice k t.1 a v)', 'true')}
    loads = {i: dict(rule=f'Go.loadTo (u := {MASK})', ds='[rk k t.1 % 2, rk k t.1 % 2 + 2]', p=128, arr='(.inl ⟨rfl, rfl⟩)', mask='rfl like_lt like_mask (List.cons_ne_nil _ _)'), i + 6: dict(rule='Go.loadMate', ds=f'[{RK}]', p=384, arr='(.inr ⟨rfl, rfl⟩)', mask='rfl')}
    ov = {b + 11: Ind('g % 8 = 7'), b + 12: g8n, b + 14: gpn}
    for e in (1, 0):
        w = go(f'load{loop}_a{e}', b, b + 25, {**FILL[loop], 334: L(1 - e)}, {334, 332, 368, 409}, ov, '{v j g : Nat} ', J=J, acts=acts, split=True, bind=f'∀ u{b+24} z{b+24} : Nat, ', qe=f'{{ q with fl := u{b+24} != 0 }}'); UP[loop, e] = w
    r = {**DONE[loop], **{q: v for q, v in w.r.items() if not str(v).startswith('x') and q != 334}}
    for f in (1, 0):
        r.update({CODE[b + 24].dst[1]: Unk('u', (bool(f), 'hf')), CODE[b + 24].dst[0]: A('z')})
        DN[loop, f] = go(f'load{loop}_b{f}', b + 25, 478 if loop == 1 else 536, r, {q for q in r if q > 334 and q not in (337, 338)} | {316, 196, 313, 314, 221}, {}, f"{{v j g u z : Nat}} (hj : j < steps k) (hs : slice k t.1 a v < 2 ^ 31) (hf : u {'≠' if f else '='} 0) (hq : q.fl = {'true' if f else 'false'})",
                         pre=SZ + FI, J=J, acts=acts, lead='(fun _ => hq)', fl='hq', load=loads, left=() if f else (i, i + 6))
open(OUT + '/LoadingLines.lean', 'w').write(HEAD % ('LoadingBase', 'The loading warp: a stage filled', 'loading.py') + '\n'.join(out) + TAIL)

# ---- between the fillings: registers that only pass through are variables ----
out = []
C = {478: A('((4294967297 - min (steps k) 8 + (j + 1)) % 4294967296)')}; C = {478: (C[478], '((a_add ..).trans (by omega))')}
les = lambda v: (L(v), f"((a_les ..).trans ({'ind_one' if v else 'ind_zero'} (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)))")
go('load_next1', 478, 437, DONE[1], {366, 367, 336, 323}, {**C, 480: L(1)}, '{j g : Nat} (hj : j + 1 < min (steps k) 8)')
NX = {489: ('.query (emptyAt ((g + 1) % 8)) (odd ((g + 1) / 8)) .cta',)}
go('load_out1', 478, 540, DONE[1], {332, 366, 367, 336, 323, 306, 307}, {**C, 480: L(0), 484: les(1)}, '{j g : Nat} (hj : j + 1 = min (steps k) 8) (h8 : steps k ≤ 8)', J='(j + 1)', acts=NX)
go('load_on', 478, 494, DONE[1], {332, 366, 367, 336, 323, 306, 307, 324}, {**C, 480: L(0), 482: (A('(j + 1)'), '((a_mov ..).trans hj.symm)'), 484: les(0), 492: (S, '((a_add ..).trans (by omega))')}, '{j g : Nat} (hj : j + 1 = min (steps k) 8) (h8 : 8 < steps k)', J='(j + 1)', acts=NX)
go('load_next2', 536, 494, DONE[2], {365, 408, 336}, {537: L(1)}, '{j g : Nat} (hj : j + 1 < steps k)')
go('load_out2', 536, 540, DONE[2], {365, 408, 336}, {537: L(0)}, '{j g : Nat} (hj : j + 1 = steps k)')
# the answer read, and the next square
RD = {546: '.wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta', 549: '.answer (v % 2) v', 558: '.fence (.proxy (.sp .shared))', 559: '.fence (.restricted (.sharedCta true))', 563: '.arrive 0 (backAt (v % 2)) 0 .relaxed .cluster', 540: '.wbar'}
RD = {i: (z,) for i, z in RD.items()}
FULL = {**MID, 332: gp, 336: g8}; H0, H1 = '(bits (a v) 0 32 / 2)', '(bits (a v) 32 16 / 2)'
for tn in (1, 0):
    dn, ac = [f"(by simp only [a_add, {f}, corner, ht, ite_{'true' if tn else 'false'}])" for f in ('down2', 'across2')]; sh = '((a_shr_div (P := 1) (by decide)).trans (by omega))'
    ov = {618: (L(1 - tn), '(by rw [ho]; rfl)'), 624: (A(H0), '(half (by omega))'), 628: (A(H1), '(half (by omega))'), 625: (A(H0), sh), 629: (A(H1), sh), 631: (A(f'(ofInt 32 (({H1} : Nat) - ({H0} : Nat) : Int))'), '(a_sub ..)'), 633: (A(f'(ofInt 32 (({H0} : Nat) - ({H1} : Nat) : Int))'), '(a_sub ..)'),
          632: (A(f'(2 * {H1} + bits (a v) 0 32 % 2)'), '(turnd rfl (by omega))'), 634: (A(f'(2 * {H0} + bits (a v) 32 16 % 2)'), '(turnd rfl (by omega))'), 636: (A('(down2 k t.1 a (v + 1))'), dn), 637: (A('(across2 k t.1 a (v + 1))'), ac),
          639: Ind('v % 2 = 1'), 640: A('((v + 1) % 2)'), 642: A('((v + 1) / 2 % 2)')}
    pre = (f"have ho : field k 1968 4 = {tn} := by rw [h.host.order]; simp [ht]", 'have hh := h.half', 'have hx1 : bits (a v) 0 32 < 4294967296 := bits_lt; have hx2 : bits (a v) 32 16 < 65536 := bits_lt')
    for y in (1, 0):
        go(f"load_{'read' if y else 'last'}{tn}", 540, 403 if y else 644, FULL, {333, 335, 197, 198, 222, 281, 10}, ov if y else {q: ov[q] for q in (618, 639, 640, 642)}, f"{{S v : Nat}} (ht : {'' if tn else '¬'}turned k) (hy : {'' if y else '¬'}more (a v) = true)", pre=pre if y else pre[:2], J='(S + 1)', acts=RD, ans=('v', '(v % 2)'), more=(bool(y), 'hy'), yes='hy')
# the way in
PL = ('have hpl := (h.place t.1.isLt).2.2.2',)
bit = lambda j: f'((a_bit (k := {j}) rfl (by decide)).trans (by omega))'; shl = lambda p: f'((a_shl (P := {p}) (by decide)).trans rfl)'
ov = {365: (RH.mul(8192), bit(13)), 367: (L(0), '(a_sar (P := 2 ^ 31) (by omega) (by decide) (by omega))'), 370: (S, '(a_sar (P := 128) (by omega) (by decide) (by unfold steps; omega))'), 371: (S8, '((a_min (by omega) (by omega)).trans (by omega))'), 383: (A('(K k - 1)'), '((a_add ..).trans (by omega))'), 384: L(1),
      386: (A('(min (steps k) 8 - 1)'), '((a_add ..).trans (by omega))'), 387: (S8, '((a_add ..).trans (by omega))'), 388: FIX[324], 389: (FIX[325], '(a_neg (by omega) (by omega))'), 390: RH.mul(64), 391: (A('(cx k t.1 * 128 % 2 ^ 32)'), shl(128)), 392: (RO.mul(128), bit(7)), 393: (FIX[329], '(above (j := 7) (by omega) (by omega) (by omega) (by omega))'),
      394: (A('(cx k t.1 * 64 % 2 ^ 32)'), shl(64)), 395: (FIX[331], bit(6))}
OP = {8: A('x8'), 9: A('x9'), 10: L(262144), 13: A('(K k)'), 23: A(RK), 194: A('(cx k t.1)'), 196: MASK, 197: CX, 198: CY, 220: A('(across2 k t.1 (fun _ => 0) 0)'), 221: L(0), 222: L(0), 224: A('(down2 k t.1 (fun _ => 0) 0)'), 281: A('(field k 1968 4)'), 299: L(0)}
for e in (1, 0):
    w = T(363, {**OP, 52: L(e)}, over=ov).start(); w.run(403); out.append(w.theorem(f'load_in{e}', '{x8 x9 : Nat}', pre=SZ + PL))
# a square's head
DV = '(down2 k t.1 a v)'; ADD = f'(({DV} + {DV} / 2 ^ 31) % 2 ^ 32)'
for r0 in (1, 0):
    ov = {403: (Ind(f'¬{RK} = 0', (not r0, '(not_not_intro hr)' if r0 else 'hr')), '(neInd (by omega))'), 414: Ind('v % 2 = 1'), 415: A('((v + 1) % 2)'), 417: A('(1 - (v + 1) / 2 % 2)'), 418: L(0), 419: A(f'({DV} / 2 ^ 31)'), 420: (A(ADD), '(a_add ..)'), 421: (A(f'({ADD} * 128 % 2 ^ 32)'), '(a_shl (P := 128) (by decide))'), 422: (FR, '((highs (by omega)).trans rfl)'),
          423: (ROW, '(above (j := 8) (by omega) (by omega) (by omega) (by omega))'), 424: (FC, '((a_shl (P := 128) (by decide)).trans rfl)'), 425: (COL, '(below (j := 7) (by omega) (by omega) (by omega) (by omega))')}
    r = {**HEADR, 337: A('(v % 2)'), 338: A('(1 - v / 2 % 2)')}
    go(f'load_head{r0}', 403, 437, r, {23, 329, 331, 224, 220, 332, 336, 308, 325} | ({337, 338} if r0 else set()), ov, f"{{v g : Nat}} (hr : {'' if r0 else '¬'}{RK} = 0)", pre=SZ + FI + (f'have hdv : {DV} < 4294967296 := Nat.mod_lt _ (by decide)',),
       acts={410: ('.wait (askedAt (v % 2)) (odd (v / 2)) .acquire .cta',), 412: ('.arrive 0 (goAt (v % 2)) 0 .release .cta',), 430: ('.query (emptyAt (g % 8)) (odd (g / 8)) .cta',)}, rank={412: 'hr.symm'})
# the end
ov = {}; acts = {649 + 9 * i: (f'.wait (emptyAt ((g + {i}) % 8)) (odd ((g + {i}) / 8)) .relaxed .cluster',) for i in range(8)}
for i in range(7):
    b = 650 + 9 * i; ov[b + 1] = Ind(f'(g + {i}) % 8 = 7'); ov[b + 2] = A(f'((g + {i + 1}) % 8)'); ov[b + 4] = A(f'(1 - (g + {i + 1}) / 8 % 2)')
w = T(644, {332: gp, 336: g8}, over=ov, acts=acts).start()
while w.pc != 1956: w.step()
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
o = [ab('Fill1', 437, FILL[1]), ab('Out1', 478, DONE[1]), ab('Fill2', 494, FILL[2]), ab('Out2', 536, DONE[2]), ab('Full', 540, FULL), ab('Head', 403, HEADR)]
for loop, b in ((1, 437), (2, 494)):
    for e in (1, 0): o.append(f"theorem ent{loop}_{e} (hw : {'' if e else '¬'}ln t = el t) {{v j g : Nat}} : load1 k t.1 (ln t) (el t) a v j g m {b} =\n    {ents([UP[loop, e], DN[loop, 1]])} ++ (if j + 1 = min (steps k) 8 then [⟨v + 1, j + 1, 489, m + 1, {NX[489][0]}, false⟩] else []) := by\n  unfold load1; simp only [hw, ite_true, ite_false]; rfl\n")
    nb = max(DN[loop, 1].n, DN[loop, 0].n); pc = 478 if loop == 1 else 536; C_ = UP[loop, 1].n + nb
    o.append(f"""theorem fill{loop} (h : Setup k d) {{v j g x : Nat}} (hx : x = if ln t = el t then 0 else 1) (hj : j < steps k) (hs : slice k t.1 a v < 2 ^ 31)
    (cont : ∀ q' : St, Go k d t a n {pc} (m + 1) 2 q' (lOut{loop} t a x v g j) ((if j + 1 = min (steps k) 8 then [⟨v + 1, j + 1, 489, m + 1, {NX[489][0]}, false⟩] else []) ++ F)) :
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
