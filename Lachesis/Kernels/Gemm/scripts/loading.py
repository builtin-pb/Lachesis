"""The warp that loads: its walks for each rank of the block, and what joins them."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from walk import *
S, S8 = A('(steps k)'), A('(min (steps k) 8)')
PG = 4398046511104 + 262144
FR, FC, SL = A('(firstRow k t.1 a v)'), A('(firstCol k t.1 a v)'), A('(slice k t.1 a v)')
CXL, CYL = A('(cx k t.1 % 2)'), A('(cy k t.1 % 2)')
g8, gp = A('(g % 8)'), A('(1 - g / 8 % 2)'); g8n, gpn = A('((g + 1) % 8)'), A('(1 - (g + 1) / 8 % 2)')
def fixed(R, e):
    to = ((R ^ 1) - R) * 2 ** 24 % 2 ** 32
    return {10: L(262144), 23: L(R), 194: L(R % 2), 199: L(to), 204: L((to + (8192 if R == 3 else 0)) % 2 ** 32), 207: L(2 ** (R + 1)), 211: L(2 ** (R + 1) if R % 2 == 0 else 5), 212: CXL, 213: CYL, 242: L(0), 300: A('(field k 1968 4)'),
            323: S, 324: S8, 325: A('(K k)') + L(254), 330: L(PG + 128), 331: L(PG + 384), 333: Adr('(mate (rk k t.1))', 0), 340: S8, 341: A('(steps k - min (steps k) 8)'), 342: A('((4294967297 - min (steps k) 8) % 4294967296)'),
            346: L((64 if R == 3 else 0) + (128 if R % 2 == 0 else 0)), 348: L(64 if R % 2 == 0 else 0), 351: L(1 - e)}
# the counters of the turns with the asking warp, which only the first block moves: in a square's head, and behind it
def T4H(R): return {354: A('(v % 2)'), 355: A('(1 - v / 2 % 2)')} if R == 0 else {354: L(0), 355: L(1)}
def T4M(R): return {354: A('((v + 1) % 2)'), 355: A('(1 - (v + 1) / 2 % 2)')} if R == 0 else {354: L(0), 355: L(1)}
def head(R, e): return {**fixed(R, e), 193: A('(down2 k t.1 a v)'), 240: A('(across2 k t.1 a v)'), 241: SL, 349: gp, 350: A('(v % 2)'), 352: A('(v / 2 % 2)'), 353: g8, **T4H(R)}
YS = {0: (128, 192), 1: (0,), 2: (128, 192), 3: (64,)}
DS = {0: '[1]', 1: '[0, 2]', 2: '[3]', 3: '[0, 2]'}
out = []; asm = []
MA = {459: g8n, 461: gpn, 515: g8n, 517: gpn}
def W_(pc, regs, R, e, over, **o): return W(pc, regs_at(pc, regs), over={**MA, **over}, R=R, e=e, **o).start()
class W(Walk):
    def step(s):
        pc = s.pc; R = s.o['R']; x = CODE[pc]
        skip = x.g is not None and x.k != 'bra' and s.truth(x.g)[0] != x.gs
        act = s.o.get('acts', {}).get(pc)
        if act and not skip: s.entry(act[0], act[1] if len(act) > 1 else 'false')
        super().step()
B1, A0 = {}, {}
def fill(R, e, loop):
    b = 448 if loop == 1 else 504; J = '(j + 1)'
    J2 = {479: 0, 484: 1, 492: 2, 536: 0, 541: 1, 547: 2}
    F0 = {**fixed(R, e), 241: SL, 349: gp, 350: A('(v % 2)'), 352: A('(v / 2 % 2)'), 353: g8, **T4M(R), 373: FR + L(YS[R][0]), 375: FC + L(64 if R % 2 == 0 else 0)}
    j128 = A('j').mul(128)
    F1 = {**F0, 377: FR + L(YS[R][0] + 64), 378: j128, 379: A('((4294967297 - min (steps k) 8 + j) % 4294967296)'), 380: g8} if loop == 1 else {**F0, 376: A('j'), 416: S, 417: FR + L(YS[R][0] + 64), 418: g8}
    hy = f'(hr : rk k t.1 = {R}) '; mt = [f'have hm8 : mate (rk k t.1) = {R ^ 1} := by rw [hr]; rfl', f'have hl8 : lead (rk k t.1) = {R - R % 2} := by rw [hr]; rfl', 'have hz := h.sizes']
    rows = lambda i: f".load {DS[R]} (rowsAt (g % 8) + {8192 if R == 3 or i == 1 else 0}) (fullAt (g % 8)) .tokens (128 * j) (firstRow k t.1 a v + {YS[R][i]}) (slice k t.1 a v)"
    cols = f".load [{R ^ 1}] (colsAt (g % 8)) (fullAt (g % 8)) .weight (128 * j) (firstCol k t.1 a v + {64 if R % 2 == 0 else 0}) (slice k t.1 a v)"
    acts = {b + 5: ('.wait (emptyAt (g % 8)) (odd (g / 8)) .acquire .cluster',), b + 8: (f'.arrive {R} (fullAt (g % 8)) 49152 .release .cta',), b + 17: ('.elect',),
            (479 if loop == 1 else 536): (rows(0), 'true'), (492 if loop == 1 else 547): (cols, 'true')}
    if R % 2 == 0: acts[484 if loop == 1 else 541] = (rows(1), 'true')
    Mk = lambda u, ds: f"(.inr ⟨_, rfl, rfl, by decide, by decide, by decide⟩)"
    own = 2 ** (R + 1) if R % 2 == 0 else 5
    ld = lambda o: dict(rule=f'Go.loadTo (u := {own})', ds=DS[R], p=128, arr='(.inl ⟨rfl, rfl⟩)', mask='rfl (by decide) (by decide) (by decide)')
    lc = dict(rule='Go.loadMate', ds=f'[{R ^ 1}]', p=384, arr='(.inr ⟨rfl, rfl⟩)', mask='(by rw [hm8])')
    loads = {479: ld(0), 484: ld(1), 536: ld(0), 541: ld(1), 492: lc, 547: lc}
    d = 8192 if R == 3 else 0
    MT = '(mate (rk k t.1))'; st = "(sTo (r' := mate (rk k t.1)) (o := {}) (by omega) (by omega) (by omega) (by omega))"
    base = Adr(MT, g8.mul(16384) + L(d))
    over = {390: 0}
    over = {458: Ind('g % 8 = 7'), 514: Ind('g % 8 = 7'), 475: (base, st.format(g8.mul(16384) + L(d))), 532: (base, st.format(g8.mul(16384) + L(d))), 488: (Adr(MT, g8.mul(8192)), st.format(g8.mul(8192))), 543: Adr(MT, g8.mul(8192)),
            493: (A('((4294967297 - min (steps k) 8 + (j + 1)) % 4294967296)'), '((a_add ..).trans (by omega))')}
    nm = f'load{loop}_{R}'
    # up to the election
    w = W_(b, F1, R, e, over, acts=acts, split=True, rank={b + 8: '(by rw [hr])'}); w.run(b + 18)
    out.append(w.theorem(f'{nm}_a{e}', hy + f'{{v j g : Nat}} (hj : j < 8 ∨ j < steps k)', J=J, pre=mt, bind=f'∀ u{b+17} z{b+17} : Nat, ', qe=f'{{ q with fl := u{b+17} != 0 }}'))
    A0[R, loop, e] = w
    if e == 1: return w
    r = w.r; fr, zr = CODE[b + 17].dst[1], CODE[b + 17].dst[0]
    e2 = b + 45 if loop == 1 else 548
    for f in (1, 0):
        x = W_(b + 18, {**r, 351: A('x'), fr: Unk('u', (bool(f), 'hf')), zr: A('z')}, R, e, over, acts=acts, lead='(fun _ => hq)', fl='hq', load=loads)
        if not f:
            for q in sorted(q for q in acts if len(acts[q]) > 1): x.out.append('  refine Go.leave rfl hq ?_'); x.n += 1; x.ents.append((q, 0, acts[q][0], 'true'))
        x.run(e2)
        if f: B1[R, loop] = x
        out.append(x.theorem(f'{nm}_b{f}', hy + f"{{v j g z u x : Nat}} (hj : j < steps k) (hs : slice k t.1 a v < 2 ^ 31) (hf : u {'≠' if f else '='} 0) (hq : q.fl = {'true' if f else 'false'})", J=J,
                             pre=mt + ['have hfr : firstRow k t.1 a v % 256 = 0 ∧ firstRow k t.1 a v < 4294967296 := first_row', 'have hfc : firstCol k t.1 a v % 128 = 0 ∧ firstCol k t.1 a v < 4294967296 := first_col']))
    return x
ends = {}
for R in range(4):
    for loop in (1, 2):
        if R % 2 == 0: ends[R, loop, 1] = fill(R, 1, loop)
        ends[R, loop] = fill(R, 0, loop)
def ents(ws):
    es = []; dm = 0
    for w in ws:
        for l, m, act, lead in w.ents: es.append(f'⟨v + 1, j + 1, {l}, {"m" if m + dm == 0 else f"m + {m + dm}"}, {act}, {lead}⟩')
        dm += w.dm
    return '[' + ', '.join(es) + ']'
open(OUT + '/LoadingLines.lean', 'w').write(HEAD % ('LoadingBase', 'The loading warp: a stage filled', 'loading.py') + '\n'.join(out) + TAIL)

# ---- what does not depend on the rank: registers that only pass through are variables ----
out = []
def passing(pc, regs, read):
    r = regs_at(pc, regs); vs = [q for q in r if q not in read]
    return {q: (A(f'x{q}') if q in vs else v) for q, v in r.items()}, '{' + ' '.join(f'x{q}' for q in vs) + ' : Nat} ' if vs else ''
class T(Walk):
    def step(s):
        x = CODE[s.pc]; act = s.o.get('acts', {}).get(s.pc)
        if act: s.entry(act)
        super().step()
SZ = ['have hz := h.sizes']
def go(name, pc, stop, regs, read, over, hy, pre=(), **o):
    r, vs = passing(pc, regs, read); w = T(pc, r, over=over, **{k: v for k, v in o.items() if k not in ('V', 'J')}).start(); w.run(stop); out.append(w.theorem(name, vs + hy, pre=pre, **{k: v for k, v in o.items() if k in ('V', 'J')})); return w
FX = fixed(0, 0)
VR = {**FX, 241: SL, 349: gpn, 350: A('(v % 2)'), 352: A('(v / 2 % 2)'), 353: g8n, 354: A('(v % 2)'), 355: A('(1 - v / 2 % 2)'), 373: FR, 375: FC}
# behind a filling: again, on to the second loop, or out
F1 = {**VR, 377: FR, 378: A('j').mul(128), 379: A('((4294967297 - min (steps k) 8 + j) % 4294967296)'), 380: g8}
o493 = {493: (A('((4294967297 - min (steps k) 8 + (j + 1)) % 4294967296)'), '((a_add ..).trans (by omega))')}
go('load_next1', 493, 448, F1, {378, 379, 353, 340}, {**o493, 495: L(1)}, '{j g : Nat} (hj : j + 1 < min (steps k) 8)', SZ)
go('load_on', 493, 504, F1, {378, 379, 353, 340, 323, 324, 341, 373}, {**o493, 495: L(0), 499: (L(0), '((a_les ..).trans (ind_zero (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)))'), 501: S, 502: 'any'}, '{y j g : Nat} (hj : j + 1 = min (steps k) 8) (h8 : 8 < steps k)', SZ, any=lambda op, a: '⟨_, (gives_apply rfl).2 rfl⟩') if 0 else None
go('load_out1', 493, 552, F1, {378, 379, 353, 340, 323, 324}, {**o493, 495: L(0), 499: (L(1), '((a_les ..).trans (ind_one (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)))')}, '{j g : Nat} (hj : j + 1 = min (steps k) 8) (h8 : steps k ≤ 8)', SZ)
F1b = {**F1, 373: A('y')}
go('load_on', 493, 504, F1b, {378, 379, 353, 340, 323, 324, 341, 373}, {**o493, 495: L(0), 497: (A('(j + 1)'), '((a_mov ..).trans hj.symm)'), 499: (L(0), '((a_les ..).trans (ind_zero (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)))'), 501: (S, '((a_add ..).trans (by omega))')},
   '{y j g : Nat} (hy : y + 64 < 2 ^ 32) (hj : j + 1 = min (steps k) 8) (h8 : 8 < steps k)', SZ)
F2 = {**VR, 376: A('j'), 416: S, 417: FR, 418: g8}
go('load_next2', 548, 504, F2, {376, 416, 353}, {549: L(1)}, '{j g : Nat} (hj : j + 1 < steps k)', SZ)
go('load_out2', 548, 552, F2, {376, 416, 353}, {549: L(0)}, '{j g : Nat} (hj : j + 1 = steps k)', SZ)
# the answer read, and the next square
RD = {558: '.wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta', 561: '.answer (v % 2) v', 570: '.fence (.proxy (.sp .shared))', 571: '.fence (.restricted (.sharedCta true))', 575: '.arrive 0 (backAt (v % 2)) 0 .relaxed .cluster', 552: '.wbar'}
X, Y = A('(bits (a v) 0 32)'), A('(bits (a v) 32 16)')
for tn in (1, 0):
    dn = f"(by simp only [a_add, down2, corner, ht, ite_{'true' if tn else 'false'}])"; ac = f"(by simp only [a_add, across2, corner, ht, ite_{'true' if tn else 'false'}])"
    ov = {630: (L(1 - tn), f'(by rw [ho]; rfl)'), 636: (A('(bits (a v) 0 32 / 2)'), '(half (by omega))'), 640: (A('(bits (a v) 32 16 / 2)'), '(half (by omega))'), 637: (A('(bits (a v) 0 32 / 2)'), '((a_shr_div (P := 1) (by decide)).trans (by omega))'), 641: (A('(bits (a v) 32 16 / 2)'), '((a_shr_div (P := 1) (by decide)).trans (by omega))'),
          643: (A('(ofInt 32 ((bits (a v) 32 16 / 2 : Nat) - (bits (a v) 0 32 / 2 : Nat) : Int))'), 'a_sub ..'.join(['(', ')'])), 645: (A('(ofInt 32 ((bits (a v) 0 32 / 2 : Nat) - (bits (a v) 32 16 / 2 : Nat) : Int))'), '(a_sub ..)'),
          644: (A('(2 * (bits (a v) 32 16 / 2) + bits (a v) 0 32 % 2)'), '(turnd rfl (by omega))'), 646: (A('(2 * (bits (a v) 0 32 / 2) + bits (a v) 32 16 % 2)'), '(turnd rfl (by omega))'),
          648: (A('(down2 k t.1 a (v + 1))'), dn), 649: (A('(across2 k t.1 a (v + 1))'), ac), 651: Ind('v % 2 = 1'), 652: A('((v + 1) % 2)'), 654: A('((v + 1) / 2 % 2)')}
    r = {**VR, 353: A('x353'), 349: A('x349')}
    rd = {350, 352, 212, 213, 242, 300, 10}
    hyp = f"{{v : Nat}} (hr : rk k t.1 < 4) (ht : {'' if tn else '¬'}turned k) (hy : more (a v) = true)"
    pre = [f"have ho : field k 1968 4 = {tn} := by rw [h.host.order]; simp [ht]", 'have hh := h.half', 'have hx1 : bits (a v) 0 32 < 4294967296 := bits_lt; have hx2 : bits (a v) 32 16 < 65536 := bits_lt']
    go(f'load_read{tn}', 552, 419, r, rd, ov, hyp, pre, acts=RD, J='(S + 1)', ans=('v', '(v % 2)'), more=(True, 'hy'), yes='hy') if 0 else None
    q, vs = passing(552, r, rd); w = T(552, q, over=ov, acts=RD, ans=('v', '(v % 2)'), more=(True, 'hy'), yes='hy').start(); w.run(419)
    out.append(w.theorem(f'load_read{tn}', vs + '{S : Nat} ' + hyp, J='(S + 1)', pre=pre))
    ov2 = {630: ov[630], 651: ov[651], 652: ov[652], 654: ov[654]}
    w = T(552, q, over=ov2, acts=RD, ans=('v', '(v % 2)'), more=(False, 'hy'), yes='hy').start(); w.run(656)
    out.append(w.theorem(f'load_last{tn}', vs + '{S : Nat} ' + hyp.replace('(hy : ', '(hy : ¬'), J='(S + 1)', pre=pre[:2]))
# the way in, and a square's head
REGS = {}
for R in range(4):
    es = (1, 0) if R % 2 == 0 else (0,)
    OP = {10: L(262144), 13: A('(K k)'), 23: L(R), 54: None, 193: A('(down2 k t.1 (fun _ => 0) 0)'), 194: L(R % 2), 199: fixed(R, 0)[199], 203: L(8192 if R == 3 else 0), 204: fixed(R, 0)[204], 207: L(2 ** (R + 1)), 211: fixed(R, 0)[211], 212: CXL, 213: CYL, 240: A('(across2 k t.1 (fun _ => 0) 0)'), 241: L(0), 242: L(0), 300: A('(field k 1968 4)'), 318: L(0), 8: A('x8'), 9: A('x9')}
    ov = {381: 0, 383: (L(0), '(a_sar (P := 2 ^ 31) (by omega) (by decide) (by omega))'), 386: (S, '(a_sar (P := 128) (by omega) (by decide) (by unfold steps; omega))'), 387: (S8, '((a_min (by omega) (by omega)).trans (by omega))'), 399: (A('(K k - 1)'), '((a_add ..).trans (by omega))'), 400: L(1), 402: (A('(min (steps k) 8 - 1)'), '((a_add ..).trans (by omega))'),
          403: (S8, '((a_add ..).trans (by omega))'), 404: A('(steps k - min (steps k) 8)'), 405: (A('((4294967297 - min (steps k) 8) % 4294967296)'), '(a_neg (by omega) (by omega))'), 396: (Adr('(mate (rk k t.1))', 0), "(sTo (r' := mate (rk k t.1)) (o := 0) (by omega) (by omega) (by omega) (by omega))"), 395: Adr(RK, 0)}
    for e in es:
        OP[54] = L(e); q = {**regs_at(382, OP), 318: L(0)}; w = T(381, q, over={k_: v_ for k_, v_ in ov.items() if k_ not in (381, 395)}).start(); w.run(419)
        out.append(w.theorem(f'load_in{R}{e}', f'{{x8 x9 : Nat}} (hr : rk k t.1 = {R})'.replace('{x8 x9 : Nat} ', '{x8 x9 : Nat} ' if 8 in q else ''), pre=[f'have hm8 : mate (rk k t.1) = {R ^ 1} := by rw [hr]; rfl', 'have hz := h.sizes']))
    H = head(R, 0); rd = {23, 346, 348, 193, 240, 354, 355, 353, 325, 342}
    if R: rd = rd - {354, 355}
    r, vs = passing(419, H, rd); DV = '(down2 k t.1 a v)'
    acts = {426: '.wait (askedAt (v % 2)) (odd (v / 2)) .acquire .cta', 428: '.arrive 0 (goAt (v % 2)) 0 .release .cta'}
    ov = {430: Ind('v % 2 = 1'), 431: A('((v + 1) % 2)'), 433: A('(1 - (v + 1) / 2 % 2)'), 434: L(0), 435: A(f'({DV} / 2 ^ 31)'), 436: (A(f'(({DV} + {DV} / 2 ^ 31) % 2 ^ 32)'), '(a_add ..)'), 437: (A(f'(({DV} + {DV} / 2 ^ 31) % 2 ^ 32 * 128 % 2 ^ 32)'), '(a_shl (P := 128) (by decide))'), 438: (FR, '((highs (by omega)).trans rfl)'),
          439: (FR + H[346], '(above (j := 8) (by omega) (by decide) rfl (by omega))'), 440: (FC, '((a_shl (P := 128) (by decide)).trans rfl)'), 441: (FC + H[348], '(below (j := 7) (by omega) (by decide) rfl (by omega))')}
    if H[346].lit() == 0: ov[439] = (FR, '(above (j := 8) (by omega) (by decide) (Nat.add_zero _) (by omega))')
    if R: ov = {k_: v_ for k_, v_ in ov.items() if k_ > 433}
    w = T(419, r, over=ov, acts=acts, rank={428: 'hr.symm'}).start(); w.run(448)
    out.append(w.theorem(f'load_head{R}', vs + f'{{v : Nat}} (hr : rk k t.1 = {R})', pre=['have hz := h.sizes', 'have hfr : firstRow k t.1 a v % 256 = 0 ∧ firstRow k t.1 a v < 4294967296 := first_row', 'have hfc : firstCol k t.1 a v % 128 = 0 ∧ firstCol k t.1 a v < 4294967296 := first_col', f'have hdv : {DV} < 4294967296 := Nat.mod_lt _ (by decide)']))
    REGS[R] = dict(head=r, vh=vs)
# the end
r = {349: A('(1 - g / 8 % 2)'), 353: g8}
ov = {}; pc = 662; acts = {661 + 9 * i: f'.wait (emptyAt ((g + {i}) % 8)) (odd ((g + {i}) / 8)) .acquire .cta' for i in range(8)}
for i in range(7):
    b = 662 + 9 * i; ov[b + 1] = Ind(f'(g + {i}) % 8 = 7'); ov[b + 2] = A(f'((g + {i + 1}) % 8)'); ov[b + 4] = A(f'(1 - (g + {i + 1}) / 8 % 2)')
w = T(656, r, over=ov, acts=acts).start()
while w.pc != 1874: w.step()
w.step(); out.append(w.theorem('load_end', '{V g : Nat}', V='(V + 1)', tail=1, F='[]'))
open(OUT + '/LoadingRest.lean', 'w').write(HEAD % ('LoadingBase', 'The loading warp: between the fillings, the answer read, and the end', 'loading.py') + '\n'.join(out) + TAIL)

# ---- each rank's rounds joined ----
def nice(d): return '[' + ', '.join(f'({a}, {v})' for a, v in d.items()) + ']'
ab, th = [], []
IF = lambda R: 'x' if R % 2 == 0 else '1'
for R in range(4):
    sub = lambda t: t
    X351 = A('x')
    def rg(pc, regs): return {q: (X351 if q == 351 else v) for q, v in regs_at(pc, regs).items()}
    Y0 = YS[R][0]
    fx = fixed(R, 0)
    mid = {**fx, 241: SL, 350: A('(v % 2)'), 352: A('(v / 2 % 2)'), **T4M(R), 373: FR + L(Y0), 375: FC + L(64 if R % 2 == 0 else 0)}
    j128 = A('j').mul(128); c379 = A('((4294967297 - min (steps k) 8 + j) % 4294967296)')
    f1 = rg(448, {**mid, 349: gp, 353: g8, 377: FR + L(Y0 + 64), 378: j128, 379: c379, 380: g8})
    o1 = rg(493, {**mid, 349: gpn, 353: g8n, 377: FR + L(Y0 + 64), 378: j128, 379: c379, 380: g8})
    f2 = rg(504, {**mid, 349: gp, 353: g8, 376: A('j'), 416: S, 417: FR + L(Y0 + 64), 418: g8})
    o2 = rg(548, {**mid, 349: gpn, 353: g8n, 376: A('j'), 416: S, 417: FR + L(Y0 + 64), 418: g8})
    en = rg(552, {**mid, 349: gp, 353: g8})
    hd = rg(419, {**head(R, 0), 349: gp, 353: g8})
    for nm, rr in (('Fill1', f1), ('Out1', o1), ('Fill2', f2), ('Out2', o2), ('Full', en), ('Head', hd)):
        ab.append(f'abbrev l{nm}{R} {{k : KLaunch}} (t : Thread k) (a : Nat → Nat) (x v g j : Nat) : Regs :=\n  {nice(rr)}\n')
    es = (1, 0) if R % 2 == 0 else (0,)
    simpS = f'rowTo, hr, show rk k t.1 % 2 = {R % 2} by rw [hr]'
    for loop, b in ((1, 448), (2, 504)):
        for e in es:
            hw = f" (hw : {'' if e else '¬'}ln t = el t)" if R % 2 == 0 else ''
            th.append(f"theorem ent{loop}_{R}{e} (hr : rk k t.1 = {R}){hw} {{v j g : Nat}} : load1 k t.1 (ln t) (el t) a v j g m {b} =\n    {ents([A0[R, loop, e], B1[R, loop]])} := by\n  unfold load1; simp only [rowTo, hr{', hw' if hw else ''}, show {R} % 2 = {R % 2} by decide, {'show (0 : Nat) = 0 by decide, ' if R % 2 == 0 else 'show ¬(1 : Nat) = 0 by decide, false_and, '}{'true_and, and_true, ' if R % 2 == 0 else ''}ite_true, ite_false]; rfl\n")
        nb = max(B1[R, loop].n, 0)
        body = []
        for e in es:
            pre = f'exact load{loop}_{R}_a{e} h hr (.inr hj) tail'
            body.append((e, pre))
        cases = f"""  by_cases hw : ln t = el t
  · rw [ent{loop}_{R}1 hr hw]; obtain rfl : x = 0 := by rw [hx, ite_eq_left hw]
    exact load{loop}_{R}_a1 h hr (.inr hj) (tail 0)
  · rw [ent{loop}_{R}0 hr hw]; obtain rfl : x = 1 := by rw [hx, ite_eq_right hw]
    refine (load{loop}_{R}_a0 h hr (.inr hj) (tail 1)).mono (by omega)""" if R % 2 == 0 else f"""  rw [ent{loop}_{R}0 hr]; subst hx
  exact load{loop}_{R}_a0 h hr (.inr hj) (tail 1)"""
        nA = A0[R, loop, es[0]].n
        C = nA + nb
        x351 = f"{{x351 : Nat}}" 
        th.append(f"""theorem fill{loop}_{R} (h : Setup k d) (hr : rk k t.1 = {R}) {{v j g x : Nat}} {"(hx : x = if ln t = el t then 0 else 1) " if R % 2 == 0 else "(hx : x = 1) "}(hj : j < steps k) (hs : slice k t.1 a v < 2 ^ 31)
    (cont : ∀ q' : St, Go k d t a n {493 if loop == 1 else 548} (m + 1) 2 q' (lOut{loop}{R} t a x v g j) F) :
    Go k d t a (n + {C}) {b} m 2 q (lFill{loop}{R} t a x v g j) (load1 k t.1 (ln t) (el t) a v j g m {b} ++ F) := by
  have tail (x' u z : Nat) := fun (c : Go k d t a n {493 if loop == 1 else 548} (m + 1) 2 {{ q with fl := u != 0 }} (lOut{loop}{R} t a x' v g j) F) =>
    show Go k d t a (n + {nb}) _ _ _ {{ q with fl := u != 0 }} _ _ from dite (u = 0) (fun hu => (load{loop}_{R}_b0 (n := n) (m := m + 1) (g := g) (x := x') (z := z) h hr hj hs hu (by simp [hu]) c).mono (show _ ≤ n + {nb} by omega)) (fun hu => load{loop}_{R}_b1 (n := n) (m := m + 1) (g := g) (x := x') (z := z) h hr hj hs hu (by simpa using hu) c)
""" + (cases.replace('(tail 0)', '(fun u z => tail 0 u z (cont _))').replace('(tail 1)', '(fun u z => tail 1 u z (cont _))')) + '\n')
open(OUT + '/LoadingFill.lean', 'w').write((HEAD % ('LoadingLines', 'The loading warp: a stage filled, whichever lane is elected', 'loading.py')).replace('namespace Lachesis.Gemm\n', 'import Kernels.Gemm.LoadingRest\n' if 0 else 'namespace Lachesis.Gemm\n') + '\n'.join(ab + th) + TAIL)

T4 = """
/-- The fillings that are left of a square's, `f + 1` of them, from the `j`-th on. -/
theorem fills_@R (h : Setup k d) (hr : rk k t.1 = @R) {v x c : Nat} @HX {G : Nat} (hG : G = v * steps k + steps k) {F : List Entry}
    (cont : ∀ q' : St, Go k d t a n 552 (m + steps k) 2 q' (lFull@R t a x v G c) F) :
    ∀ {f j : Nat} {q : St}, j + (f + 1) = steps k →
      (j < 8 → Go k d t a (n + 62 * (f + 1)) 448 (m + j) 2 q (lFill1@R t a x v (v * steps k + j) j) (loop (fun j => load1 k t.1 (ln t) (el t) a v j (v * steps k + j) (m + j) (if j < 8 then 448 else 504)) (f + 1) j ++ F)) ∧
      (8 ≤ j → Go k d t a (n + 62 * (f + 1)) 504 (m + j) 2 q (lFill2@R t a x v (v * steps k + j) j) (loop (fun j => load1 k t.1 (ln t) (el t) a v j (v * steps k + j) (m + j) (if j < 8 then 448 else 504)) (f + 1) j ++ F))
  | 0, j, q, hj => by
    have hm : m + steps k = m + j + 1 := by omega
    have hg : G = v * steps k + j + 1 := by omega
    subst hg; rw [hm] at cont
    refine ⟨fun h8 => ?_, fun h8 => ?_⟩
    · simp only [loop, List.append_nil, h8, ite_true]
      exact (fill1_@R (n := n + 11) h hr hx (by omega) slice_lt fun q' => (load_out1 h (by omega) (by omega) (cont q')).mono (by omega)).mono (by omega)
    · simp only [loop, List.append_nil, show ¬j < 8 by omega, ite_false]
      exact (fill2_@R (n := n + 11) h hr hx (by omega) slice_lt fun q' => (load_out2 h (by omega) (cont q')).mono (by omega)).mono (by omega)
  | f + 1, j, q, hj => by
    refine ⟨fun h8 => ?_, fun h8 => ?_⟩
    · rw [loop, List.append_assoc]; simp only [h8, ite_true]
      refine (fill1_@R (n := n + 62 * (f + 1) + 11) h hr hx (by omega) slice_lt fun q' => ?_).mono (by omega)
      have ih := fills_@R h hr hx hG cont (f := f) (j := j + 1) (q := q') (by omega)
      by_cases h9 : j + 1 < 8
      · exact (load_next1 h (by omega) (ih.1 h9)).mono (by omega)
      · obtain rfl : j = 7 := by omega
        have hfr := first_row (k := k) (c := t.1) (a := a) (v := v)
        exact load_on h (by omega) (by omega) (by omega) (ih.2 (by omega))
    · rw [loop, List.append_assoc]; simp only [show ¬j < 8 by omega, ite_false]
      refine (fill2_@R (n := n + 62 * (f + 1) + 11) h hr hx (by omega) slice_lt fun q' => ?_).mono (by omega)
      exact (load_next2 h (by omega) ((fills_@R h hr hx hG cont (f := f) (j := j + 1) (q := q') (by omega)).2 (by omega))).mono (by omega)

/-- A square. -/
theorem square_@R (h : Setup k d) (hr : rk k t.1 = @R) {v x c : Nat} @HX
    (cont : ∀ q' : St, if more (a v) then Go k d t a n 419 (m0 2 + (v + 1) * (steps k + 1)) 2 q' (lHead@R t a x (v + 1) ((v + 1) * steps k) c) F
      else Go k d t a n 656 (m0 2 + (v + 1) * (steps k + 1)) 2 q' [(349, 1 - (v + 1) * steps k / 8 % 2), (353, (v + 1) * steps k % 8)] F) :
    Go k d t a (n + (82 + 62 * steps k)) 419 (m0 2 + v * (steps k + 1)) 2 q (lHead@R t a x v (v * steps k) c) (loading k t.1 2 (ln t) (el t) a v ++ F) := by
  have hz := h.sizes
  obtain ⟨f, hf⟩ : ∃ f, steps k = f + 1 := ⟨steps k - 1, by omega⟩
  have hm : m0 2 + (v + 1) * (steps k + 1) = m0 2 + v * (steps k + 1) + steps k + 1 := by ring
  have hG : (v + 1) * steps k = v * steps k + steps k := by ring
  have hrk := h.rk_lt t.1
  rw [hm] at cont
  have last (q' : St) :=
    let c' := cont q'
    show Go k d t a (n + 52) 552 (m0 2 + v * (steps k + 1) + steps k) 2 q' (lFull@R t a x v ((v + 1) * steps k) c) _ from
    dite (turned k) (fun ht => dite (more (a v) = true) (fun hy => load_read1 (S := steps k) h hrk ht hy (by rw [ite_eq_left hy] at c'; exact c')) (fun hy => load_last1 (S := steps k) h hrk ht hy (by rw [ite_eq_right hy] at c'; exact c')))
      (fun ht => dite (more (a v) = true) (fun hy => (load_read0 (S := steps k) h hrk ht hy (by rw [ite_eq_left hy] at c'; exact c')).mono (by omega)) (fun hy => (load_last0 (S := steps k) h hrk ht hy (by rw [ite_eq_right hy] at c'; exact c')).mono (by omega)))
  have fills := (fills_@R (n := n + 52) (m := m0 2 + v * (steps k + 1)) (c := c) h hr hx hG last (f := f) (j := 0) (q := q) (by omega)).1 (by decide)
  have := load_head@R (v := v) h hr fills
  rw [← hf] at this
  have e : loading k t.1 2 (ln t) (el t) a v = @PRE ++ (loop (fun j => load1 k t.1 (ln t) (el t) a v j (v * steps k + j) (m0 2 + v * (steps k + 1) + j) (if j < 8 then 448 else 504)) (steps k) 0 ++ ([⟨v + 1, steps k + 1, 552, m0 2 + v * (steps k + 1) + steps k, .wbar, false⟩] ++ reading v (steps k + 1) (m0 2 + v * (steps k + 1) + steps k + 1) ![558, 561, 570, 571, 575])) := by
    unfold loading; simp only [hr, @RZ, ite_true, ite_false, List.append_assoc, List.nil_append]
  rw [e]
  simp only [Nat.add_zero] at this
  simp only [reading, List.append_assoc, List.cons_append, List.nil_append]
  refine Go.mono this ?_
  omega

theorem squares_@R (h : Setup k d) (hr : rk k t.1 = @R) {x : Nat} @HX {V : Nat} (hV : Visits a V) : ∀ {f v : Nat} {q : St}, v + (f + 1) = V →
    Go k d t a (72 + (82 + 62 * steps k) * (f + 1)) 419 (m0 2 + v * (steps k + 1)) 2 q (lHead@R t a x v (v * steps k) 0) (loop (loading k t.1 2 (ln t) (el t) a) (f + 1) v ++ closing k t.1 2 V)
  | 0, v, q, e => by
    have hm : more (a v) = false := by have := hV.2.2; rwa [← e] at this
    rw [loop, loop, List.append_nil]
    refine (square_@R (n := 72) h hr hx fun q' => ?_).mono (by omega)
    rw [hm]; subst e
    exact load_end h
  | f + 1, v, q, e => by
    have hm : more (a v) = true := hV.2.1 v (by omega)
    rw [loop, List.append_assoc]
    refine (square_@R (n := 72 + (82 + 62 * steps k) * (f + 1)) h hr hx fun q' => ?_).mono (by rw [Nat.mul_succ _ (f + 1)]; omega)
    rw [hm]
    exact squares_@R h hr hx hV (by omega)
"""
js = []
for R in range(4):
    HX = '(hx : x = if ln t = el t then 0 else 1)' if R % 2 == 0 else '(hx : x = 1)'
    PRE = '[⟨v + 1, 0, 426, m0 2 + v * (steps k + 1), .wait (askedAt (v % 2)) (odd (v / 2)) .acquire .cta, false⟩, ⟨v + 1, 0, 428, m0 2 + v * (steps k + 1), .arrive 0 (goAt (v % 2)) 0 .release .cta, false⟩]' if R == 0 else '[]'
    js.append(T4.replace('@RZ', f'show ¬({R} : Nat) = 0 by decide' if R else 'show (0 : Nat) = 0 by decide').replace('@R', str(R)).replace('@HX', HX).replace('@Y', str(YS[R][0])).replace('@PRE', PRE))
open(OUT + '/LoadingJoin.lean', 'w').write((HEAD % ('LoadingFill\nimport Kernels.Gemm.LoadingRest', 'The loading warp: square after square, for each rank', 'loading.py')) + '\n'.join(js) + TAIL)
