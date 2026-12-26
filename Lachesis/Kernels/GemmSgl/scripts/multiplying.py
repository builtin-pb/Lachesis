"""The warp that multiplies."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from walk import *
S = A('(steps k)'); PT = A('q.ptr'); BASE = A('((q.ptr + 128 * (v % 4)) % 2 ^ 32)')
g8, gp = A('(g % 8)'), A('(g / 8 % 2)'); g8n, gpn = A('((g + 1) % 8)'), A('((g + 1) / 8 % 2)')
HI = 1073758272
out = []
class T(Walk):
    def step(s):
        x = CODE[s.pc]; act = s.o.get('acts', {}).get(s.pc); skip = x.g is not None and x.k != 'bra' and s.truth(x.g)[0] != x.gs
        if act and not skip: s.entry(act[0], act[1] if len(act) > 1 else 'false')
        super().step()
def passing(r, read): vs = [q for q in r if q not in read]; return {q: (A(f'x{q}') if q in vs else v) for q, v in r.items()}, '{' + ' '.join(f'x{q}' for q in vs) + ' : Nat} ' if vs else ''
def go(name, pc, stop, regs, read, over, hy, pre=(), acts=None, V='(v + 1)', J='0', bind='', qe='q', **o):
    r, vs = passing(regs_at(pc, regs) if not o.pop('raw', False) else regs, read)
    w = T(pc, r, over=over, acts=acts or {}, **o).start(); w.run(stop); out.append(w.theorem(name, vs + hy, pre=pre, V=V, J=J, bind=bind, qe=qe)); return w
Rd = {815: '.wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta', 818: '.answer (v % 2) v', 827: '.fence (.proxy (.sp .shared))', 828: '.fence (.restricted (.sharedCta true))', 832: '.arrive 0 (backAt (v % 2)) 0 .relaxed .cluster', 843: '.wait (temptyAt (v % 4)) (odd (v / 4)) .relaxed .cluster'}
Rd = {a: (b,) for a, b in Rd.items()}
# the blocks told of a stage read, and of a tile's sums
ALL = L(15); PAIR = {0: L(3), 1: L(3), 2: L(12), 3: L(12)}
def fixed(R): return {13: A('(K k)'), 24: L(R % 2), 25: L(R ^ 1), 195: ALL, 671: PAIR[R], 643: PT, 648: L(4611756662049538048 + 1152), 653: L(4611756662049538048 + 9344), 658: S, 659: L(66688), 661: L(74880), 663: S, 679: L(R % 2)}
def head(R): return {**fixed(R), 672: A('(1 - v / 4 % 2)'), 674: A('(v % 4)'), 675: A('(v % 2)'), 676: A('(v / 2 % 2)'), 673: g8, 677: gp, 678: A('(y % 2 ^ 32)')}
SZ = ['have hz := h.sizes']
# the way in
for R in range(4):
    OP = {**regs_at(767, {10: L(262144), 13: A('(K k)'), 16: L(0), 24: L(R % 2), 25: L(R ^ 1), 192: A('(cx k t.1 % 2)'), 193: A('(cy k t.1 % 2)'), 195: ALL}), 23: L(R), 283: L(1)}
    ov = {777: (A(f'({RK} * 2 ^ 20 + 1152)'), '(sShr (by omega) (by omega) (by omega))'), 778: (L(1152), '(stageBase (by omega) (by decide) (by decide))'), 782: (A(f'({RK} * 2 ^ 20 + 9344)'), '(sShr (by omega) (by omega) (by omega))'), 783: (L(9344), '(stageBase (by omega) (by decide) (by decide))'),
          787: (L(0), '(a_sar (P := 2 ^ 31) (by omega) (by decide) (by omega))'), 790: (S, '(a_sar (P := 128) (by omega) (by decide) (by unfold steps; omega))'), 793: (S, '(a_maxs (by omega) (by omega))'),
          794: (L(R // 2 * 2), '(shlLit (P := 2) (by decide) (by omega))'), 795: (L(0), '(bitOff (by omega))')}
    ac = {770: ('.alloc',), 771: ('.wbar',), 774: ('.barArr 6 160',), 775: ('.ptr',)}
    w = T(346, OP, over=ov, acts=ac).start(); w.run(809)
    out.append(w.theorem(f'mul_in{R}', f'(hr : rk k t.1 = {R})', V='0', pre=SZ + ['have hpl := (h.place t.1.isLt).2.2.2'], bind='∀ e775 : Nat, ', qe='{ q with ptr := e775 }'))
# the answer read
for y in (1, 0):
    r = {**{q: v for q, v in head(0).items()}}
    ov0 = {}
    for ev_ in (1, 0):
        r[24] = L(1 - ev_)
        ov = {835: (L(0), '((a_lts ..).trans (ind_zero (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)))'), 837: (BASE, '((a_add ..).trans (by omega))'), 846: (A('((y + steps k) % 2 ^ 32)'), '((a_add ..).trans (by omega))')}
        if y == 0 and not ev_: pass
        w = go(f'mul_read{y}{ev_}', 809, 849 if ev_ else 964, r, {675, 676, 672, 674, 24, 643, 13, 663, 678, 658} if ev_ else {675, 676, 24}, ov, f"{{v {'y ' if ev_ else ''}: Nat}} (hy : {'' if y else '¬'}more (a v) = true)", SZ, acts=Rd, ans=('v', '(v % 2)'), more=(bool(y), 'hy'), yes='hy', ind=True)
IN = out  # the step
def stp(j0): return {**fixed(0), 195: ALL, 701: BASE, 704: A('x704'), 708: A('((y + steps k) % 2 ^ 32)'), 690: A('x690'), 698: A('x698'), 672: A('x672'), 674: A('x674'), 675: A('x675'), 676: A('x676'),
                     673: g8, 677: gp, 678: A('((y + j) % 2 ^ 32)'), 709: Ind('j ≠ 0'), 710: g8}
acts = {853: ('.wait (fullAt (g % 8)) (odd (g / 8 + 1)) .relaxed .cluster',), 854: ('.fence (.restricted (.sharedCluster false))',), 855: ('.fence .tcAfter',), 869: ('.elect',), 881: ('.mma (g % 8) (v % 4) (decide (j ≠ 0)) 0', 'true'), 885: ('.elect',), 900: ('.mma (g % 8) (v % 4) true 1', 'true'), 904: ('.elect',),
        919: ('.mma (g % 8) (v % 4) true 2', 'true'), 925: ('.elect',), 938: ('.mma (g % 8) (v % 4) true 3', 'true'), 942: ('.elect',)}
DS = '[0, 1, 2, 3]'
ov = {857: (A('((y + (j + 1)) % 2 ^ 32)'), '((a_add ..).trans (by omega))'), 858: Ind('g % 8 = 7'), 859: g8n, 861: gpn}
def pk(q, l, c): return (A(f'(prodOf (g % 8) {q} (v % 4) {"(decide (j ≠ 0))" if q == 0 else "true"}).{l}'), '(packD (by omega) (by dsimp only [prodOf, hiDesc]; omega))')
packs = [i for i in range(849, 942) if CODE[i].k == 'alu' and CODE[i].op.startswith('pack')]
for n_, i in enumerate(packs): ov[i] = pk(n_ // 2, 'b' if n_ % 2 == 0 else 'a', None)
hy = '{v y j g : Nat} (hj : j < steps k)'
el = [869, 885, 904, 925, 942]
B = lambda e: dict(bind=f'∀ u{e} z{e} : Nat, ', qe=f'{{ q with fl := u{e} != 0 }}', split=True)
RDS = {673, 677, 678, 710, 709, 701, 659, 661, 648, 653, 720, 722, 708, 713, 704, 195}
w = go('mul_a', 849, 870, stp(0), RDS, ov, hy, SZ, acts, J='(j + 1)', **B(869)); regs = w.r
WA = w
BW = {}
for n_, (e0, e1) in enumerate(zip(el, el[1:])):
    for f in (1, 0):
        r = {**regs, CODE[e0].dst[1]: Unk('u', (bool(f), 'hf')), CODE[e0].dst[0]: A('z')}
        rd = {q for q in r if not (isinstance(r[q], Lin) and str(r[q]).startswith('x'))}
        rr = regs_at(e0 + 1, r); vs = [q for q in rr if q not in rd]
        w = T(e0 + 1, rr, over=ov, acts=acts, lead='(fun _ => hq)', mma=(str(n_), f'(g % 8)', '(v % 4)', '(decide (j ≠ 0))' if n_ == 0 else 'true'), split=True).start()
        if not f:
            q = [i for i in acts if len(acts[i]) > 1 and e0 < i < e1][0]; w.out.append('  refine Go.leave rfl hq ?_'); w.n += 1; w.ents.append((q, 0, acts[q][0], 'true'))
        w.run(e1 + 1)
        out.append(w.theorem(f'mul_b{n_}{f}', '{' + ' '.join(f'x{q}' for q in vs) + ' : Nat} ' + hy.replace('{v y j g V', '{v y j g V u z') + f" (hf : u {'≠' if f else '='} 0) (hq : q.fl = {'true' if f else 'false'})", J='(j + 1)', pre=SZ, bind=B(e1)['bind'], qe=B(e1)['qe']))
        BW[n_, f] = w
    regs = w.r
C = {}
for f in (1, 0):
    for last in (1, 0):
        r = {**regs, CODE[942].dst[1]: Unk('u', (bool(f), 'hf')), CODE[942].dst[0]: A('z')}
        rr = regs_at(943, r)
        o2 = {**ov, 950: (Ind('j + 1 ≠ 0'), '((a_mov ..).trans (ind_one (by omega)).symm)'), 949: (L(0 if last else 1), f"((a_ne ..).trans ({'ind_zero' if last else 'ind_one'} (by omega)))")}
        ac = {948: (f'.commit (emptyAt (g % 8)) {DS}', 'true')}
        w = T(943, rr, over=o2, acts=ac, lead='(fun _ => hq)', commit={948: DS}).start()
        if not f: w.out.append('  refine Go.leave rfl hq ?_'); w.n += 1; w.ents.append((948, 0, ac[948][0], 'true'))
        w.run(953 if last else 849); vs = [q for q in rr if str(rr[q]) == f'x{q}']
        out.append(w.theorem(f'mul_c{f}{last}', '{' + ' '.join(f'x{q}' for q in vs) + ' : Nat} ' + f"{{v y j g u z : Nat}} (hj : {'j + 1 = steps k' if last else 'j + 1 < steps k'}) (hf : u {'≠' if f else '='} 0) (hq : q.fl = {'true' if f else 'false'})", J='(j + 1)', pre=SZ)); C[f, last] = w
END = C[1, 1].r
# the tile's commit, and the counters turned
r = {**regs_at(953, {**END, 704: Adr(RK, A('(v % 4)').mul(8)), 674: A('(v % 4)')})}
w = go('mul_d', 953, 957, r, {704}, {}, '{v : Nat}', acts={956: ('.elect',)}, J='(S + 1)', bind='∀ u956 z956 : Nat, ', qe='{ q with fl := u956 != 0 }', split=True)
TD = {0: '[0, 1]', 2: '[2, 3]'}
TN = {**w.r, 672: A('(1 - v / 4 % 2)'), 674: A('(v % 4)'), 676: A('(v / 2 % 2)'), 698: A('(v % 2)') + L(1)}
for R in (0, 2):
    for f in (1, 0):
        rr = regs_at(957, {**TN, 24: L(0), 671: PAIR[R], CODE[956].dst[1]: Unk('u', (bool(f), 'hf')), CODE[956].dst[0]: A('z')})
        ac = {963: (f'.commit (tfullAt (v % 4)) {TD[R]}', 'true')}
        w = T(957, rr, over={}, acts=ac, lead='(fun _ => hq)', commit={963: TD[R]}).start()
        if not f: w.out.append('  refine Go.leave rfl hq ?_'); w.n += 1; w.ents.append((963, 0, ac[963][0], 'true'))
        w.run(964); vs = [q for q in rr if str(rr[q]) == f'x{q}']
        out.append(w.theorem(f'mul_e{R}{f}', '{' + ' '.join(f'x{q}' for q in vs) + ' : Nat} ' + f"{{v u z : Nat}} (hf : u {'≠' if f else '='} 0) (hq : q.fl = {'true' if f else 'false'})", J='(S + 1)'))
TW = {**w.r}
OT = {964: Ind('v % 2 = 1'), 967: Ind('v % 4 = 3'), 968: A('((v + 1) % 4)'), 970: A('(1 - (v + 1) / 4 % 2)'), 972: A('((v + 1) / 2 % 2)'), 973: A('((v + 1) % 2)')}
for y in (1, 0):
    r = {**TW, 690: Ind('more (a v) = true', (bool(y), 'hy')), 698: A('(v % 2)') + L(1), 672: A('(1 - v / 4 % 2)'), 674: A('(v % 4)'), 676: A('(v / 2 % 2)')}
    w = go(f'mul_t{y}', 964, 809 if y else 975, {**head(0), **r}, {690, 698, 672, 674, 676}, OT, f"{{v : Nat}} (hy : {'' if y else '¬'}more (a v) = true)", acts={})
# the end
ow = {}; b = 983
for i in range(3): ow[b + 1 + 9 * i] = Ind(f'(V + {i}) % 4 = 3'); ow[b + 2 + 9 * i] = A(f'((V + {i + 1}) % 4)'); ow[b + 4 + 9 * i] = A(f'(1 - (V + {i + 1}) / 4 % 2)')
for R in range(4):
    e = R % 2 == 0
    ac = {975: ('.relinquish',), **({982 + 9 * i: (f'.wait (temptyAt ((V + {i}) % 4)) (odd ((V + {i}) / 4)) .relaxed .cluster',) for i in range(4)} if e else {1014: (f'.arrive {R ^ 1} doneAt 0 .release .cluster',)}),
          1019: ('.wait doneAt (odd 1) .acquire .cluster',), 1020: ('.fence .tcAfter',), 1021: ('.fence .tcBefore',), 1028: ('.dealloc',)}
    if e: ac[1026] = (f'.arrive {R ^ 1} doneAt 0 .relaxed .cluster',)
    rr = regs_at(975, {24: L(R % 2), 25: L(R ^ 1), 643: PT, 672: A('(1 - V / 4 % 2)'), 674: A('(V % 4)'), 679: L(R % 2)})
    w = T(975, rr, over=ow, acts=ac).start()
    while w.pc != 1781: w.step()
    w.step(); out.append(w.theorem(f'mul_end{R}', f'{{V : Nat}} (hr : rk k t.1 = {R})', V='(V + 1)', tail=1, F='[]'))
open(OUT + '/MultLines.lean', 'w').write(HEAD % ('MultBase', 'The multiplying warp, line by line', 'multiplying.py') + '\n'.join(out) + TAIL)

# ---- joined ----
def nice(d): return '[' + ', '.join(f'({a}, {v})' for a, v in d.items()) + ']'
xs = lambda r, known: {q: (known[q] if q in known else v) for q, v in r.items()}
o = []
for R in range(4):
    H = {**head(R)}
    o.append(f'abbrev mHead{R} (k : KLaunch) (p v g y : Nat) : Regs :=\n  {nice(regs_at(809, H)).replace("q.ptr", "p")}\n')
nb = {i: max(BW[i, 0].n, BW[i, 1].n) for i in range(4)}
nc = max(C[r].n for r in C)
STEP = """
abbrev mStep@R (t : Thread k) (a : Nat → Nat) (p v g j y : Nat) : Regs :=
  @REGS

/-- A step of the products. -/
theorem mul_step@R (h : Setup k d) {v g j y : Nat} {f : Bool} (hj : j < steps k) {F : List Entry}
    (cont : ∀ f : Bool, if j + 1 = steps k then Go k d t a n 953 (m + 5) 2 { q with fl := f } (mFull@R t a q.ptr v (g + 1) y) F
      else Go k d t a n 849 (m + 5) 2 { q with fl := f } (mStep@R t a q.ptr v (g + 1) (j + 1) y) F) :
    Go k d t a (n + @N) 849 m 2 { q with fl := f } (mStep@R t a q.ptr v g j y) (mul1 v j g m ++ F) := by
  have t5 (u z : Nat) :=
    let c := cont (u != 0)
    show Go k d t a (n + @C) 943 _ _ { q with fl := u != 0 } _ _ from
    dite (j + 1 = steps k) (fun hl => dite (u = 0) (fun hu => (mul_c01 (g := g) (z := z) h hl hu (by simp [hu]) (by rw [ite_eq_left hl] at c; exact c)).mono (by omega)) (fun hu => (mul_c11 (g := g) (z := z) h hl hu (by simpa using hu) (by rw [ite_eq_left hl] at c; exact c)).mono (by omega)))
      (fun hl => dite (u = 0) (fun hu => (mul_c00 (g := g) (z := z) h (by omega) hu (by simp [hu]) (by rw [ite_eq_right hl] at c; exact c)).mono (by omega)) (fun hu => (mul_c10 (g := g) (z := z) h (by omega) hu (by simpa using hu) (by rw [ite_eq_right hl] at c; exact c)).mono (by omega)))
@TS  have e1 : mul1 v j g m = @ENTS := rfl
  rw [e1]
  exact mul_a (q := { q with fl := f }) h hj t1
"""
ST = {**regs_at(849, stp(0))}
def know(R): return {13: A('(K k)'), 24: L(0), 25: L(R ^ 1), 195: ALL, 671: PAIR[R], 643: PT, 658: S, 663: S, 672: A('(1 - v / 4 % 2)'), 674: A('(v % 4)'), 676: A('(v / 2 % 2)'), 679: L(0), 690: A('(ind (more (a v) = true))'), 698: A('(v % 2 + 1)'), 704: Adr(RK, A('(v % 4)').mul(8))}
jl = []
for R in (0, 2):
    ts = ''
    acc = nc
    for i in (3, 2, 1, 0):
        acc2 = acc + nb[i]; e0 = el[i]
        ts += f"""  have t{i + 1} (u z : Nat) :=
    show Go k d t a (n + {acc2}) {e0 + 1} _ _ {{ q with fl := u != 0 }} _ _ from
    dite (u = 0) (fun hu => (mul_b{i}0 (q := {{ q with fl := u != 0 }}) (n := n + {acc}) (g := g) (z := z) h hj hu (by simp [hu]) t{i + 2}).mono (by omega)) (fun hu => (mul_b{i}1 (q := {{ q with fl := u != 0 }}) (n := n + {acc}) (g := g) (z := z) h hj hu (by simpa using hu) t{i + 2}).mono (by omega))
"""
        acc = acc2
    ws = [WA, *[BW[i, 1] for i in range(4)], C[1, 0]]; dm = 0; es = []
    for w in ws:
        for l, m_, act, ld in w.ents: es.append(f'⟨v + 1, j + 1, {l}, {"m" if m_ + dm == 0 else f"m + {m_ + dm}"}, {act}, {ld}⟩')
        dm += w.dm
    full = xs(regs_at(953, {**END}), know(R)); full = {q: v for q, v in full.items()}
    s = STEP.replace('@REGS', nice(xs(ST, know(R))).replace('q.ptr', 'p')).replace('@TS', ts).replace('@ENTS', '[' + ', '.join(es) + ']').replace('@N', str(acc + WA.n)).replace('@C', str(nc))
    jl.append(f'abbrev mFull{R} (t : Thread k) (a : Nat → Nat) (p v g y : Nat) : Regs :=\n  {nice(full).replace("q.ptr", "p").replace("((g + 1) % 8)", "(g % 8)").replace("((g + 1) / 8 % 2)", "(g / 8 % 2)")}\n')
    jl.append(s.replace('@R', str(R)))
open(OUT + '/MultStep.lean', 'w').write(HEAD % ('MultLines', "The multiplying warp: a step, whichever lanes are elected", 'multiplying.py') + '\n'.join(o + jl) + TAIL)

EVEN = """
theorem mul_steps@R (h : Setup k d) (hr : rk k t.1 = @R) {v y : Nat} {F : List Entry} {G : Nat} (hG : G = v * steps k + steps k)
    (cont : ∀ f : Bool, Go k d t a n 953 (m + 5 * steps k) 2 { q with fl := f } (mFull@R t a q.ptr v G y) F) :
    ∀ {i j : Nat} {f : Bool}, j + (i + 1) = steps k →
      Go k d t a (n + @N * (i + 1)) 849 (m + 5 * j) 2 { q with fl := f } (mStep@R t a q.ptr v (v * steps k + j) j y) (loop (fun j => mul1 v j (v * steps k + j) (m + 5 * j)) (i + 1) j ++ F)
  | 0, j, f, hj => by
    rw [loop, loop, List.append_nil]
    refine (mul_step@R (n := n) h (by omega) fun f' => ?_).mono (by omega)
    have := cont f'
    rw [show m + 5 * steps k = m + 5 * j + 5 by omega, show G = v * steps k + j + 1 by omega] at this
    rw [ite_eq_left (by omega)]; exact this
  | i + 1, j, f, hj => by
    rw [loop, List.append_assoc]
    refine (mul_step@R (n := n + @N * (i + 1)) h (by omega) fun f' => ?_).mono (by omega)
    rw [ite_eq_right (by omega)]
    exact mul_steps@R h hr hG cont (i := i) (j := j + 1) (by omega)

/-- A square, in a pair's first block. -/
theorem mul_square@R (h : Setup k d) (hr : rk k t.1 = @R) {v y : Nat} {f : Bool} {F : List Entry}
    (cont : ∀ f : Bool, if more (a v) then Go k d t a n 809 (m0 0 + 3 + (v + 1) * (5 * steps k + 1)) 2 { q with fl := f } (mHead@R k q.ptr (v + 1) ((v + 1) * steps k) (y + steps k)) F
      else Go k d t a n 975 (m0 0 + 3 + (v + 1) * (5 * steps k + 1)) 2 { q with fl := f } [(25, @X), (643, q.ptr), (672, 1 - (v + 1) / 4 % 2), (674, (v + 1) % 4), (679, 0)] F) :
    Go k d t a (n + (100 + @N * steps k)) 809 (m0 0 + 3 + v * (5 * steps k + 1)) 2 { q with fl := f } (mHead@R k q.ptr v (v * steps k) y) (multiplying k t.1 0 v ++ F) := by
  have hz := h.sizes
  obtain ⟨i, hi⟩ : ∃ i, steps k = i + 1 := ⟨steps k - 1, by omega⟩
  have hm : m0 0 + 3 + (v + 1) * (5 * steps k + 1) = m0 0 + 3 + v * (5 * steps k + 1) + 5 * steps k + 1 := by ring
  have hG : (v + 1) * steps k = v * steps k + steps k := by ring
  rw [hm] at cont
  have last (u z : Nat) :=
    let c := cont (u != 0)
    show Go k d t a (n + 30) 957 (m0 0 + 3 + v * (5 * steps k + 1) + 5 * steps k + 1) 2 { q with fl := u != 0 } _ _ from
    dite (more (a v) = true) (fun hy =>
        let c' := mul_t1 h hy (by rw [ite_eq_left hy] at c; exact c)
        dite (u = 0) (fun hu => (mul_e@R0 (S := steps k) (z := z) h hu (by simp [hu]) c').mono (by omega)) (fun hu => (mul_e@@1 (S := steps k) (z := z) h hu (by simpa using hu) c').mono (by omega)))
      (fun hy =>
        let c' := mul_t0 h hy (by rw [ite_eq_right hy] at c; exact c)
        dite (u = 0) (fun hu => (mul_e@R0 (S := steps k) (z := z) h hu (by simp [hu]) c').mono (by omega)) (fun hu => (mul_e@@1 (S := steps k) (z := z) h hu (by simpa using hu) c').mono (by omega)))
  have full (f : Bool) :=
    show Go k d t a (n + 40) 953 (m0 0 + 3 + v * (5 * steps k + 1) + 5 * steps k) 2 { q with fl := f } (mFull@R t a q.ptr v ((v + 1) * steps k) y) _ from
    (mul_d (S := steps k) (q := { q with fl := f }) h last).mono (by omega)
  have all := mul_steps@R h hr hG full (i := i) (j := 0) (f := f) (by omega)
  rw [← hi] at all
  have e1 : multiplying k t.1 0 v = [⟨v + 1, 0, 815, m0 0 + 3 + v * (5 * steps k + 1), .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩, ⟨v + 1, 0, 818, m0 0 + 3 + v * (5 * steps k + 1), .answer (v % 2) v, false⟩, ⟨v + 1, 0, 827, m0 0 + 3 + v * (5 * steps k + 1), .fence (.proxy (.sp .shared)), false⟩,
      ⟨v + 1, 0, 828, m0 0 + 3 + v * (5 * steps k + 1), .fence (.restricted (.sharedCta true)), false⟩, ⟨v + 1, 0, 832, m0 0 + 3 + v * (5 * steps k + 1), .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩, ⟨v + 1, 0, 843, m0 0 + 3 + v * (5 * steps k + 1), .wait (temptyAt (v % 4)) (odd (v / 4)) .relaxed .cluster, false⟩] ++
      (loop (fun j => mul1 v j (v * steps k + j) (m0 0 + 3 + v * (5 * steps k + 1) + 5 * j)) (steps k) 0 ++ [⟨v + 1, steps k + 1, 956, m0 0 + 3 + v * (5 * steps k + 1) + 5 * steps k, .elect, false⟩, ⟨v + 1, steps k + 1, 963, m0 0 + 3 + v * (5 * steps k + 1) + 5 * steps k + 1, .commit (tfullAt (v % 4)) [@R, @R1], true⟩]) := by
    unfold multiplying; simp only [hr, show (@R : Nat) % 2 = 0 by decide, ite_true]; simp only [reading, List.append_assoc]; rfl
  rw [e1]
  simp only [List.append_assoc, List.cons_append, List.nil_append]
  by_cases hy : more (a v) = true
  · refine Go.mono (mul_read11 (q := { q with fl := f }) h hy all) ?_; omega
  · refine Go.mono (mul_read01 (q := { q with fl := f }) h hy all) ?_; omega
"""
ODD = """
/-- A square, in a pair's other block: only the answer. -/
theorem mul_square@R (h : Setup k d) (hr : rk k t.1 = @R) {v : Nat} {F : List Entry}
    (cont : if more (a v) then Go k d t a n 809 (m0 0 + 3) 2 q (mHead@R k q.ptr (v + 1) 0 0) F
      else Go k d t a n 975 (m0 0 + 3) 2 q [(25, @X), (643, q.ptr), (672, 1 - (v + 1) / 4 % 2), (674, (v + 1) % 4), (679, 1)] F) :
    Go k d t a (n + 60) 809 (m0 0 + 3) 2 q (mHead@R k q.ptr v 0 0) (multiplying k t.1 0 v ++ F) := by
  have e1 : multiplying k t.1 0 v = reading v 0 (m0 0 + 3) ![815, 818, 827, 828, 832] := by
    unfold multiplying; simp only [hr, show ¬(@R : Nat) % 2 = 0 by decide, ite_false]
  rw [e1]; unfold reading; simp only [List.cons_append, List.nil_append]
  by_cases hy : more (a v) = true
  · refine Go.mono (mul_read10 h hy (mul_t1 h hy (by rw [ite_eq_left hy] at cont; exact cont))) ?_; omega
  · refine Go.mono (mul_read00 h hy (mul_t0 h hy (by rw [ite_eq_right hy] at cont; exact cont))) ?_; omega
"""
j2 = []
for R in range(4):
    j2.append((EVEN if R % 2 == 0 else ODD).replace('@R1]', f'{R + 1}]').replace('@@', str(R)).replace('@R', str(R)).replace('@X', str(R ^ 1)).replace('@N', str(acc + WA.n)))
open(OUT + '/MultJoin.lean', 'w').write(HEAD % ('MultStep', 'The multiplying warp: square after square, for each rank', 'multiplying.py') + '\n'.join(j2) + TAIL)
