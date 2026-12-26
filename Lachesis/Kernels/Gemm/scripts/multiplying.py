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
Rd = {868: '.wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta', 871: '.answer (v % 2) v', 880: '.fence (.proxy (.sp .shared))', 881: '.fence (.restricted (.sharedCta true))', 885: '.arrive 0 (backAt (v % 2)) 0 .relaxed .cluster', 896: '.wait (temptyAt (v % 4)) (odd (v / 4)) .relaxed .cluster'}
Rd = {a: (b,) for a, b in Rd.items()}
MASK = {0: (11, 3), 1: (10, 3), 2: (14, 12), 3: (10, 12)}
def fixed(R): return {13: A('(K k)'), 24: L(R % 2), 25: L(R ^ 1), 215: L(MASK[R][0]), 216: L(MASK[R][1]), 700: PT, 705: L(4611756662049538048 + 2176), 710: L(4611756662049538048 + 10368), 715: S, 716: L(0), 717: L(67712), 719: L(75904), 721: S, 729: L(R % 2)}
def head(R): return {**fixed(R), 722: A('(1 - v / 4 % 2)'), 723: A('(v % 4)'), 724: A('(v % 2)'), 725: A('(v / 2 % 2)'), 726: g8, 727: gp, 728: A('(y % 2 ^ 32)')}
SZ = ['have hz := h.sizes']
# the way in
for R in range(4):
    OP = {**regs_at(827, {10: L(262144), 13: A('(K k)'), 24: L(R % 2), 25: L(R ^ 1), 215: L(MASK[R][0]), 216: L(MASK[R][1])}), 16: L(0), 23: L(R), 318: L(1)}
    ov = {837: (A(f'({RK} * 2 ^ 20 + 2176)'), '(sShr (by omega) (by omega) (by omega))'), 838: (L(2176), '(stageBase (by omega) (by decide) (by decide))'), 842: (A(f'({RK} * 2 ^ 20 + 10368)'), '(sShr (by omega) (by omega) (by omega))'), 843: (L(10368), '(stageBase (by omega) (by decide) (by decide))'),
          847: (L(0), '(a_sar (P := 2 ^ 31) (by omega) (by decide) (by omega))'), 850: (S, '(a_sar (P := 128) (by omega) (by decide) (by unfold steps; omega))'), 851: (L(0), '((a_lts ..).trans (ind_zero (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)))'), 854: (S, '(a_maxs (by omega) (by omega))')}
    ac = {830: ('.alloc',), 831: ('.wbar',), 834: ('.barArr 6 160',), 835: ('.ptr',)}
    w = T(381, OP, over=ov, acts=ac).start(); w.run(862)
    out.append(w.theorem(f'mul_in{R}', f'(hr : rk k t.1 = {R})', V='0', pre=SZ, bind='∀ e835 : Nat, ', qe='{ q with ptr := e835 }'))
# the answer read
for y in (1, 0):
    r = {**{q: v for q, v in head(0).items()}}
    ov0 = {}
    for ev_ in (1, 0):
        r[24] = L(1 - ev_)
        ov = {888: (L(0), '((a_lts ..).trans (ind_zero (by rw [toInt_small (by omega), toInt_small (by omega)]; omega)))'), 890: (BASE, '((a_add ..).trans (by omega))'), 899: (A('((y + steps k) % 2 ^ 32)'), '((a_add ..).trans (by omega))')}
        if y == 0 and not ev_: pass
        w = go(f'mul_read{y}{ev_}', 862, 904 if ev_ else 1023, r, {724, 725, 722, 723, 24, 700, 13, 721, 728, 715, 716} if ev_ else {724, 725, 24}, ov, f"{{v {'y ' if ev_ else ''}: Nat}} (hy : {'' if y else '¬'}more (a v) = true)", SZ, acts=Rd, ans=('v', '(v % 2)'), more=(bool(y), 'hy'), yes='hy', ind=True)
IN = out  # the step
def stp(j0): return {**fixed(0), 215: A('x215'), 751: BASE, 754: A('x754'), 758: A('((y + steps k) % 2 ^ 32)'), 740: A('x740'), 748: A('x748'), 722: A('x722'), 723: A('x723'), 724: A('x724'), 725: A('x725'),
                     726: g8, 727: gp, 728: A('((y + j) % 2 ^ 32)'), 759: Ind('j ≠ 0'), 760: A('(steps k - j)'), 761: g8, 762: L(0)}
MM = lambda i: ({925: 0, 941: 1, 960: 2, 981: 3}[i])
acts = {909: ('.wait (fullAt (g % 8)) (odd (g / 8 + 1)) .acquire .cta',), 910: ('.fence .tcAfter',), 925: ('.elect',), 937: ('.mma (g % 8) (v % 4) (decide (j ≠ 0)) 0', 'true'), 941: ('.elect',), 956: ('.mma (g % 8) (v % 4) true 1', 'true'), 960: ('.elect',),
        975: ('.mma (g % 8) (v % 4) true 2', 'true'), 981: ('.elect',), 994: ('.mma (g % 8) (v % 4) true 3', 'true'), 995: ('.fence (.thread .release .cta)',), 996: ('.fence (.restricted (.sharedCta false))',), 1000: ('.elect',)}
DS = {0: '[0, 1, 3]', 2: '[1, 2, 3]'}
ov = {912: (A('((y + (j + 1)) % 2 ^ 32)'), '((a_add ..).trans (by omega))'), 913: Ind('g % 8 = 7'), 914: g8n, 916: gpn, 917: Ind('steps k - j = 1'), 1008: (A('(steps k - (j + 1))'), '((a_add ..).trans (by omega))')}
def pk(q, l, c): return (A(f'(prodOf (g % 8) {q} (v % 4) {"(decide (j ≠ 0))" if q == 0 else "true"}).{l}'), '(packD (by omega) (by dsimp only [prodOf, hiDesc]; omega))')
for i, q in ((931, 0), (933, 0)): pass
import itertools
packs = [i for i in range(904, 1000) if CODE[i].k == 'alu' and CODE[i].op.startswith('pack')]
for n_, i in enumerate(packs): ov[i] = pk(n_ // 2, 'b' if n_ % 2 == 0 else 'a', None)
hy = '{v y j g : Nat} (hj : j < steps k)'
el = [925, 941, 960, 981, 1000]
B = lambda e: dict(bind=f'∀ u{e} z{e} : Nat, ', qe=f'{{ q with fl := u{e} != 0 }}', split=True)
RDS = {761, 762, 726, 727, 728, 760, 759, 751, 717, 719, 705, 710, 772, 774, 758, 765, 754} 
w = go('mul_a', 904, 926, stp(0), RDS, ov, hy, SZ, acts, J='(j + 1)', **B(925)); regs = w.r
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
for R in (0, 2):
    for f in (1, 0):
        for last in (1, 0):
            r = {**regs, 215: L(MASK[R][0]), CODE[1000].dst[1]: Unk('u', (bool(f), 'hf')), CODE[1000].dst[0]: A('z')}
            rr = regs_at(1001, r)
            o2 = {**ov, 1009: (Ind('j + 1 ≠ 0'), '((a_mov ..).trans (ind_one (by omega)).symm)'), 1007: (L(0 if last else 1), f"((a_ne ..).trans ({'ind_zero' if last else 'ind_one'} (by omega)))")}
            ac = {1006: (f'.commit (emptyAt (g % 8)) {DS[R]}', 'true')}
            w = T(1001, rr, over=o2, acts=ac, lead='(fun _ => hq)', commit={1006: DS[R]}).start()
            if not last: w.out.append('  rw [show ind (steps k - j = 1) = 0 from ind_zero (by omega)]'); w.r[762] = L(0)
            if not f: w.out.append('  refine Go.leave rfl hq ?_'); w.n += 1; w.ents.append((1006, 0, ac[1006][0], 'true'))
            w.run(1012 if last else 904); vs = [q for q in rr if str(rr[q]) == f'x{q}']
            out.append(w.theorem(f'mul_c{R}{f}{last}', '{' + ' '.join(f'x{q}' for q in vs) + ' : Nat} ' + f"{{v y j g u z : Nat}} (hj : {'j + 1 = steps k' if last else 'j + 1 < steps k'}) (hf : u {'≠' if f else '='} 0) (hq : q.fl = {'true' if f else 'false'})", J='(j + 1)', pre=SZ)); C[R, f, last] = w
END = C[0, 1, 1].r
# the tile's commit, and the counters turned
r = {**regs_at(1012, {**END, 754: Adr(RK, A('(v % 4)').mul(8)), 723: A('(v % 4)')})}
w = go('mul_d', 1012, 1016, r, {754}, {}, '{v : Nat}', acts={1015: ('.elect',)}, J='(S + 1)', bind='∀ u1015 z1015 : Nat, ', qe='{ q with fl := u1015 != 0 }', split=True)
TD = {0: '[0, 1]', 2: '[2, 3]'}
TN = {**w.r, 722: A('(1 - v / 4 % 2)'), 723: A('(v % 4)'), 725: A('(v / 2 % 2)'), 748: A('(v % 2)') + L(1)}
for R in (0, 2):
    for f in (1, 0):
        rr = regs_at(1016, {**TN, 24: L(0), 216: L(MASK[R][1]), CODE[1015].dst[1]: Unk('u', (bool(f), 'hf')), CODE[1015].dst[0]: A('z')})
        ac = {1022: (f'.commit (tfullAt (v % 4)) {TD[R]}', 'true')}
        w = T(1016, rr, over={}, acts=ac, lead='(fun _ => hq)', commit={1022: TD[R]}).start()
        if not f: w.out.append('  refine Go.leave rfl hq ?_'); w.n += 1; w.ents.append((1022, 0, ac[1022][0], 'true'))
        w.run(1023); vs = [q for q in rr if str(rr[q]) == f'x{q}']
        out.append(w.theorem(f'mul_e{R}{f}', '{' + ' '.join(f'x{q}' for q in vs) + ' : Nat} ' + f"{{v u z : Nat}} (hf : u {'≠' if f else '='} 0) (hq : q.fl = {'true' if f else 'false'})", J='(S + 1)'))
TW = {**w.r}
OT = {1023: Ind('v % 2 = 1'), 1026: Ind('v % 4 = 3'), 1027: A('((v + 1) % 4)'), 1029: A('(1 - (v + 1) / 4 % 2)'), 1031: A('((v + 1) / 2 % 2)'), 1032: A('((v + 1) % 2)')}
for y in (1, 0):
    r = {**TW, 740: Ind('more (a v) = true', (bool(y), 'hy')), 748: A('(v % 2)') + L(1), 722: A('(1 - v / 4 % 2)'), 723: A('(v % 4)'), 725: A('(v / 2 % 2)')}
    w = go(f'mul_t{y}', 1023, 862 if y else 1034, {**head(0), **r}, {740, 748, 722, 723, 725}, OT, f"{{v : Nat}} (hy : {'' if y else '¬'}more (a v) = true)", acts={})
# the end
ow = {}; b = 1043
for i in range(3): ow[b + 1 + 9 * i] = Ind(f'(V + {i}) % 4 = 3'); ow[b + 2 + 9 * i] = A(f'((V + {i + 1}) % 4)'); ow[b + 4 + 9 * i] = A(f'(1 - (V + {i + 1}) / 4 % 2)')
for R in range(4):
    e = R % 2 == 0
    ac = {1035: ('.relinquish',), **({1042 + 9 * i: (f'.wait (temptyAt ((V + {i}) % 4)) (odd ((V + {i}) / 4)) .relaxed .cluster',) for i in range(4)} if e else {1074: (f'.arrive {R ^ 1} doneAt 0 .release .cluster',)}),
          1080: ('.wait doneAt (odd 1) .acquire .cluster',), 1081: ('.fence .tcAfter',), 1082: ('.fence .tcBefore',), 1089: ('.dealloc',)}
    if e: ac[1087] = (f'.arrive {R ^ 1} doneAt 0 .relaxed .cluster',)
    rr = regs_at(1034, {24: L(R % 2), 25: L(R ^ 1), 700: PT, 722: A('(1 - V / 4 % 2)'), 723: A('(V % 4)')})
    w = T(1034, rr, over=ow, acts=ac).start()
    while w.pc != 1874: w.step()
    w.step(); out.append(w.theorem(f'mul_end{R}', f'{{V : Nat}} (hr : rk k t.1 = {R})', V='(V + 1)', tail=1, F='[]'))
open(OUT + '/MultLines.lean', 'w').write(HEAD % ('MultBase', 'The multiplying warp, line by line', 'multiplying.py') + '\n'.join(out) + TAIL)

# ---- joined ----
def nice(d): return '[' + ', '.join(f'({a}, {v})' for a, v in d.items()) + ']'
xs = lambda r, known: {q: (known[q] if q in known else v) for q, v in r.items()}
o = []
for R in range(4):
    H = {**head(R)}
    o.append(f'abbrev mHead{R} (k : KLaunch) (p v g y : Nat) : Regs :=\n  {nice(regs_at(862, H)).replace("q.ptr", "p")}\n')
nb = {i: max(BW[i, 0].n, BW[i, 1].n) for i in range(4)}
nc = max(C[r].n for r in C)
STEP = """
abbrev mStep@R (t : Thread k) (a : Nat → Nat) (p v g j y : Nat) : Regs :=
  @REGS

/-- A step of the products. -/
theorem mul_step@R (h : Setup k d) {v g j y : Nat} {f : Bool} (hj : j < steps k) {F : List Entry}
    (cont : ∀ f : Bool, if j + 1 = steps k then Go k d t a n 1012 (m + 5) 2 { q with fl := f } (mFull@R t a q.ptr v (g + 1) y) F
      else Go k d t a n 904 (m + 5) 2 { q with fl := f } (mStep@R t a q.ptr v (g + 1) (j + 1) y) F) :
    Go k d t a (n + @N) 904 m 2 { q with fl := f } (mStep@R t a q.ptr v g j y) (mul1 k t.1 v j g m ++ F) := by
  have t5 (u z : Nat) :=
    let c := cont (u != 0)
    show Go k d t a (n + @C) 1001 _ _ { q with fl := u != 0 } _ _ from
    dite (j + 1 = steps k) (fun hl => dite (u = 0) (fun hu => (mul_c@R01 (g := g) (z := z) h hl hu (by simp [hu]) (by rw [ite_eq_left hl] at c; exact c)).mono (by omega)) (fun hu => (mul_c@R11 (g := g) (z := z) h hl hu (by simpa using hu) (by rw [ite_eq_left hl] at c; exact c)).mono (by omega)))
      (fun hl => dite (u = 0) (fun hu => (mul_c@R00 (g := g) (z := z) h (by omega) hu (by simp [hu]) (by rw [ite_eq_right hl] at c; exact c)).mono (by omega)) (fun hu => (mul_c@R10 (g := g) (z := z) h (by omega) hu (by simpa using hu) (by rw [ite_eq_right hl] at c; exact c)).mono (by omega)))
@TS  have e1 : mul1 k t.1 v j g m = @ENTS := by
    unfold mul1; simp only [fillers, hr, @FR]
  rw [e1]
  exact mul_a (q := { q with fl := f }) h hj t1
"""
ST = {**regs_at(904, stp(0))}
def know(R): return {13: A('(K k)'), 24: L(0), 25: L(R ^ 1), 215: L(MASK[R][0]), 216: L(MASK[R][1]), 700: PT, 715: S, 716: L(0), 721: S, 722: A('(1 - v / 4 % 2)'), 723: A('(v % 4)'), 725: A('(v / 2 % 2)'), 740: A('(ind (more (a v) = true))'), 748: A('(v % 2 + 1)'), 754: Adr(RK, A('(v % 4)').mul(8))}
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
    es = [('925w', None)]
    ws = [WA, *[BW[i, 1] for i in range(4)], C[R, 1, 0]]; dm = 0; es = []
    for w in ws:
        for l, m_, act, ld in w.ents: es.append(f'⟨v + 1, j + 1, {l}, {"m" if m_ + dm == 0 else f"m + {m_ + dm}"}, {act}, {ld}⟩')
        dm += w.dm
    full = xs(regs_at(1012, {**END}), know(R)); full = {q: v for q, v in full.items()}
    fr = f'show ({R} : Nat) = 0 by decide' if R == 0 else f'show ¬({R} : Nat) = 0 by decide'
    s = STEP.replace('@REGS', nice(xs(ST, know(R))).replace('q.ptr', 'p')).replace('@TS', ts).replace('@ENTS', '[' + ', '.join(es) + ']').replace('@N', str(acc + WA.n)).replace('@C', str(nc)).replace('@FR', fr + (', ite_true' if R == 0 else ', ite_false')).replace('(h : Setup k d) {v g', f'(h : Setup k d) (hr : rk k t.1 = {R}) {{v g')
    jl.append(f'abbrev mFull{R} (t : Thread k) (a : Nat → Nat) (p v g y : Nat) : Regs :=\n  {nice(full).replace("q.ptr", "p").replace("((g + 1) % 8)", "(g % 8)").replace("((g + 1) / 8 % 2)", "(g / 8 % 2)")}\n')
    jl.append(s.replace('@R', str(R)))
open(OUT + '/MultStep.lean', 'w').write(HEAD % ('MultLines', "The multiplying warp: a step, whichever lanes are elected", 'multiplying.py') + '\n'.join(o + jl) + TAIL)

EVEN = """
theorem mul_steps@R (h : Setup k d) (hr : rk k t.1 = @R) {v y : Nat} {F : List Entry} {G : Nat} (hG : G = v * steps k + steps k)
    (cont : ∀ f : Bool, Go k d t a n 1012 (m + 5 * steps k) 2 { q with fl := f } (mFull@R t a q.ptr v G y) F) :
    ∀ {i j : Nat} {f : Bool}, j + (i + 1) = steps k →
      Go k d t a (n + @N * (i + 1)) 904 (m + 5 * j) 2 { q with fl := f } (mStep@R t a q.ptr v (v * steps k + j) j y) (loop (fun j => mul1 k t.1 v j (v * steps k + j) (m + 5 * j)) (i + 1) j ++ F)
  | 0, j, f, hj => by
    rw [loop, loop, List.append_nil]
    refine (mul_step@R (n := n) h hr (by omega) fun f' => ?_).mono (by omega)
    have := cont f'
    rw [show m + 5 * steps k = m + 5 * j + 5 by omega, show G = v * steps k + j + 1 by omega] at this
    rw [ite_eq_left (by omega)]; exact this
  | i + 1, j, f, hj => by
    rw [loop, List.append_assoc]
    refine (mul_step@R (n := n + @N * (i + 1)) h hr (by omega) fun f' => ?_).mono (by omega)
    rw [ite_eq_right (by omega)]
    exact mul_steps@R h hr hG cont (i := i) (j := j + 1) (by omega)

/-- A square, in a pair's first block. -/
theorem mul_square@R (h : Setup k d) (hr : rk k t.1 = @R) {v y : Nat} {f : Bool} {F : List Entry}
    (cont : ∀ f : Bool, if more (a v) then Go k d t a n 862 (m0 0 + 3 + (v + 1) * (5 * steps k + 1)) 2 { q with fl := f } (mHead@R k q.ptr (v + 1) ((v + 1) * steps k) (y + steps k)) F
      else Go k d t a n 1034 (m0 0 + 3 + (v + 1) * (5 * steps k + 1)) 2 { q with fl := f } [(24, 0), (25, @X), (700, q.ptr), (722, 1 - (v + 1) / 4 % 2), (723, (v + 1) % 4)] F) :
    Go k d t a (n + (100 + @N * steps k)) 862 (m0 0 + 3 + v * (5 * steps k + 1)) 2 { q with fl := f } (mHead@R k q.ptr v (v * steps k) y) (multiplying k t.1 0 v ++ F) := by
  have hz := h.sizes
  obtain ⟨i, hi⟩ : ∃ i, steps k = i + 1 := ⟨steps k - 1, by omega⟩
  have hm : m0 0 + 3 + (v + 1) * (5 * steps k + 1) = m0 0 + 3 + v * (5 * steps k + 1) + 5 * steps k + 1 := by ring
  have hG : (v + 1) * steps k = v * steps k + steps k := by ring
  rw [hm] at cont
  have last (u z : Nat) :=
    let c := cont (u != 0)
    show Go k d t a (n + 30) 1016 (m0 0 + 3 + v * (5 * steps k + 1) + 5 * steps k + 1) 2 { q with fl := u != 0 } _ _ from
    dite (more (a v) = true) (fun hy =>
        let c' := mul_t1 h hy (by rw [ite_eq_left hy] at c; exact c)
        dite (u = 0) (fun hu => (mul_e@R0 (S := steps k) (z := z) h hu (by simp [hu]) c').mono (by omega)) (fun hu => (mul_e@@1 (S := steps k) (z := z) h hu (by simpa using hu) c').mono (by omega)))
      (fun hy =>
        let c' := mul_t0 h hy (by rw [ite_eq_right hy] at c; exact c)
        dite (u = 0) (fun hu => (mul_e@R0 (S := steps k) (z := z) h hu (by simp [hu]) c').mono (by omega)) (fun hu => (mul_e@@1 (S := steps k) (z := z) h hu (by simpa using hu) c').mono (by omega)))
  have full (f : Bool) :=
    show Go k d t a (n + 40) 1012 (m0 0 + 3 + v * (5 * steps k + 1) + 5 * steps k) 2 { q with fl := f } (mFull@R t a q.ptr v ((v + 1) * steps k) y) _ from
    (mul_d (S := steps k) (q := { q with fl := f }) h last).mono (by omega)
  have all := mul_steps@R h hr hG full (i := i) (j := 0) (f := f) (by omega)
  rw [← hi] at all
  have e1 : multiplying k t.1 0 v = [⟨v + 1, 0, 868, m0 0 + 3 + v * (5 * steps k + 1), .wait (ansAt (v % 2)) (odd (v / 2 + 1)) .acquire .cta, false⟩, ⟨v + 1, 0, 871, m0 0 + 3 + v * (5 * steps k + 1), .answer (v % 2) v, false⟩, ⟨v + 1, 0, 880, m0 0 + 3 + v * (5 * steps k + 1), .fence (.proxy (.sp .shared)), false⟩,
      ⟨v + 1, 0, 881, m0 0 + 3 + v * (5 * steps k + 1), .fence (.restricted (.sharedCta true)), false⟩, ⟨v + 1, 0, 885, m0 0 + 3 + v * (5 * steps k + 1), .arrive 0 (backAt (v % 2)) 0 .relaxed .cluster, false⟩, ⟨v + 1, 0, 896, m0 0 + 3 + v * (5 * steps k + 1), .wait (temptyAt (v % 4)) (odd (v / 4)) .relaxed .cluster, false⟩] ++
      (loop (fun j => mul1 k t.1 v j (v * steps k + j) (m0 0 + 3 + v * (5 * steps k + 1) + 5 * j)) (steps k) 0 ++ [⟨v + 1, steps k + 1, 1015, m0 0 + 3 + v * (5 * steps k + 1) + 5 * steps k, .elect, false⟩, ⟨v + 1, steps k + 1, 1022, m0 0 + 3 + v * (5 * steps k + 1) + 5 * steps k + 1, .commit (tfullAt (v % 4)) [@R, @R1], true⟩]) := by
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
    (cont : if more (a v) then Go k d t a n 862 (m0 0 + 3) 2 q (mHead@R k q.ptr (v + 1) 0 0) F
      else Go k d t a n 1034 (m0 0 + 3) 2 q [(24, 1), (25, @X), (700, q.ptr), (722, 1 - (v + 1) / 4 % 2), (723, (v + 1) % 4)] F) :
    Go k d t a (n + 60) 862 (m0 0 + 3) 2 q (mHead@R k q.ptr v 0 0) (multiplying k t.1 0 v ++ F) := by
  have e1 : multiplying k t.1 0 v = reading v 0 (m0 0 + 3) ![868, 871, 880, 881, 885] := by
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
