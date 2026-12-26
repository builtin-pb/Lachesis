"""The opening."""
import sys, os; sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from walk import *
out = []
class T(Walk):
    def step(s):
        x = CODE[s.pc]; act = s.o['acts'].get(s.pc); skip = x.g is not None and x.k != 'bra' and s.truth(x.g)[0] != x.gs
        if x.k in ('shfl', 'elect', 'fence') and not act: act = ({'shfl': '.shfl', 'elect': '.elect', 'fence': '.fence (.restricted .mbarInit)'}[x.k],)
        if act and not skip: s.entry(act[0], act[1] if len(act) > 1 else 'false')
        super().step()
WP, FL = A('(wp t)'), (lambda l: (bool(l), 'hl'))
INI = {}
BY = {}
def inits(xs):
    for l, o, c in xs: INI[l] = (f'.init {o} {c}', 'true')
inits([(73 + 4 * s, f'(fullAt {s})', 1) for s in range(8)] + [(75 + 4 * s, f'(emptyAt {s})', '(1 + rk k t.1 % 2)') for s in range(8)])
inits([(127, 128, 32), (130, 160, 128), (132, 136, 32), (134, 168, 128), (136, 144, 32), (138, 176, 128), (140, 152, 32), (142, 184, 128), (158, 192, 32), (160, 200, 32)])
inits([(177, '(ansAt 0)', 1), (180, '(backAt 0)', 800), (182, '(ansAt 1)', 1), (184, '(backAt 1)', 800)])
for i in range(4): inits([(201 + (3 if i else 0) + 4 * i - (2 if i else 0) * 1, 0, 0)]) if 0 else None
inits([(201, '(tfullAt 0)', 1), (204, '(temptyAt 0)', 256), (206, '(tfullAt 1)', 1), (208, '(temptyAt 1)', 256), (210, '(tfullAt 2)', 1), (212, '(temptyAt 2)', 256), (214, '(tfullAt 3)', 1), (216, '(temptyAt 3)', 256)])
inits([(233, '(goAt 0)', 32), (235, '(askedAt 0)', 32), (237, '(goAt 1)', 32), (239, '(askedAt 1)', 32)])
def seg(name, pc, stop, regs, read, hy, over=None, l=None, acts=None, lead='(fun _ => hq)', cl=0, qe='q', pre=(), end=0, cle=None):
    r = {q: v for q, v in regs_at(pc, {**{q: A(f'x{q}') for q in range(400) if q in LIVE[pc]}, **regs}).items() if q in LIVE[pc]}
    vs = [q for q in r if str(r[q]) == f'x{q}']
    w = T(pc, r, over=over or {}, acts={**INI, **(acts or {})}, open=True, flag=FL(l) if l is not None else None, lead=lead, end=end).start(); w.cl0 = cl; w.run(stop)
    # inside a stretch the election's outcome is what the entries behind it go by
    t = w.theorem(name, ('{' + ' '.join(f'x{q}' for q in vs) + ' : Nat} ' if vs else '') + hy, V='0', J='0', cl=cl, qe=qe, pre=pre, cle=cle)
    out.append(t); BY[name] = w; return w
E1 = '{ q with fl := decide (ln t = el t) }'
wne = lambda n, t: (Ind(f'¬wp t = {n}', (t, 'hw')), 'neInd (by omega)')
S0 = {0: A('t.2.val'), 1: A(RK), 2: A('(cx k t.1)'), 3: A('(cx k t.1 % 2)'), 4: A('(cy k t.1 % 2)'), 5: L(0), 6: A('(cy k t.1)'), 7: L(0), 8: A('k.grid.1'), 9: A('k.grid.2.1')}
ovA = {4: (WP, '((a_shr_div (P := 32) (by decide)).trans (by omega))'), 13: (A(f'({RK} % 2)'), '((a_low (k := 1) rfl (by decide)).trans rfl)'), 14: (A(f'(mate {RK})'), '(mate_xor hrk)')}
PA = ['have ht := h.tid t; have hwp : wp t = t.2.val / 32 := rfl']
for l, one in ((0, None), (1, 0), (1, 1)):
    hy = (f"(hl : {'' if l else '¬'}ln t = el t)" + ('' if one is None else f" (hw : {'¬' if not one else ''}wp t = 1)"))
    ov = {**ovA, 21: (Ind('¬wp t = 1', None if one is None else (not one, 'hw' if not one else '(not_not_intro hw)')), '(neInd (by omega))')}
    seg(f'open_a{l}{"" if one is None else one}', 0, 33, S0, None, hy, ov, l, qe=E1, pre=PA)
for l, th in ((0, None), (1, 0), (1, 1)):
    hy = f"" + ('' if th is None else f"(hw : {'¬' if not th else ''}wp t = 3)")
    ov = {34: (Ind('¬wp t = 3', None if th is None else (not th, 'hw' if not th else '(not_not_intro hw)')), '(neInd (by omega))')}
    seg(f'open_b{l}{"" if th is None else th}', 33, 45, {10: L(262144), 16: WP, 20: L(l)}, None, hy, ov, l, pre=PA)
ZS = [(45, 104, 0), (104, 143, 1), (143, 161, 3), (161, 185, 4), (185, 217, 5), (217, 240, 3)]
cmp_ = {0: 58, 1: 114, 2: 145, 3: 164, 4: 188, 5: 220}
class U(T):
    def step(s):
        e = CODE[s.pc].k == 'elect' and s.pc in (64, 119, 150, 169, 193, 225)
        super().step()
        # the entries of the lane that is not elected are passed over
        if e and not s.o['flag'][0]:
            for i in sorted(i for i in INI if s.pc0 < i < s.o['end']): s.out.append('  refine Go.leave rfl (decide_eq_false hl) ?_'); s.n += 1; s.ents.append((i, s.dm, INI[i][0], 'true'))
for n_, (p, q_, wn) in enumerate(ZS):
    for me in (0, 1):
        for l in (0, 1) if me or n_ < 2 else (None,):
            regs = {15: WP, 16: WP, 1: A(RK), 14: A('t.2.val')}
            hy = f"(hw : {'¬' if not me else ''}wp t = {wn})" + ('' if l is None else f" (hl : {'' if l else '¬'}ln t = el t)")
            ov = {cmp_[n_]: (Ind(f'¬wp t = {wn}', (not me, 'hw' if not me else '(not_not_intro hw)')), '(neInd (by omega))')}
            ov[162] = (A('(ln t)'), '((a_low (k := 5) rfl (by decide)).trans rfl)')
            if n_ == 0:
                regs.update({20: L(l), 24: A(f'({RK} % 2)')})
                ov.update({46: (Ind(f'{RK} % 2 = 0'), '(eqInd (by omega))'), 47: (Ind('wp t = 2'), '(eqInd (by omega))'), 69: (A(f'({RK} % 2)'), '((a_low (k := 1) rfl (by decide)).trans rfl)'), 70: (A(f'(1 + {RK} % 2)'), '((a_add ..).trans (by omega))')})
            T0 = T; T = U
            seg(f'open_{"cdefgh"[n_]}{me}{"" if l is None else l}', p, q_, regs, None, hy, ov, l, lead='(fun _ => decide_eq_true hl)', qe=E1 if l is not None else 'q', pre=PA, end=q_)
            T = T0
D = '{ q with fl := decide (ln t = el t) }'
# the last barrier, the pair's hand-shake, by the lane first elected
for me in (0, 1):
    for l in (0, 1):
        ov = {q_: (Ind('¬wp t = 0', (not me, 'hw' if not me else '(not_not_intro hw)')), '(neInd (by omega))') for q_ in (240, 249)}
        seg(f'open_i{me}{l}', 240, 251, {16: WP, 20: L(l)}, None, f"(hw : {'¬' if not me else ''}wp t = 0)", ov, l, lead='nofun', acts={248: ('.init doneAt 32',)}, pre=PA)
for me in (0, 1):
    for R in range(4):
        x, y = R % 2, R // 2; to = ((R ^ 1) - R) * 2 ** 24 % 2 ** 32
        regs = {2: A('(cx k t.1)'), 3: A('(cx k t.1 % 2)'), 4: A('(cy k t.1 % 2)'), 1: A(RK), 23: A(RK), 24: A(f'({RK} % 2)'), 25: A(f'(mate {RK})'), 192: Ind('¬wp t = 0', (not me, 'hw' if not me else '(not_not_intro hw)')), 5: L(0)}
        ov = {252: A('(cx k t.1)'), 253: (L(x), '((a_low (k := 1) rfl (by decide)).trans (by omega))'), 258: (L(to), '(subTo (by omega) (by omega) (by omega) (by omega))'), 260: (L(R * 4096), '(shlLit (P := 4096) (by decide) (by omega))'),
              265: (L(2 * 2 ** R), f'(by rw [hr]; rfl)'), 268: (L(5 * 2 ** x), f'(by rw [hr]; rfl)'), 277: (L(0), '((a_gtu ..).trans (ind_zero (by omega)))'), 278: (L(int(y != 0)), f"((a_ne ..).trans ({'ind_one' if y != 0 else 'ind_zero'} (by omega)))"), 282: (L(int(y != 1)), f"((a_ne ..).trans ({'ind_one' if y != 1 else 'ind_zero'} (by omega)))"),
              292: (L(2 ** R), '(by rw [hr]; rfl)'), 296: (L(0), '(bitOff (by omega))'), 297: (L(2 * y), '(shlLit (P := 2) (by decide) (by omega))')}
        seg(f'open_j{me}{R}', 251, 302, regs, None, f"(hw : {'¬' if not me else ''}wp t = 0) (hr : rk k t.1 = {R}) (hx : cx k t.1 % 2 = {x}) (hy : cy k t.1 % 2 = {y})", ov, acts={251: ('.clu true',)}, cle=1, pre=PA + [f'have hm : mate (rk k t.1) = {R ^ 1} := by rw [hr]; rfl'])
X, Y = 'cx k t.1', 'cy k t.1'
for tn in (1, 0):
    dn = "(by simp only [down2, corner, ht, ite_true]; omega)" if tn else "(by simp only [down2, corner, ht, ite_false]; omega)"
    ac = dn.replace('down2', 'across2')
    ov = {362: (L(1 - tn), '(by rw [ho]; rfl)'), 368: (A(f'({X} / 2)'), '(half (by omega))'), 372: (A(f'({Y} / 2)'), '(half (by omega))'), 369: (A(f'({X} / 2)'), '((a_shr_div (P := 1) (by decide)).trans (by omega))'), 373: (A(f'({Y} / 2)'), '((a_shr_div (P := 1) (by decide)).trans (by omega))'),
          375: (A(f'(ofInt 32 (({Y} / 2 : Nat) - ({X} / 2 : Nat) : Int))'), '(a_sub ..)'), 377: (A(f'(ofInt 32 (({X} / 2 : Nat) - ({Y} / 2 : Nat) : Int))'), '(a_sub ..)'), 376: (A('(down2 k t.1 (fun _ => 0) 0)'), f'((turnd rfl (by omega)).trans {dn})'), 378: (A('(across2 k t.1 (fun _ => 0) 0)'), f'((turnd rfl (by omega)).trans {ac})'),
          379: (Ind('¬wp t = 2'), '(neInd (by omega))')}
    pre = ['have htd := h.tid t; have hwp : wp t = t.2.val / 32 := rfl'] + [f"have ho : field k 1968 4 = {tn} := by rw [h.host.order]; simp [ht]", 'have hh := h.half', 'obtain ⟨gx, gy, hg, -, -, -, -, h5, h6⟩ := h.grid', 'have hpl := h.place t.1.isLt; have h7 := hpl.2.1; have h8 := hpl.2.2.1; rw [hg] at h7 h8; simp only at h7 h8']
    if not tn: pre += [f'have e1 : {X} = down2 k t.1 (fun _ => 0) 0 := {dn}', f'have e2 : {Y} = across2 k t.1 (fun _ => 0) 0 := {ac}']
    regs = {193: A(f'({X})'), 6: A(f'({Y})'), 7: L(0), 10: L(262144), 16: WP}
    w = seg(f'open_k{tn}', 302, 381, regs, None, f"(ht : {'' if tn else '¬'}turned k)", ov, acts={380: ('.clu false',)}, cl=1, cle=2, pre=pre) if tn else None
    if not tn:
        r = {q: v for q, v in {**{q: A(f'x{q}') for q in range(400) if q in LIVE[302]}, **regs}.items() if q in LIVE[302] - NEVER}
        w = T(302, r, over=ov, acts={380: ('.clu false',)}, open=True, flag=None, lead='nofun').start()
        while w.pc != 379: w.step()
        nr = {**w.r, 193: A('(down2 k t.1 (fun _ => 0) 0)'), 240: A('(across2 k t.1 (fun _ => 0) 0)')}; nr = {q: nr[q] for q in sorted(nr) if q in LIVE[379] - NEVER}
        w.out.append(f"  refine Go.sel (b' := {w.regs(nr)}) ⟨" + ''.join({193: 'congrArg some e1, ', 240: 'congrArg some e2, '}.get(q, 'rfl, ') for q in nr) + 'trivial⟩ ?_'); w.r = nr
        w.run(381); vs = [q for q in r if str(r[q]) == f'x{q}']
        out.append(w.theorem(f'open_k0', '{' + ' '.join(f'x{q}' for q in vs) + ' : Nat} (ht : ¬turned k)', V='0', cl=1, cle=2, pre=pre))
open(OUT + '/OpenLines.lean', 'w').write(HEAD % ('OpenBase', 'The opening, line by line', 'opening.py') + '\n'.join(out) + TAIL)

# ---- joined ----
I0 = ', '.join(f'({l}, {INI[l][0][6:].rsplit(" ", 1)[0] if s_ % 2 == 0 else INI[l][0][6:].split(") (")[0] + ")"}, {"1" if s_ % 2 == 0 else "1 + rk k c % 2"})' for s_, l in enumerate(sorted(l for l in INI if 72 < l < 104)))
def nice(d): return '[' + ', '.join(f'({a}, {v})' for a, v in d.items()) + ']'
W_ = {}
o = []
R251 = regs_at(251, {1: A(RK), 2: A('(cx k t.1)'), 3: A('(cx k t.1 % 2)'), 4: A('(cy k t.1 % 2)'), 5: L(0), 6: A('(cy k t.1)'), 7: L(0), 8: A('k.grid.1'), 9: A('k.grid.2.1'), 10: L(262144), 11: A('(field k 4 4)'), 12: A('(field k 8 4)'), 13: A('(field k 12 4)'), 14: A('t.2.val'), 16: WP, 23: A(RK), 24: A(f'({RK} % 2)'), 25: A(f'(mate {RK})'),
     27: A('(field k 1280 8)'), 28: A('(field k 1288 1)'), 30: A('(field k 1296 8)'), 31: A('(field k 1304 1)'), 54: A('x'), 132: A('(ln t)'), 192: Ind('¬wp t = 0')})
o.append(f'theorem inits0_eq (k : KLaunch) (c : Nat) : inits0 k c = [{I0}] := rfl\n')
o.append(f'/-- The registers before the cluster\'s barrier; `x`: whether the thread is the loading warp\'s elected lane in a pair\'s first block. -/\nabbrev oAt (k : KLaunch) (t : Thread k) (x : Nat) : Regs :=\n  {nice(R251)}\n')
o.append('''/-- From the cluster's barrier on: the masks, by the rank, and the thread's own square. -/
theorem open_tail (h : Setup k d) {x : Nat} (hx : x = if rk k t.1 % 2 = 0 ∧ wp t = 2 ∧ ln t = el t then 1 else 0) (cont : Go k d t a n 381 (m + 2) 2 q (regsOpen k t) F) :
    Go k d t a (n + 120) 251 m 0 q (oAt k t x) (⟨0, 0, 251, m, .clu true, false⟩ :: ⟨0, 0, 380, m + 1, .clu false, false⟩ :: F) := by
  have hrk := h.rk_lt t.1
  have hpl := (h.place t.1.isLt).2.2.2
  have square {x23 x24 x25 x54 x132 x194 x199 x203 x204 x207 x211 x212 x213 x215 x216 : Nat} (hs : Keeps [(8, k.grid.1), (9, k.grid.2.1), (10, 262144), (11, field k 4 4), (12, field k 8 4), (13, field k 12 4), (14, t.2.val), (16, wp t), (23, x23), (24, x24), (25, x25), (27, field k 1280 8), (28, field k 1288 1), (30, field k 1296 8), (31, field k 1304 1), (54, x54), (132, x132), (193, down2 k t.1 (fun _ => 0) 0), (194, x194), (199, x199), (203, x203), (204, x204), (207, x207), (211, x211), (212, x212), (213, x213), (215, x215), (216, x216), (240, across2 k t.1 (fun _ => 0) 0), (241, 0), (242, 0), (300, field k 1968 4), (318, ind ¬wp t = 2)] (regsOpen k t)) :=
    show Go k d t a (n + 40) 302 (m + 1) 1 q _ _ from
    dite (turned k) (fun ht => (open_k1 h ht (Go.sel hs cont)).mono (by omega)) (fun ht => (open_k0 h ht (Go.sel hs cont)).mono (by omega))
  subst hx
  obtain hr | hr | hr | hr : rk k t.1 = 0 ∨ rk k t.1 = 1 ∨ rk k t.1 = 2 ∨ rk k t.1 = 3 := by omega
  all_goals by_cases hw : wp t = 0
''' + ''.join(f'''  {'·' } exact (open_j{me}{R} h hw hr (by omega) (by omega) (square (by simp [Keeps, regsOpen, hw, hr, List.lookup, mate, ind, M, N, K, Arr.addr]))).mono (by omega)
''' for R in range(4) for me in (1, 0)))
for w in range(8):
    for l in (1, 0):
        o.append(f'''theorem open_w{w}{l} (h : Setup k d) (hw : wp t = {w}) (hl : {'' if l else '¬'}ln t = el t) (cont : Go k d t a n 381 (m0 {w}) 2 {{ fl := decide (ln t = el t) }} (regsOpen k t) F) :
    Go k d t a (n + 1000) 0 0 0 {{}} (regs0 k t) (opening k t.1 {w} (ln t) (el t) ++ F) := by''')
        hy = lambda n: 'hw' if w == n else f'(by omega)'
        segs = [f'open_a1{int(w == 1)} h hl {hy(1)}' if l else 'open_a0 h hl', f'open_b1{int(w == 3)} h {hy(3)}' if l else 'open_b0 h',
                f'open_c{int(w == 0)}{l} h {hy(0)} hl', f'open_d{int(w == 1)}{l} h {hy(1)} hl']
        for nm, wn in (('e', 3), ('f', 4), ('g', 5), ('h', 3)):
            segs.append(f'open_{nm}1{l} h hw hl' if w == wn else f'open_{nm}0 h {hy(wn)}')
        segs.append(f'open_i{int(w == 0)}{l} h {hy(0)}')
        term = '(open_tail (m := m0 %d - 2) h (by simp [hw, hl%s]) cont)' % (w, ', ind' if w == 2 else '')
        for s_ in reversed(segs): term = f'({s_} {term})'
        es, dm = [], 0
        for s_ in segs:
            w_ = BY[s_.split()[0]]
            for l_, m_, act, ld in w_.ents: es.append(f'⟨0, 0, {l_}, {dm + m_}, {act}, {ld}⟩')
            dm += w_.dm
        es += [f'⟨0, 0, 251, {dm}, .clu true, false⟩', f'⟨0, 0, 380, {dm + 1}, .clu false, false⟩']
        o.append(f"  have e : opening k t.1 {w} (ln t) (el t) = [" + ', '.join(es) + "] := by\n  " + (f"  simp only [opening, show (ln t = el t) = {'True' if l else 'False'} by simp [hl], and_{'true' if l else 'false'}, ite_{'true' if l else 'false'}]" if w == 0 else '') + ('\n    rw [inits0_eq]; simp only [setUp, List.map_cons, List.map_nil]\n    rfl' if w == 0 else '  rfl') + f'\n  rw [e]\n  exact Go.mono {term} (by omega)\n')
o.append('''/-- **The opening.** -/
theorem open_walk (h : Setup k d) : ∃ n0, ∀ (a : Nat → Nat) (n : Nat) (F : List Entry), (∀ f : Bool, Go k d t a n 381 (m0 (wp t)) 2 { fl := f } (regsOpen k t) F) →
    Go k d t a (n + n0) 0 0 0 {} (regs0 k t) (opening k t.1 (wp t) (ln t) (el t) ++ F) := by
  refine ⟨1000, fun a n F cont => ?_⟩
  have ht := h.tid t
  have hw8 : wp t < 8 := by change t.2.val / 32 < 8; omega
  replace cont := cont (decide (ln t = el t))
  have cases8 : ''' + ' ∨ '.join(f'wp t = {w}' for w in range(8)) + ''' := by omega
  rcases cases8 with ''' + ' | '.join(['hw'] * 8) + '''
''' + ''.join(f'''  · rw [hw] at cont ⊢
    by_cases hl : ln t = el t
    · exact open_w{w}1 h hw hl cont
    · exact open_w{w}0 h hw hl cont
''' for w in range(8)))
for w in (3, 1):
    x = T(381, {16: L(w), 23: A(RK), 318: L(1)}, over={727: (L(1), '((a_ne ..).trans (ind_one (by omega)))')} if w == 1 else {727: (Ind('¬rk k t.1 = 0'), '(neInd (by omega))')}, acts={}).start()
    while x.pc != 1874: x.step()
    x.step(); o.append(x.theorem(f'idle{w}', '(hr : rk k t.1 ≠ 0)' if w == 1 else '', tail=1, F='[]'))
o.append('''
theorem loop_none {f g : Nat} : loop (fun _ => ([] : List Entry)) f g = [] := by
  induction f generalizing g with
  | zero => rfl
  | succ f ih => rw [loop, ih]; rfl

/-- The warps that are done exit. -/
theorem idle_walk (h : Setup k d) (hw : wp t = 3 ∨ wp t = 1 ∧ rk k t.1 ≠ 0) : Role k d t := by
  intro V
  refine ⟨40, fun a _ f => ?_⟩
  rcases hw with hw | ⟨hw, hr⟩ <;> rw [hw]
  · simp only [before, visit, closing, show ¬(3 : Nat) = 0 by decide, show ¬(3 : Nat) = 1 by decide, show ¬(3 : Nat) = 2 by decide, show ¬4 ≤ (3 : Nat) by decide, false_and, ite_false, loop_none, List.append_nil]
    exact (Go.sel (by simp [Keeps, regsOpen, hw, List.lookup]) (idle3 (m := m0 3) h)).mono (by omega)
  · simp only [before, visit, closing, show ¬(1 : Nat) = 0 by decide, show ¬(1 : Nat) = 2 by decide, show ¬4 ≤ (1 : Nat) by decide, hr, and_false, ite_false, loop_none, List.append_nil]
    exact (Go.sel (by simp [Keeps, regsOpen, hw, List.lookup]) (idle1 (m := m0 1) h hr)).mono (by omega)
''')
open(OUT + '/Opening.lean', 'w').write(HEAD % ('OpenLines', 'The opening', 'opening.py') + '\n'.join(o) + '\n' + TAIL)
