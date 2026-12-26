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
inits([(67 + 4 * s + min(s, 1), f'(fullAt {s})', '(2 - rk k t.1 % 2)') for s in range(8)] + [(70 + 4 * s, f'(emptyAt {s})', 4) for s in range(8)])
inits([(122, 128, 32), (125, 160, 128), (127, 136, 32), (129, 168, 128), (131, 144, 32), (133, 176, 128), (135, 152, 32), (137, 184, 128), (153, 192, 32), (155, 200, 32)])
inits([(172, '(ansAt 0)', 1), (175, '(backAt 0)', 928), (177, '(ansAt 1)', 1), (179, '(backAt 1)', 928)])
inits([(196, '(tfullAt 0)', 1), (199, '(temptyAt 0)', 256), (201, '(tfullAt 1)', 1), (203, '(temptyAt 1)', 256), (205, '(tfullAt 2)', 1), (207, '(temptyAt 2)', 256), (209, '(tfullAt 3)', 1), (211, '(temptyAt 3)', 256)])
inits([(228, '(goAt 0)', 32), (230, '(askedAt 0)', 32), (232, '(goAt 1)', 32), (234, '(askedAt 1)', 32)])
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
    ov = {**ovA, 19: (Ind('¬wp t = 1', None if one is None else (not one, 'hw' if not one else '(not_not_intro hw)')), '(neInd (by omega))')}
    seg(f'open_a{l}{"" if one is None else one}', 0, 31, S0, None, hy, ov, l, qe=E1, pre=PA)
for l, th in ((0, None), (1, 0), (1, 1)):
    hy = f"" + ('' if th is None else f"(hw : {'¬' if not th else ''}wp t = 3)")
    ov = {31: (Ind('¬wp t = 3', None if th is None else (not th, 'hw' if not th else '(not_not_intro hw)')), '(neInd (by omega))')}
    seg(f'open_b{l}{"" if th is None else th}', 31, 42, {10: L(262144), 16: WP, 20: L(l), 31: L(1 - l)}, None, hy, ov, l, pre=PA)
ZS = [(42, 99, 0), (99, 138, 1), (138, 156, 3), (156, 180, 4), (180, 212, 5), (212, 235, 3)]
cmp_ = {0: 53, 1: 109, 2: 140, 3: 159, 4: 183, 5: 215}
class U(T):
    def step(s):
        e = CODE[s.pc].k == 'elect' and s.pc in (59, 114, 145, 164, 188, 220)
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
            ov[157] = (A('(ln t)'), '((a_low (k := 5) rfl (by decide)).trans rfl)')
            if n_ == 0:
                regs.update({20: L(l), 24: A(f'({RK} % 2)')})
                ov.update({43: (Ind('wp t = 2'), '(eqInd (by omega))'), 44: (Ind('wp t = 2') if l else L(0), 'and1Ind' if l else 'and0Ind'), 64: (A(f'({RK} % 2)'), '((a_low (k := 1) rfl (by decide)).trans rfl)'), 65: A(f'(2 - {RK} % 2)')})
            T0 = T; T = U
            seg(f'open_{"cdefgh"[n_]}{me}{"" if l is None else l}', p, q_, regs, None, hy, ov, l, lead='(fun _ => decide_eq_true hl)', qe=E1 if l is not None else 'q', pre=PA, end=q_)
            T = T0
D = '{ q with fl := decide (ln t = el t) }'
# the last barrier, the pair's hand-shake, by the lane first elected
for me in (0, 1):
    for l in (0, 1):
        ov = {235: (Ind('¬wp t = 0', (not me, 'hw' if not me else '(not_not_intro hw)')), '(neInd (by omega))'), 243: (Ind('wp t = 2'), '(eqInd (by omega))')}
        seg(f'open_i{me}{l}', 235, 245, {16: WP, 31: L(1 - l)}, None, f"(hw : {'¬' if not me else ''}wp t = 0)", ov, l, lead='nofun', acts={242: ('.init doneAt 32',)}, pre=PA)
# the masks, by the rank: the warp that loads (1) has its own
WJ = {0: 'wp t ≠ 2', 1: 'wp t = 2'}
for c in (0, 1):
    for R in range(4):
        x, y = R % 2, R // 2
        regs = {16: WP, 2: A('(cx k t.1)'), 3: A('(cx k t.1 % 2)'), 4: A('(cy k t.1 % 2)'), 1: A(RK), 23: A(RK), 24: A(f'({RK} % 2)'), 25: A(f'(mate {RK})'), 186: Ind('wp t = 2', (c == 1, 'hw')), 5: L(0)}
        ov = {248: (A(f'(8192 * ({RK} / 2))'), '((a_bit (k := 13) rfl (by decide)).trans (by omega))'), 250: (L(5 * 2 ** x), f'(by rw [hr]; rfl)'), 256: (L(0), '((a_gtu ..).trans (ind_zero (by omega)))'),
              257: (L(int(y != 0)), f"((a_ne ..).trans ({'ind_one' if y != 0 else 'ind_zero'} (by omega)))"), 261: (L(int(y != 1)), f"((a_ne ..).trans ({'ind_one' if y != 1 else 'ind_zero'} (by omega)))")}
        seg(f'open_j{c}{R}', 245, 269, regs, None, f"(hw : {WJ[c]}) (hr : rk k t.1 = {R}) (hx : cx k t.1 % 2 = {x}) (hy : cy k t.1 % 2 = {y})", ov, acts={245: ('.clu true',)}, cle=1, pre=PA)
X, Y = 'cx k t.1', 'cy k t.1'
for tn in (1, 0):
    dn = "(by simp only [down2, corner, ht, ite_true]; omega)" if tn else "(by simp only [down2, corner, ht, ite_false]; omega)"
    ac = dn.replace('down2', 'across2')
    ov = {326: (Ind('¬turned k', (not tn, 'ht' if not tn else '(not_not_intro ht)')), '((a_ne ..).trans (ind_congr (by simp [ho, ht])))'), 332: (A(f'({X} / 2)'), '(half (by omega))'), 336: (A(f'({Y} / 2)'), '(half (by omega))'), 333: (A(f'({X} / 2)'), '((a_shr_div (P := 1) (by decide)).trans (by omega))'), 337: (A(f'({Y} / 2)'), '((a_shr_div (P := 1) (by decide)).trans (by omega))'),
          339: (A(f'(ofInt 32 (({Y} / 2 : Nat) - ({X} / 2 : Nat) : Int))'), '(a_sub ..)'), 341: (A(f'(ofInt 32 (({X} / 2 : Nat) - ({Y} / 2 : Nat) : Int))'), '(a_sub ..)'), 340: (A('(down2 k t.1 (fun _ => 0) 0)'), f'((turnd rfl (by omega)).trans {dn})'), 342: (A('(across2 k t.1 (fun _ => 0) 0)'), f'((turnd rfl (by omega)).trans {ac})'),
          344: (Ind('¬wp t = 2'), '(neInd (by omega))')}
    pre = ['have htd := h.tid t; have hwp : wp t = t.2.val / 32 := rfl'] + [f"have ho : field k 1968 4 = {tn} := by rw [h.host.order]; simp [ht]", 'have hh := h.half', 'obtain ⟨gx, gy, hg, -, -, -, -, h5, h6⟩ := h.grid', 'have hpl := h.place t.1.isLt; have h7 := hpl.2.1; have h8 := hpl.2.2.1; rw [hg] at h7 h8; simp only at h7 h8']
    if not tn: pre += [f'have e1 : {X} = down2 k t.1 (fun _ => 0) 0 := {dn}', f'have e2 : {Y} = across2 k t.1 (fun _ => 0) 0 := {ac}']
    regs = {187: A(f'({X})'), 6: A(f'({Y})'), 7: L(0), 10: L(262144), 16: WP}
    w = seg(f'open_k{tn}', 269, 346, regs, None, f"(ht : {'' if tn else '¬'}turned k)", ov, acts={345: ('.clu false',)}, cl=1, cle=2, pre=pre) if tn else None
    if not tn:
        r = {q: v for q, v in {**{q: A(f'x{q}') for q in range(400) if q in LIVE[269]}, **regs}.items() if q in LIVE[269] - NEVER}
        w = T(269, r, over=ov, acts={345: ('.clu false',)}, open=True, flag=None, lead='nofun').start()
        while w.pc != 344: w.step()
        nr = {**w.r, 212: A('(down2 k t.1 (fun _ => 0) 0)'), 208: A('(across2 k t.1 (fun _ => 0) 0)')}; nr = {q: nr[q] for q in sorted(nr) if q in LIVE[344] - NEVER}
        w.out.append(f"  refine Go.sel (b' := {w.regs(nr)}) ⟨" + ''.join({212: 'congrArg some e1, ', 208: 'congrArg some e2, '}.get(q, 'rfl, ') for q in nr) + 'trivial⟩ ?_'); w.r = nr
        w.run(346); vs = [q for q in r if str(r[q]) == f'x{q}']
        out.append(w.theorem(f'open_k0', '{' + ' '.join(f'x{q}' for q in vs) + ' : Nat} (ht : ¬turned k)', V='0', cl=1, cle=2, pre=pre))
open(OUT + '/OpenLines.lean', 'w').write(HEAD % ('OpenBase', 'The opening, line by line', 'opening.py') + '\n'.join(out) + TAIL)

# ---- joined ----
I0 = ', '.join(f'({67 + 4 * s + min(s, 1)}, fullAt {s}, 2 - rk k c % 2), ({70 + 4 * s}, emptyAt {s}, 4)' for s in range(8))
def nice(d): return '[' + ', '.join(f'({a}, {v})' for a, v in d.items()) + ']'
o = []
R245 = regs_at(245, {1: A(RK), 2: A('(cx k t.1)'), 3: A('(cx k t.1 % 2)'), 4: A('(cy k t.1 % 2)'), 5: L(0), 6: A('(cy k t.1)'), 7: L(0), 8: A('k.grid.1'), 9: A('k.grid.2.1'), 10: L(262144), 11: A('(field k 4 4)'), 12: A('(field k 8 4)'), 13: A('(field k 12 4)'), 14: A('t.2.val'), 16: WP, 23: A(RK), 24: A(f'({RK} % 2)'), 25: A(f'(mate {RK})'),
     26: A('(field k 1280 8)'), 27: A('(field k 1288 4)'), 28: A('(field k 1296 8)'), 29: A('(field k 1304 4)'), 49: A('x'), 127: A('(ln t)'), 186: Ind('wp t = 2')})
o.append(f'theorem inits0_eq (k : KLaunch) (c : Nat) : inits0 k c = [{I0}] := rfl\n')
o.append(f'/-- The registers before the cluster\'s barrier; `x`: whether the thread is the loading warp\'s elected lane. -/\nabbrev oAt (k : KLaunch) (t : Thread k) (x : Nat) : Regs :=\n  {nice(R245)}\n')
SQ = BY['open_k1'].r; SQV = [str(v) for q, v in SQ.items() if str(v) == f'x{q}']
o.append('''/-- From the cluster's barrier on: the masks, by the rank, and the thread's own square. -/
theorem open_tail (h : Setup k d) {x : Nat} (hx : x = if wp t = 2 ∧ ln t = el t then 1 else 0) (cont : Go k d t a n 346 (m + 2) 2 q (regsOpen k t) F) :
    Go k d t a (n + 120) 245 m 0 q (oAt k t x) (⟨0, 0, 245, m, .clu true, false⟩ :: ⟨0, 0, 345, m + 1, .clu false, false⟩ :: F) := by
  have hrk := h.rk_lt t.1
  have hpl := (h.place t.1.isLt).2.2.2
  have square {''' + ' '.join(SQV) + ' : Nat} (hs : Keeps ' + nice(SQ) + ''' (regsOpen k t)) :=
    show Go k d t a (n + 40) 269 (m + 1) 1 q _ _ from
    dite (turned k) (fun ht => (open_k1 h ht (Go.sel hs cont)).mono (by omega)) (fun ht => (open_k0 h ht (Go.sel hs cont)).mono (by omega))
  subst hx
  obtain hr | hr | hr | hr : rk k t.1 = 0 ∨ rk k t.1 = 1 ∨ rk k t.1 = 2 ∨ rk k t.1 = 3 := by omega
''' + ''.join(f'''  · obtain hw | hw : wp t ≠ 2 ∨ wp t = 2 := by omega
''' + ''.join(f'''    · exact (open_j{c}{R} h hw hr (by omega) (by omega) (square (by simp [Keeps, regsOpen, hw, hr, List.lookup, mate, ind, M, N, K, Arr.addr]))).mono (by omega)
''' for c in (0, 1)) for R in range(4)))
for w in range(8):
    for l in (1, 0):
        o.append(f'''theorem open_w{w}{l} (h : Setup k d) (hw : wp t = {w}) (hl : {'' if l else '¬'}ln t = el t) (cont : Go k d t a n 346 (m0 {w}) 2 {{ fl := decide (ln t = el t) }} (regsOpen k t) F) :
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
        es += [f'⟨0, 0, 245, {dm}, .clu true, false⟩', f'⟨0, 0, 345, {dm + 1}, .clu false, false⟩']
        o.append(f"  have e : opening k t.1 {w} (ln t) (el t) = [" + ', '.join(es) + "] := by\n  " + (f"  simp only [opening, show (ln t = el t) = {'True' if l else 'False'} by simp [hl], and_{'true' if l else 'false'}, ite_{'true' if l else 'false'}]" if w == 0 else '') + ('\n    rw [inits0_eq]; simp only [setUp, List.map_cons, List.map_nil]\n    rfl' if w == 0 else '  rfl') + f'\n  rw [e]\n  exact Go.mono {term} (by omega)\n')
o.append('''/-- **The opening.** -/
theorem open_walk (h : Setup k d) : ∃ n0, ∀ (a : Nat → Nat) (n : Nat) (F : List Entry), (∀ f : Bool, Go k d t a n 346 (m0 (wp t)) 2 { fl := f } (regsOpen k t) F) →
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
x = T(346, {16: L(1), 23: A(RK), 283: L(1)}, over={667: (L(1), '((a_ne ..).trans (ind_one (by omega)))')}, acts={}).start()
while x.pc != 1781: x.step()
x.step(); o.append(x.theorem('idle1', '(hr : rk k t.1 ≠ 0)', tail=1, F='[]'))
o.append('''
theorem loop_none {f g : Nat} : loop (fun _ => ([] : List Entry)) f g = [] := by
  induction f generalizing g with
  | zero => rfl
  | succ f ih => rw [loop, ih]; rfl

/-- The asking warp of a cluster's other blocks exits. -/
theorem idle_walk (h : Setup k d) (hw : wp t = 1) (hr : rk k t.1 ≠ 0) : Role k d t := by
  intro V
  refine ⟨40, fun a _ f => ?_⟩
  rw [hw]
  simp only [before, visit, closing, show ¬(1 : Nat) = 0 by decide, show ¬(1 : Nat) = 2 by decide, show ¬(1 : Nat) = 3 by decide, show ¬4 ≤ (1 : Nat) by decide, hr, and_false, ite_false, loop_none, List.append_nil]
  exact (Go.sel (by simp [Keeps, regsOpen, hw, List.lookup]) (idle1 (m := m0 1) h hr)).mono (by omega)
''')
open(OUT + '/Opening.lean', 'w').write(HEAD % ('OpenLines', 'The opening', 'opening.py') + '\n'.join(o) + '\n' + TAIL)
