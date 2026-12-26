import Kernels.MegaMoe.Farewell
import Kernels.MegaMoe.EpiE

/-! # The scheduler's tickets

Warp 7 of a pair's first block draws a ticket by an atomic addition of its elected lane, at one of four lines, and all its lanes hear the ticket by a shuffle. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- The election before a draw, the atomic, the shuffle after it, the number that this sends, and the branch past the atomic. -/
def draws : List (Nat × Nat × Nat × Nat × Nat) := [(1281, 1287, 1289, 119968, 1285), (1303, 1309, 1310, 120224, 1307), (2584, 2590, 2592, 137376, 2588), (2606, 2612, 2613, 137632, 2610)]
def drawL : List Nat := [1287, 1309, 2590, 2612]
/-- The counter that a draw takes from, in bytes from the buffer's: 28 and 32 for the first matrix, 36 and 40 for the second; a pair's own queue first, then the other. -/
def ctr (c p : Nat) : Nat := (if p ≤ 1309 then 28 else 36) + 4 * ((c / 2 + if p = 1309 ∨ p = 2612 then 1 else 0) % 2)
theorem ctr_mem {c p : Nat} : ctr c p = 28 ∨ ctr c p = 32 ∨ ctr c p = 36 ∨ ctr c p = 40 := by
  unfold ctr; split <;> split <;> omega

def offH : Term := .binary (.and 64) (.unary (.cvt 64 32 false) (.binary (.shl 32) (.binary (.shr 32 false) (.unary .mov (.var 3)) (.lit 1)) (.lit 2))) (.lit 4)
def offO : Term := .binary (.xor 64) offH (.lit 4)
theorem off_num : ∀ c < 148, offH.eval (fun _ => c) = 4 * (c / 2 % 2) ∧ offO.eval (fun _ => c) = 4 * ((c / 2 + 1) % 2) := by decide +kernel
def ctrT (p : Nat) : Term := .disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (if p = 1309 ∨ p = 2612 then offO else offH)) (.lit (if p ≤ 1309 then 28 else 36))) 64 0
theorem draw_lines : ∀ p ∈ drawL, ∃ x a b, line p = (none, .atom (.strong (.relaxed, .relaxed) .gpu) (.sp .global) 4 (.alu (.add 32)) x a [b]) ∧ rd (bankAt p) a = some (ctrT p) ∧ rd (bankAt p) b = some (.lit 1) := by
  intro p hp
  simp only [drawL, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact ⟨963, .disp 935 64 0, .reg 969, by rfl, by decide +kernel, by decide +kernel⟩
  · exact ⟨980, .disp 940 64 0, .reg 986, by rfl, by decide +kernel, by decide +kernel⟩
  · exact ⟨1984, .disp 942 64 0, .reg 1990, by rfl, by decide +kernel, by decide +kernel⟩
  · exact ⟨2003, .disp 945 64 0, .reg 2009, by rfl, by decide +kernel, by decide +kernel⟩

theorem ctr_sum {B o c : Nat} (h : B + 371311872 ≤ 2 ^ 64) (ho : o ≤ 4) (hc : c ≤ 36) : ((((B + o) % 2 ^ 64 + c) % 2 ^ 64) + 0) % 2 ^ 64 = B + (c + o) := by omega

/-- What a draw does: it adds one to the counter and gives its number `x`. -/
abbrev addOne (k : KLaunch) (a x : Nat) : Ev Loc := .acc ⟨gl k a 4, .rmw (.strong (.relaxed, .relaxed) .gpu) (.atom (.alu (.add 32)) [1] 4) (some .ret) (.num x)⟩

namespace World
theorem cta_num {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) : W.ρ t i 3 = t.1.val := by
  obtain ⟨-, h1, h2⟩ := (W.way t).inv hi
  rw [h2 _ (by decide)]
  change ((env k d t).start.regs _).getD 0 = _; rw [W.set.initial t]; rfl

/-- **A ticket**: event `e` is thread `v`'s draw at line `p`, its record `i`, and read `x`. -/
structure Tix (W : World k d C) (v : Thread k) (i p : Nat) (e : W.E) (x : Nat) : Prop where
  ev : W.H.ev e = .own v (v, i) 0 (addOne k (bufA k + ctr v.1 p) x)
  pc : W.pc v i = p
  low : p ∈ drawL
  lt : i < (W.runs v).length
  past : W.Past v i

theorem draw_rec {v : Thread k} {i p : Nat} (hi : i < (W.runs v).length) (hp : W.Past v i) (hpc : W.pc v i = p) (hl : p ∈ drawL) :
    ∃ (u : Val) (q : Nat), (W.runs v)[i] = ⟨[[.acc ⟨gl k (bufA k + ctr v.1 p) 4, .rmw (.strong (.relaxed, .relaxed) .gpu) (.atom (.alu (.add 32)) [1] 4) (some .ret) u⟩]], []⟩ ∧ W.ρ v (i + 1) (ans p 0) = u.loaded 4 q := by
  obtain ⟨x, a, b, h1, h2, h3⟩ := draw_lines p hl
  have hr := List.getElem?_eq_getElem hi
  have N := W.nx hr
  have hln : line (W.st v i).pc = _ := (congrArg line hpc).trans h1
  have hbk : bankAt (W.st v i).pc = bankAt p := congrArg bankAt hpc
  have e1 := rd_ok N.win N.lt32 N.on.2 (a := a) (t := ctrT p) (by rw [hbk]; exact h2)
  have e2 := rd_ok N.win N.lt32 N.on.2 (a := b) (t := .lit 1) (by rw [hbk]; exact h3)
  have h118 : 118 ≤ p := by simp only [drawL, List.mem_cons, List.not_mem_nil, or_false] at hl; omega
  have hb := buf hi.le hp (by rw [hpc]; exact h118) N.lt
  obtain ⟨hB, h64, h16⟩ := buf_room W
  have ho : (if p = 1309 ∨ p = 2612 then offO else offH).eval (W.ρ v i) = 4 * ((v.1.val / 2 + if p = 1309 ∨ p = 2612 then 1 else 0) % 2) := by
    obtain ⟨o1, o2⟩ := off_num v.1.val (W.set.cta v)
    split
    · refine Eq.trans ?_ o2
      simp only [offO, offH, Term.eval, cta_num hi.le]
    · refine Eq.trans ?_ (o1.trans (by rw [Nat.add_zero]))
      simp only [offH, Term.eval, cta_num hi.le]
  have hv : (ctrT p).eval (W.ρ v i) = bufA k + ctr v.1 p := by
    unfold ctrT
    rw [show (0 : Int) = ((0 : Nat) : Int) from rfl]
    simp only [Term.eval, ofInt_add, op_add, hb]
    rw [ho]
    rw [ctr_sum h64 (by omega) (by split <;> omega)]; rfl
  rw [hv] at e1
  have hc4 : ctr v.1 p % 4 = 0 ∧ ctr v.1 p ≤ 40 := by rcases ctr_mem (c := v.1) (p := p) with h | h | h | h <;> rw [h] <;> decide
  have hby := W.set.glBytes v hB (a := bufA k + ctr v.1 p) (w := 4) (by omega) (by omega) (by decide) (by omega)
  have hva : Valid (env k d v) (W.st v i) (W.runs v)[i] (W.st v (i + 1)) := by
    refine g_valid hi (by rw [show line (W.pc v i) = _ from hln]; rfl) ?_
    rw [show line (W.pc v i) = _ from hln]
    intro y hy
    simp only [gtaps, List.mem_singleton] at hy
    subst hy
    exact ⟨_, e1, by omega, by omega, (by omega : (bufA k + ctr v.1 p) % 4 = 0), (by decide : 0 < 4)⟩
  obtain ⟨told, pick, h⟩ := N.step_of hln hva
  simp only [Instr.step, List.mapM_cons, List.mapM_nil] at h
  replace h := bind_iff.1 h; obtain ⟨v', g1, h⟩ := h
  rw [e1] at g1; cases g1
  replace h := bind_iff.1 h; obtain ⟨l, g2, h⟩ := h
  rw [hby] at g2; cases g2
  replace h := bind_iff.1 h; obtain ⟨xs, g3, h⟩ := h
  replace h := bind_iff.1 h; obtain ⟨_, -, h⟩ := h
  obtain ⟨h5, h6⟩ := Prod.mk.inj (Option.some.inj h)
  have hxs : xs = [1] := by
    rw [e2] at g3
    simpa [Term.eval] using g3.symm
  subst hxs
  refine ⟨told.own 0, pick.num 0, by rw [← h5]; rfl, ?_⟩
  have g := (W.way v).gave hi (k := 0) (r := x) (by rw [hln]; rfl) (by decide)
  rw [show (W.st v i).pc = p from hpc] at g
  rw [g, ← h6]
  simp [TState.adv, TState.set]

theorem ctr_low {c p : Nat} : ctr c p % 4 = 0 ∧ 28 ≤ ctr c p ∧ ctr c p ≤ 40 := by
  rcases ctr_mem (c := c) (p := p) with h | h | h | h <;> rw [h] <;> decide

/-- A place of a counter is at the buffer's head. -/
theorem ctr_head {c p : Nat} {l : Loc} (hl : l ∈ gl k (bufA k + ctr c p) 4) : Head k l := by
  obtain ⟨j, hj, h⟩ := mem_gl hl
  have := ctr_low (c := c) (p := p)
  exact ⟨ctr c p + j, by omega, by rw [← Nat.add_assoc]; exact h⟩

/-- Any event of a draw is its ticket. -/
theorem tix_ev {v : Thread k} {i j p : Nat} {e : W.E} {y : Ev Loc} (h : W.H.ev e = .own v (v, i) j y) (hpc : W.pc v i = p) (hl : p ∈ drawL) : ∃ x, W.Tix v i p e x := by
  obtain ⟨i', n, rc, h1, h2, h3⟩ := own_pos h
  obtain rfl : i = i' := (Prod.mk.inj h1).2
  obtain ⟨hi, h2⟩ := List.getElem?_eq_some_iff.1 h2
  have hp := past_of h
  obtain ⟨u, q, h4, -⟩ := draw_rec hi hp hpc hl
  rw [← h2, h4] at h3
  obtain rfl : j = 0 := by
    cases j with
    | zero => rfl
    | succ j => simp at h3
  obtain rfl : n = 0 := by
    cases n with
    | zero => rfl
    | succ n => simp at h3
  have h3 : _ = y := Option.some.inj h3
  subst h3
  obtain ⟨x, hx⟩ := head_read W (e := e) (by simp [Exec.Reads, Exec.acc?, h, Op.reads, Op.mapR]) fun l hl => by
    simp only [Exec.In, Exec.fp, h] at hl; exact ctr_head hl
  have hu : u = .num x := by simpa [Exec.rv, Exec.acc?, h, Op.rv?, Op.mapR] using hx
  exact ⟨x, by rw [h, hu], hpc, hl, hi, hp⟩

/-- **A draw that is done has its ticket**, and its lane the ticket's number. -/
theorem tix_of {v : Thread k} {i p : Nat} (hi : i < (W.runs v).length) (hp : W.Past v (i + 1)) (hpc : W.pc v i = p) (hl : p ∈ drawL) : ∃ e x, W.Tix v i p e x ∧ W.ρ v (i + 1) (ans p 0) = x % 2 ^ 32 := by
  obtain ⟨u, q, h4, h5⟩ := draw_rec hi (hp.mono (Nat.le_succ i)) hpc hl
  obtain ⟨e, hev⟩ := hp i (Nat.lt_succ_self i) ((own_of (List.getElem?_eq_getElem hi)).2 (by rw [h4]; rfl) : ownAt W.runs v i 0 0 = some (.acc ⟨gl k (bufA k + ctr v.1 p) 4, .rmw (.strong (.relaxed, .relaxed) .gpu) (.atom (.alu (.add 32)) [1] 4) (some .ret) u⟩))
  obtain ⟨x, hx⟩ := tix_ev hev hpc hl
  refine ⟨e, x, hx, ?_⟩
  have := hx.ev
  rw [hev] at this
  have hu : u = .num x := by injection this with _ _ _ h; injection h with h; injection h with _ h; injection h
  rw [h5, hu]; rfl

/-- What the text says of a draw. -/
structure DrawT (K p s v b : Nat) : Prop where
  sh : ∃ x q a e m, line s = (none, .shfl .idx x q a e (.imm 31) m) ∧ x ≠ q ∧ rd (bankAt s) a = some (.var v) ∧ rd (bankAt s) e = some (.unary .mov (.var (ans K 0)))
  pr : predT (p + 1) = [b, p] ∧ (cutOf (p + 1)).isSome ∧ (v, some (.var (ans p 0))) ∈ edge p (p + 1)
  br : ∃ r, line b = (some (r, true), .bra (p + 1)) ∧ look (bankAt b) r = some (.binary (.setp .eq 32 false) (.var (ans (K + 1) 0)) (.lit 0))
  hd : headOf s = p + 1 ∧ headOf b ≤ K ∧ K + 1 < b ∧ b < p ∧ p < s ∧ s < len ∧ 24 ≤ K ∧ ans s 8 ≤ v
  so : soleOk K p = true
  dm : domOk K [(K + 1, s + 1)] = true
  un : sharedVar (ans K 0) = true ∧ together 1270 = true
  no : (List.range (s - p)).all (fun j => !Nat.beq (p + j) 1270) = true
  on : onceOk 1270 [s] [(1264, 1271), (s + 1, 1367), (2580, 2731), (5923, 5924)] = true ∨ onceOk 1270 [s] [(1264, 1271), (s + 1, 2731), (5923, 5924)] = true
theorem draw_text : ∀ {K p s v b : Nat}, (K, p, s, v, b) ∈ draws → DrawT K p s v b := by
  intro K p s v b h
  simp only [draws, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨⟨971, 972, .reg 963, .reg 964, _, by rfl, by decide, by decide +kernel, by decide +kernel⟩, by decide +kernel, ⟨968, by decide +kernel⟩, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, .inl (by decide +kernel)⟩
  · exact ⟨⟨987, 988, .reg 980, .reg 981, _, by rfl, by decide, by decide +kernel, by decide +kernel⟩, by decide +kernel, ⟨985, by decide +kernel⟩, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, .inl (by decide +kernel)⟩
  · exact ⟨⟨1992, 1993, .reg 1984, .reg 1985, _, by rfl, by decide, by decide +kernel, by decide +kernel⟩, by decide +kernel, ⟨1989, by decide +kernel⟩, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, .inr (by decide +kernel)⟩
  · exact ⟨⟨2010, 2011, .reg 2003, .reg 2004, _, by rfl, by decide, by decide +kernel, by decide +kernel⟩, by decide +kernel, ⟨2008, by decide +kernel⟩, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, .inr (by decide +kernel)⟩

/-- Back to the last head, with the round. -/
theorem to_head (W : World k d C) {t : Thread k} {i p q : Nat} (hi : i ≤ (W.runs t).length) (hp : W.pc t i = p) (hl : p < len) (h1 : headOf p = q) (h2 : q ≤ p) (h3 : (List.range (p - q)).all (fun j => !Nat.beq (q + j) 1270) = true) :
    p - q ≤ i ∧ W.pc t (i - (p - q)) = q ∧ cnt (W.st t) 1270 (i - (p - q)) = cnt (W.st t) 1270 i ∧ ∀ v, 100000 ≤ v ∨ v < ans q 0 → W.ρ t i v = W.ρ t (i - (p - q)) v := by
  have T := W.way t
  obtain ⟨g1, g2⟩ := T.stretch hi hp hl
  rw [h1] at g1 g2
  refine ⟨g1, by have := g2 (p - q) le_rfl; rwa [show p - (p - q) = q by omega] at this, ?_, ?_⟩
  · refine (cnt_same (by omega) fun m h4 h5 => ?_).symm
    have := g2 (i - m) (by omega)
    rw [show i - (i - m) = m by omega] at this
    rw [this]
    have h6 := List.all_eq_true.1 h3 (p - (i - m) - q) (List.mem_range.2 (by omega))
    simp only [Bool.not_eq_true', beq_dec, decide_eq_false_iff_not] at h6
    rwa [show q + (p - (i - m) - q) = p - (i - m) by omega] at h6
  · rcases Nat.lt_or_eq_of_le h2 with h | h
    · exact (at_head W hi hp hl h1 h).2
    · subst h; intro v _; rw [Nat.sub_self, Nat.sub_zero]

/-- **What a lane hears of a draw**: the ticket of a lane of its warp, of the same round. -/
theorem heard_draw {K p s v b : Nat} (hx : (K, p, s, v, b) ∈ draws) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hpc : W.pc t i = s) :
    ∃ (w : Thread k) (i0 : Nat) (e : W.E) (x : Nat), W.Tix w i0 p e x ∧ w.1 = t.1 ∧ wp w = wp t ∧ cnt (W.st w) 1270 i0 = cnt (W.st t) 1270 i ∧ W.ρ t (i + 1) (ans s 0) = x % 2 ^ 32 ∧ ln w = W.ρ t i (ans K 0) ∧ (w = t → i0 + (s - p) = i) := by
  obtain ⟨⟨x, q, a, e', mm, l1, l2, l3, l4⟩, ⟨q1, q2, q3⟩, ⟨r, r1, r2⟩, ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩, so, dm, ⟨un, un'⟩, no, on⟩ := draw_text hx
  have hpl : p ∈ drawL := by simp only [draws, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx; simp only [drawL, List.mem_cons, List.not_mem_nil, or_false]; tauto
  have hpi := hp.mono (Nat.le_succ i)
  have T := W.way t
  have hE : W.ρ t i (ans K 0) < 32 := by
    obtain ⟨j, j1, j2, j3⟩ := T.since_dom dm hi.le (by rw [show (W.st t i).pc = s from hpc]; simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega) (T.pc_lt hi)
    obtain ⟨x1, c1, -, m1, -, s1, -, s3, -⟩ := sole_lines so
    have h15 := elect_led s1 s3 (show j < (W.runs t).length by omega) (hpi.mono j1) j2
    rw [T.hold_ans (K := K) (k := 0) (i := j + 1) (j := i) (by decide) (by omega) (by omega) hi.le fun m h7 h8 h9 => by
      have := j3 m (by omega) (by omega)
      rw [h9] at this; simp [within, Nat.blt_eq, Nat.ble_eq] at this]
    rw [show W.ρ t (j + 1) (ans K 0) = _ from h15]; exact W.led_lt t
  obtain ⟨n, ⟨w, i', w1, w2, w3, w4, w5, w6, w7, w8⟩, g5⟩ := shfl_idx hi hpi (hp i (Nat.lt_succ_self i)) (by rw [hpc]; exact l1) l2 (by rw [hpc]; exact l3) (by rw [hpc]; exact l4) (by simpa only [Term.eval, op_mov] using hE)
  simp only [Term.eval, op_mov] at w3 w8
  have hm : (line (W.pc t i)).2.mask.isSome := by rw [hpc, l1]; rfl
  obtain ⟨⟨hT, -⟩, -⟩ := (prem W).meet ⟨w1.symm, w2.symm⟩ hi w4 hpi w5 (W.clean hpi) (W.clean w5) hm (by rw [w7]; exact hm) trivial w6.symm
  have hEw : W.ρ w i' (ans K 0) = ln w := by rw [← hT.same _ un, w3]
  have hcnt := hT.cnt 1270 un'
  rw [hpc] at w7
  have T' := W.way w
  obtain ⟨b1, b2, b3, b4⟩ := to_head W w4.le w7 d6 d1 d5 (by
    refine List.all_eq_true.2 fun j hj => ?_
    have := List.all_eq_true.1 no (j + 1) (List.mem_range.2 (by have := List.mem_range.1 hj; omega))
    rwa [show p + (j + 1) = p + 1 + j by omega] at this)
  obtain ⟨m, hm0⟩ : ∃ m, i' - (s - (p + 1)) = m + 1 := by
    cases h : i' - (s - (p + 1)) with
    | zero => rw [h] at b2; have := T'.pc0.symm.trans b2; omega
    | succ m => exact ⟨m, rfl⟩
  rw [hm0] at b2 b3 b4
  have hml : m < (W.runs w).length := by omega
  have hmp : W.Past w (m + 1) := w5.mono (by omega)
  have hpr := came_from W hml b2 (by omega) q2
  rw [q1] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  have aK : ∀ j < 2, ans (K + j) 0 < ans (p + 1) 0 := fun j hj => by unfold ans; omega
  rcases hpr with h | h
  · exfalso
    obtain ⟨x1, c1, a1, m1, t0, s1, s2, s3, s4, s5⟩ := sole_lines so
    obtain ⟨f1, f2, f3, f4⟩ := T'.at_ (q := K) hml.le h (by omega) d2 (by omega)
    obtain ⟨f5, f6⟩ := mark (j := m - (b - K)) (by omega) f2 f4 (W.clean (hmp.mono (by omega))) s1 s2 s3 s4 s5
    have f7 := T'.still' (q := K + 1) hml.le h (by omega) (by omega) (by omega) (t := .var (ans K 0)) (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; omega)
    have f8 := T'.still' (q := K + 2) hml.le h (by omega) (by omega) (by omega) (t := .var (ans (K + 1) 0)) (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; omega)
    rw [show m - (b - (K + 1)) = m - (b - K) + 1 by omega] at f7
    rw [show m - (b - (K + 2)) = m - (b - K) + 1 + 1 by omega] at f8
    change W.ρ w m (ans K 0) = W.ρ w _ (ans K 0) at f7
    change W.ρ w m (ans (K + 1) 0) = W.ρ w _ (ans (K + 1) 0) at f8
    have f9 : W.ρ w (m + 1) (ans K 0) = W.ρ w m (ans K 0) := by
      refine T'.keep hml ?_ ?_
      · rw [show (W.st w m).pc = b from h]; unfold ans; omega
      · by_contra h0
        have := T'.owned (by simpa using h0) (by rw [show (W.st w (m + 1)).pc = p + 1 from b2]; omega)
        unfold ans at this; unfold len at d6; omega
    have hc := (took_br hml h r1 r2).1 (by rw [b2]; omega)
    rw [b4 (ans K 0) (.inr (aK 0 (by decide))), f9, f7, f5] at hEw
    simp only [Term.eval, op_eq] at hc
    rw [f8, f6, ite_eq_left hEw] at hc
    exact hc rfl
  · obtain ⟨e, x', t1, t2⟩ := tix_of hml hmp h hpl
    have h1 : cnt (W.st w) 1270 (m + 1) = cnt (W.st w) 1270 m := cnt_same (Nat.le_succ m) fun j j1 j2 => by
      obtain rfl : j = m := by omega
      rw [show (W.st w j).pc = p from h]
      have := List.all_eq_true.1 no 0 (List.mem_range.2 (by omega))
      simpa [beq_dec] using this
    refine ⟨w, m, e, x', t1, w1, w2, by rw [← h1, b3, hcnt], ?_, w3, fun hw => ?_⟩
    · have g6 := T.gave hi (k := 0) (r := x) (by rw [show line (W.st t i).pc = _ from (congrArg line hpc).trans l1]; rfl) (by decide)
      rw [show (W.st t i).pc = s from hpc, g5, Option.getD_some] at g6
      have g7 : W.ρ w (m + 1) v = W.ρ w (m + 1) (ans p 0) := by
        rw [T'.enters' hml h b2 rfl q3, ans_is W hml (by unfold ans; unfold len at d6; omega) (by rw [h]; exact ⟨le_rfl, by unfold ans; omega⟩), h, Nat.sub_self]
        simp only [Term.eval, bump]
        rw [ite_eq_left (by unfold ans; omega)]
        simp
      rw [g6, w8, b4 v (.inl (by simp only [draws, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hx; omega)), g7, t2, Nat.mod_mod]
    · subst hw
      have : i' = i := by
        rcases on with on | on <;> exact T.once_eq on w4 hi (by rw [show (W.st w i').pc = s from w7]; simp) (by rw [show (W.st w i).pc = s from hpc]; simp) hcnt.symm
      omega
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.heard_draw
