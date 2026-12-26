import Kernels.MegaMoe.Places3
import Kernels.MegaMoe.Parts

/-! # A lane's add to the word of its row's block -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

theorem pool_roles : ([573, 845, 627, 663].all fun p => (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt p).testBit (2 * w + r) || Nat.blt w 4) = true := by decide +kernel
/-- The block of rows of a place. -/
def quoP (v : Nat) : Term := .binary (.shr 32 false) (.binary (.mulHi 32 false) (.var v) (.lit 2290649225)) (.lit 7)
def restP (v : Nat) : Term := .binary (.add 32) (.binary (.sub 32) (.binary (.mulLo 32) (quoP v) (.lit 240)) (.var v)) (.lit 240)
def wordP (v : Nat) : Term := .binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) (.binary (.sub 32) (quoP v) (.binary (.mulLo 32) (.binary (.mulHi 32 false) (quoP v) (.lit 48806447)) (.lit 88))) (.lit 4))) (.lit 37632)
theorem add_heads : predT 573 = [569, 572] ∧ predT 845 = [841, 844] ∧ headOf 569 = 553 ∧ headOf 572 = 553 ∧ headOf 841 = 825 ∧ headOf 844 = 825 ∧ ((List.range len).all fun p => !ownBy p 107680 || Nat.beq p 573) = true ∧ ((List.range len).all fun p => !ownBy p 112544 || Nat.beq p 845) = true := by decide +kernel
theorem add_edges : (107680, some (Term.lit 1)) ∈ edge 569 573 ∧ (107680, some (restP 105125)) ∈ edge 572 573 ∧ (112544, some (Term.lit 1)) ∈ edge 841 845 ∧ (112544, some (restP 110241)) ∈ edge 844 845 := by decide +kernel
theorem add_tests : (line 419 = (some (308, true), .bra 575) ∧ look (bankAt 419) 308 = some (.binary (.setp .eq 32 false) (.var 105120) (.lit 0))) ∧ (line 557 = (some (424, true), .bra 574) ∧ look (bankAt 557) 424 = some (.binary (.setp .ne 32 false) (.unary .mov (.var 2)) (.lit 0))) ∧
    (line 829 = (some (631, true), .bra 846) ∧ look (bankAt 829) 631 = some (.binary (.setp .gt 32 false) (.unary .mov (.var 2)) (.lit 1))) ∧ (line 569 = (some (434, true), .bra 573) ∧ look (bankAt 569) 434 = some (.binary (.setp .eq 16 false) (.binary (.and 16) (.var 105123) (.lit 255)) (.lit 0))) ∧
    (line 841 = (some (641, true), .bra 845) ∧ look (bankAt 841) 641 = some (.binary (.setp .eq 16 false) (.binary (.and 16) (.var 110240) (.lit 255)) (.lit 0))) := by decide +kernel
theorem add_doms : domOk 419 [(420, 575)] = true := by decide +kernel
theorem line573 : line 573 = (none, .red (.strong (.relaxed, .release) .gpu) (.sp .global) 4 1 (.alu (.add 32)) (.disp 432 64 0) [.reg 435]) ∧ rd (bankAt 573) (.reg 435) = some (.var 107680) ∧ rd (bankAt 573) (.disp 432 64 0) = some (.disp (wordP 105125) 64 0) := by decide +kernel
theorem line845 : line 845 = (none, .red (.strong (.relaxed, .release) .gpu) (.sp .global) 4 1 (.alu (.add 32)) (.disp 639 64 0) [.reg 642]) ∧ rd (bankAt 845) (.reg 642) = some (.var 112544) ∧ rd (bankAt 845) (.disp 639 64 0) = some (.disp (wordP 110241) 64 0) := by decide +kernel

theorem quoP_eval {ρ : Valuation} {v p : Nat} (hv : ρ v = p) (h : p ≤ 21119) : (quoP v).eval ρ = p / 240 := by
  have hx : p < 2 ^ 32 := by omega
  have e1 := magic (M := 2290649225) (s := 39) (d := 240) (a := p) (by decide) (by decide) (by decide) (by decide) hx
  simp only [quoP, Term.eval, hv, op_hi, op_shr _ _ _ (show 7 ≤ 32 by decide) (show 7 < 2 ^ 32 by decide)]
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (show 2290649225 < 2 ^ 32 by decide), Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' hx (by decide))), Nat.div_div_eq_div_mul]; exact e1
theorem sub_add {x y c : Nat} (h : y ≤ x + c) : AluOp.apply (.add 32) [AluOp.apply (.sub 32) [x, y], c] = (x + c - y) % 2 ^ 32 := by
  have h1 : AluOp.apply (.sub 32) [x, y] = ofInt 32 ((x : Int) - y) := rfl
  rw [h1, op_add]; simp only [ofInt]; omega
theorem restP_eval {ρ : Valuation} {v p : Nat} (hv : ρ v = p) (h : p ≤ 21119) : (restP v).eval ρ = 240 - p % 240 := by
  simp only [restP, Term.eval]
  rw [quoP_eval hv h, hv, op_mul, sub_add (by omega)]; omega
theorem wordP_eval {ρ : Valuation} {v p b : Nat} (hv : ρ v = p) (h : p ≤ 21119) (hb : ρ 1036 = b) (hr : b + 371311872 ≤ 2 ^ 64) : (Term.disp (wordP v) 64 0).eval ρ = b + 37632 + 4 * (p / 240) := by
  have hq : p / 240 ≤ 87 := by omega
  rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
  simp only [wordP, Term.eval]
  rw [quoP_eval hv h, hb]
  generalize p / 240 = q at hq
  have e1 : AluOp.apply (.mulHi 32 false) [q, 48806447] = 0 := by
    rw [op_hi]; exact Nat.div_eq_of_lt (by omega)
  rw [e1, op_mul, op_sub _ _ _ (by omega), op_wide32, op_add, op_add]; omega

/-- What the add of a row at place `p` is: 1, or for its block's last (`f = 1`) what is missing to 240. -/
def addOf (p f : Nat) : Nat := if f = 1 then 240 - p % 240 else 1
theorem flag_num {f : Nat} (h : f ≤ 1) : AluOp.apply (.setp .eq 16 false) [AluOp.apply (.and 16) [f, 255], 0] = if f = 1 then 0 else 1 := by
  interval_cases f <;> decide
theorem Seat.flag {P p f : Nat} (h : Seat N P p f) : f ≤ 1 := by
  obtain ⟨e, -, -, -, -, h⟩ := h; rw [h]; split <;> decide
theorem Seat.low (hN : ∀ e < 16, N e ≤ 17280) (hB : sumTo N 32 ≤ 88) {P p f : Nat} (h : Seat N P p f) : p ≤ 21119 := by
  obtain ⟨e, h15, h1, h2, h3, -⟩ := h
  have hNe := hN e (by omega)
  have h4 := cum_succ N h15
  have h5 := sumTo_succ N h15
  have h6 := quo_blk (n := N e) (x := P - cum N e) (by omega) hNe
  obtain ⟨g1, g2, -⟩ := per_facts (n := N e) (by omega) hNe
  have h7 := Nat.mod_lt (P - cum N e) (show 0 < per (N e) by omega)
  have h8 := sumTo_mono N (show e + 1 ≤ 32 by omega)
  omega

namespace World
/-- The row that a lane at an add has the place of, and how often its warp's turn had come. -/
structure AddAt (W : World k d C) (N : Nat → Nat) (t : Thread k) (i R f a : Nat) : Prop where
  w : wp t < 4
  l : ln t ≤ 1
  z : W.pc t i = 573 → ln t = 0
  two : cnt (W.st t) 395 (i + 1) % 2 = 0
  turn : R + 1184 = 4 * t.1.val + wp t + 592 * (cnt (W.st t) 395 (i + 1) + ln t)
  seat : Seat N R (place W t i) f
  add : a = addOf (place W t i) f

theorem add_at (TN : Lanes W N) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 573 ∨ W.pc t i = 845) : ∃ R f, AddAt W N t i R f (if W.pc t i = 573 then W.ρ t i 107680 else W.ρ t i 112544) := by
  have T := W.way t
  have hw : wp t < 4 := by
    have h1 := role hi hp (by omega)
    have h2 := List.all_eq_true.1 (List.all_eq_true.1 (List.all_eq_true.1 pool_roles (W.pc t i) (by rcases hpc with h | h <;> rw [h] <;> simp)) (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
    rw [h1] at h2; simpa [blt_dec] using h2
  have S := turns TN i hi hp
  have hon : 0 < cnt (W.st t) 395 (i + 1) := by
    have := T.dom seat_doms.2.1 hi.le (show within _ (W.pc t i) = true by rcases hpc with h | h <;> rw [h] <;> decide) (T.pc_lt hi); rw [cnt_on]; omega
  obtain ⟨p1, p2, p3⟩ := S.p hon
  obtain ⟨m, rfl⟩ : ∃ m, i = m + 1 := by
    cases i with
    | zero => have := T.pc0; change W.pc t 0 = 0 at this; omega
    | succ m => exact ⟨m, rfl⟩
  have hm : m < (W.runs t).length := by omega
  have h32 := ln_lt t
  have hln : W.ρ t m 2 = ln t := ln_num hm.le
  obtain ⟨a1, a2, a3, a4, a5, a6, -⟩ := add_heads
  obtain ⟨t1, t2, t3, t4, t5⟩ := add_tests
  rcases hpc with h | h
  · have hpr := came_from W hm h (by decide) (by decide +kernel)
    rw [a1] at hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    -- it is lane 0, and holds a row
    have h0 : ln t = 0 := by
      have hb := T.passed1 (i := m) (p := W.pc t m) (q := 557) (r := 424) (u := 574) hm.le rfl (T.pc_lt hm) (by rcases hpr with h | h <;> rw [h] <;> decide +kernel) (by omega) t2.1 t2.2 (by rcases hpr with h | h <;> rw [h] <;> decide)
      simp only [Term.eval, op_ne, op_mov, hln] at hb
      by_contra hc; rw [ite_eq_left (by omega)] at hb; cases hb
    have h1 : W.ρ t (m + 1) 105120 = 1 := by
      obtain ⟨m0, g1, g2, g3⟩ := T.since_dom add_doms hi.le (show within _ (W.pc t (m + 1)) = true by rw [h]; decide) (T.pc_lt hi)
      have g2 : W.pc t m0 = 419 := g2
      have g4 := g3 (m0 + 1) (by omega) (by omega)
      have hb := (took_br (by omega) g2 t1.1 t1.2).2 (fun h5 => by rw [show (W.st t (m0 + 1)).pc = 575 from h5] at g4; revert g4; decide)
      have k2 : W.ρ t (m + 1) 105120 = W.ρ t m0 105120 := T.hold (H := 395) (fun q hq ho => by
        have := List.all_eq_true.1 (List.all_eq_true.1 turn_heads.1 105120 (by simp)) q (List.mem_range.2 hq); rw [ho] at this; simpa using this) (by decide) g1.le hi.le fun q h1 h2 h3 => by
        have := g3 q h1 h2; rw [h3] at this; revert this; decide
      simp only [Term.eval, op_eq, ← k2] at hb
      by_contra hc
      rw [ite_eq_left (by omega)] at hb; cases hb
    have hs := S.s hon h1 h0
    have hf := hs.flag
    have hlow := hs.low TN.each (sum_blk TN.small)
    refine ⟨_, _, hw, by omega, fun _ => h0, by omega, ?_, by rw [place, ite_eq_left h]; exact hs, ?_⟩
    · omega
    · rw [ite_eq_left h, place, ite_eq_left h]
      have k3 : ∀ v ∈ [105120, 105123, 105125], W.ρ t (m + 1) v = W.ρ t m v := fun v hv => stays W hm (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; omega) (List.all_eq_true.1 turn_heads.1 v hv) (by rw [h]; decide)
      rw [k3 105123 (by simp)] at hf ⊢
      rw [k3 105125 (by simp)] at hlow ⊢
      rcases hpr with h' | h'
      · have e1 : W.ρ t (m + 1) 107680 = 1 := edge_far W hm h' h rfl add_edges.1 rfl
        have hb := (took_br hm h' t4.1 t4.2).1 (by rw [h]; decide)
        simp only [Term.eval, flag_num hf] at hb
        rw [e1, addOf, ite_eq_right fun h => hb (by rw [ite_eq_left h])]
      · have e1 := edge_far W hm h' h rfl add_edges.2.1 (by decide)
        have hb := T.passed1 (i := m) (p := 572) (q := 569) (r := 434) (u := 573) hm.le h' (by decide) (by rw [a4]; decide) (by decide) t4.1 t4.2 (by decide)
        simp only [Term.eval, flag_num hf] at hb
        rw [e1, restP_eval rfl hlow, addOf, ite_eq_left]
        by_contra hc; rw [ite_eq_right hc] at hb; cases hb
  · have hpr := came_from W hm h (by decide) (by decide +kernel)
    rw [a2] at hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    have h0 : ln t ≤ 1 := by
      have hb := T.passed1 (i := m) (p := W.pc t m) (q := 829) (r := 631) (u := 846) hm.le rfl (T.pc_lt hm) (by rcases hpr with h | h <;> rw [h] <;> decide +kernel) (by omega) t3.1 t3.2 (by rcases hpr with h | h <;> rw [h] <;> decide)
      simp only [Term.eval, op_gt, op_mov, hln] at hb
      by_contra hc; rw [ite_eq_left (by omega)] at hb; cases hb
    have h1 : W.ρ t (m + 1) 105120 = 1 := by
      obtain ⟨m0, g1, g2, g3⟩ := T.since_dom turn_doms.1 hi.le (show within _ (W.pc t (m + 1)) = true by rw [h]; decide) (T.pc_lt hi)
      have g2 : W.pc t m0 = 681 := g2
      have g4 := g3 (m0 + 1) (by omega) (by omega)
      have hb := (took_br (by omega) g2 turn_tests.1.1 turn_tests.1.2).2 (fun h5 => by rw [show (W.st t (m0 + 1)).pc = 849 from h5] at g4; revert g4; decide)
      have k2 : W.ρ t (m + 1) 105120 = W.ρ t m0 105120 := T.hold (H := 395) (fun q hq ho => by
        have := List.all_eq_true.1 (List.all_eq_true.1 turn_heads.1 105120 (by simp)) q (List.mem_range.2 hq); rw [ho] at this; simpa using this) (by decide) g1.le hi.le fun q h1 h2 h3 => by
        have := g3 q h1 h2; rw [h3] at this; revert this; decide
      simp only [Term.eval, op_ne, ← k2] at hb
      by_contra hc
      rw [ite_eq_left (by omega)] at hb; cases hb
    obtain ⟨r1, r2⟩ := S.r (by omega)
    have hs : Seat N (W.ρ t (m + 1) 105121 - 592 + 592 * ln t) (W.ρ t (m + 1) 110241) (W.ρ t (m + 1) 110240) := by
      rcases (show ln t = 0 ∨ ln t = 1 by omega) with h2 | h2
      · rw [h2]; exact r2 h1 h2
      · rw [h2, show W.ρ t (m + 1) 105121 - 592 + 592 * 1 = W.ρ t (m + 1) 105121 by omega]; exact r1 (by omega)
    have hf := hs.flag
    have hlow := hs.low TN.each (sum_blk TN.small)
    have n573 : W.pc t (m + 1) ≠ 573 := by omega
    refine ⟨_, _, hw, h0, fun h => absurd h n573, by omega, ?_, by rw [place, ite_eq_right n573]; exact hs, ?_⟩
    · omega
    · rw [ite_eq_right n573, place, ite_eq_right n573]
      have k3 : ∀ v ∈ [110240, 110241], W.ρ t (m + 1) v = W.ρ t m v := fun v hv => stays W hm (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; omega) (List.all_eq_true.1 turn_heads.2 v hv) (by rw [h]; decide)
      rw [k3 110240 (by simp)] at hf ⊢
      rw [k3 110241 (by simp)] at hlow ⊢
      rcases hpr with h' | h'
      · have e1 : W.ρ t (m + 1) 112544 = 1 := edge_far W hm h' h rfl add_edges.2.2.1 rfl
        have hb := (took_br hm h' t5.1 t5.2).1 (by rw [h]; decide)
        simp only [Term.eval, flag_num hf] at hb
        rw [e1, addOf, ite_eq_right fun h => hb (by rw [ite_eq_left h])]
      · have e1 := edge_far W hm h' h rfl add_edges.2.2.2 (by decide)
        have hb := T.passed1 (i := m) (p := 844) (q := 841) (r := 641) (u := 845) hm.le h' (by decide) (by rw [a6]; decide) (by decide) t5.1 t5.2 (by decide)
        simp only [Term.eval, flag_num hf] at hb
        rw [e1, restP_eval rfl hlow, addOf, ite_eq_left]
        by_contra hc; rw [ite_eq_right hc] at hb; cases hb

/-- A red of one word. -/
theorem one_red (W : World k d C) {t : Thread k} {i : Nat} {rc : Rec} (hr : (W.runs t)[i]? = some rc) (hv : Valid (env k d t) (W.st t i) rc (W.st t (i + 1))) {sm : Strength (Rd × Wr)} {o : AtomOp} {a x : Src Nat} (hl : line (W.pc t i) = (none, .red sm (.sp .global) 4 1 o a [x])) {v y : Nat} (ha : (W.st t i).val (env k d t) a = some v) (hx : (W.st t i).val (env k d t) x = some y)
    (g1 : bufA k ≤ v) (g2 : v + 4 ≤ bufA k + 371311872) (g3 : v % 4 = 0) : ∃ u, rc.own = [[.acc ⟨gl k v 4, .rmw sm (.atom o [y % 2 ^ 32] 4) none u⟩]] ∧ rc.unit = [] := by
  have N := W.nx hr
  obtain ⟨told, pick, h⟩ := N.step_of hl hv
  have hb : (env k d t).bytes (.sp .global) 4 4 v = some (gl k v 4) := W.set.glBytes t (buf_room W).1 g1 (by omega) (by decide) g3
  simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨v', h1, ls, h2, ys, hys, _, -, rfl, -⟩ := h
  rw [ha] at h1; cases h1
  simp only [List.mapM_cons, List.mapM_nil, hx, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hys
  subst hys
  have h10 := (W.set.gl_get (buf_room W).1 g1 g2).1
  have : ls = [gl k v 4] := by
    simp only [Env.elems, List.range_one, List.mapM_cons, List.mapM_nil, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h2
    obtain ⟨_, -, l', h9, _, rfl, rfl⟩ := h2
    simp only [Nat.zero_mul, Nat.add_zero, W.set.global] at h9
    rw [Option.some.inj (h9.symm.trans h10)]
  subst this
  exact ⟨told.own 0, by simp [bits], rfl⟩

/-- The word of a block of rows. -/
abbrev rowsW (k : KLaunch) (b : Nat) : List Loc := gl k (bufA k + 37632 + 4 * b) 4

/-- **What a lane's add does.** -/
theorem add_ev (TN : Lanes W N) {t : Thread k} {i j : Nat} {e : W.E} {b : Access Loc Empty .thread} (he : W.H.ev e = .own t (t, i) j (.acc b)) (hpc : W.pc t i = 573 ∨ W.pc t i = 845) :
    ∃ R f u, AddAt W N t i R f (addOf (place W t i) f) ∧ j = 0 ∧ b = ⟨rowsW k (place W t i / 240), .rmw (.strong (.relaxed, .release) .gpu) (.atom (.alu (.add 32)) [addOf (place W t i) f] 4) none u⟩ ∧ ∃ rc y, (W.runs t)[i]? = some rc ∧ rc.own[0]? = some [y] := by
  obtain ⟨i', n, rc, h1, hr, hm⟩ := own_pos he
  cases h1
  have hi := (List.getElem?_eq_some_iff.1 hr).1
  have hp := past_of he
  have hv := valid_of_ev he (by simp) hr
  obtain ⟨R, f, A⟩ := add_at TN hi hp hpc
  have hlow := A.seat.low TN.each (sum_blk TN.small)
  have hq : place W t i / 240 ≤ 87 := by omega
  obtain ⟨-, h64, h16⟩ := buf_room W
  have hb := buf hi.le hp (by omega) (by rcases hpc with h | h <;> rw [h] <;> decide)
  have Nx := W.nx hr
  have ha : addOf (place W t i) f % 2 ^ 32 = addOf (place W t i) f := Nat.mod_eq_of_lt (by unfold addOf; split <;> omega)
  have key : ∃ u, rc.own = [[.acc ⟨rowsW k (place W t i / 240), .rmw (.strong (.relaxed, .release) .gpu) (.atom (.alu (.add 32)) [addOf (place W t i) f % 2 ^ 32] 4) none u⟩]] ∧ rc.unit = [] := by
    rcases hpc with h | h
    · have hpl : W.ρ t i 105125 = place W t i := by rw [place, ite_eq_left h]
      have v1 := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .disp 432 64 0) (by rw [show (W.st t i).pc = 573 from h]; exact line573.2.2)
      have v2 := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .reg 435) (by rw [show (W.st t i).pc = 573 from h]; exact line573.2.1)
      rw [wordP_eval hpl hlow hb h64] at v1
      have := A.add; rw [ite_eq_left h] at this
      rw [Term.eval, this] at v2
      exact one_red W hr hv ((congrArg line h).trans line573.1) v1 v2 (by omega) (by omega) (by omega)
    · have h' : W.pc t i ≠ 573 := by omega
      have hpl : W.ρ t i 110241 = place W t i := by rw [place, ite_eq_right h']
      have v1 := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .disp 639 64 0) (by rw [show (W.st t i).pc = 845 from h]; exact line845.2.2)
      have v2 := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .reg 642) (by rw [show (W.st t i).pc = 845 from h]; exact line845.2.1)
      rw [wordP_eval hpl hlow hb h64] at v1
      have := A.add; rw [ite_eq_right h'] at this
      rw [Term.eval, this] at v2
      exact one_red W hr hv ((congrArg line h).trans line845.1) v1 v2 (by omega) (by omega) (by omega)
  obtain ⟨u, k1, -⟩ := key
  rw [ha] at k1
  have k2 : ∃ rc y, (W.runs t)[i]? = some rc ∧ rc.own[0]? = some [y] := ⟨rc, _, hr, by rw [k1]; rfl⟩
  rw [k1] at hm
  refine ⟨R, f, u, ⟨A.w, A.l, A.z, A.two, A.turn, A.seat, rfl⟩, ?_⟩
  match j, n, hm with
  | 0, 0, hm => exact ⟨rfl, by simpa using hm.symm, k2⟩
  | 0, n + 1, hm => simp at hm
  | j + 1, n, hm => simp at hm

/-- What follows an add before the next turn. -/
def addS : List (Nat × Nat) := [(395, 396), (574, 616), (846, 1170), (5923, 5924)]
theorem addF : onceOk 395 [573, 845] addS = true := by decide +kernel
/-- **From the lines `F` to a line that does not follow them but by line `K`.** -/
theorem _root_.Lachesis.MegaMoe.Way.leaves {e : Env Nat Loc} {rs : List Rec} {z : State} {st : Nat → State} {ρ : Nat → Valuation} (T : Way e rs z st ρ) {K : Nat} {F : List Nat} {S : List (Nat × Nat)} (ok : onceOk K F S = true) {i j : Nat} (hij : i < j) (hj : j < rs.length) (hp : (st i).pc ∈ F) (hq : within S (st j).pc = false) : cnt st K i < cnt st K j := by
  unfold onceOk at ok
  rw [Bool.and_eq_true] at ok
  have hF : ∀ q ∈ Warp.succs (st i).pc (line (st i).pc).1 (line (st i).pc).2, within S q = true := by
    have := List.all_eq_true.1 ok.1 _ hp
    simp only [Bool.and_eq_true] at this
    exact List.all_eq_true.1 this.2
  have hS : ∀ p, within S p = true → p ≠ K → ∀ q ∈ Warp.succs p (line p).1 (line p).2, within S q = true := fun p h hne => by
    obtain ⟨⟨a, b⟩, h1, h2⟩ := List.any_eq_true.1 h
    simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h2
    have := List.all_eq_true.1 (List.all_eq_true.1 ok.2 _ h1) (p - a) (List.mem_range.2 (by omega))
    rw [show a + (p - a) = p by omega, Bool.or_eq_true, beq_dec, decide_eq_true_eq] at this
    exact List.all_eq_true.1 (this.resolve_left hne)
  have key : ∀ n, i + 1 + n ≤ j → within S (st (i + 1 + n)).pc = true ∨ cnt st K i < cnt st K (i + 1 + n) := by
    intro n
    induction n with
    | zero =>
      intro hn
      rcases T.goes (i := i) (by omega) with h | ⟨h, -⟩
      · exact (T.goes_len (i := i + 1) (by omega) h).elim
      · exact .inl (hF _ h)
    | succ n ih =>
      intro hn
      rcases ih (by omega) with h | h
      · by_cases hK : (st (i + 1 + n)).pc = K
        · right
          have h1 := T.cnt_mono (K := K) (show i ≤ i + 1 + n by omega)
          change _ < cnt st K (i + 1 + n + 1)
          simp only [cnt]; rw [ite_eq_left hK]; omega
        · rcases T.goes (i := i + 1 + n) (by omega) with h2 | ⟨h2, -⟩
          · exact (T.goes_len (i := i + 1 + n + 1) (by omega) h2).elim
          · exact .inl (hS _ h hK _ h2)
      · exact .inr (h.trans_le (T.cnt_mono (by omega)))
  have h1 := key (j - (i + 1)) (by omega)
  rw [show i + 1 + (j - (i + 1)) = j by omega] at h1
  exact h1.resolve_left fun h => by rw [hq] at h; cases h

theorem _root_.Lachesis.MegaMoe.div240 {q r : Nat} (h : r < 240) : (240 * q + r) / 240 = q ∧ (240 * q + r) % 240 = r := by omega
theorem _root_.Lachesis.MegaMoe.turn_eq {R c w l T c' w' l' T' : Nat} (h1 : R + 1184 = 4 * c + w + 592 * (T + l)) (h2 : R + 1184 = 4 * c' + w' + 592 * (T' + l')) (h3 : T % 2 = 0) (h4 : T' % 2 = 0) (h5 : w < 4) (h6 : w' < 4) (h7 : l ≤ 1) (h8 : l' ≤ 1) (h9 : c < 148) (h10 : c' < 148) : c = c' ∧ w = w' ∧ l = l' ∧ T = T' := by
  have k0 : T + l = T' + l' := by omega
  exact ⟨by omega, by omega, by omega, by omega⟩
theorem _root_.Lachesis.MegaMoe.Seat.exp {P Q p f g : Nat} (hN : ∀ e < 16, N e ≤ 17280) (h : Seat N P p f) (h' : Seat N Q p g) : P = Q ∧ f = g := by
  obtain ⟨e, h15, h1, h2, h3, h4⟩ := h
  obtain ⟨e', h15', h1', h2', h3', h4'⟩ := h'
  have hNe := hN e (by omega); have hNe' := hN e' (by omega)
  have a1 := cum_succ N h15; have a1' := cum_succ N h15'
  have a2 := sumTo_succ N h15; have a2' := sumTo_succ N h15'
  have a3 := quo_blk (n := N e) (x := P - cum N e) (by omega) hNe
  have a3' := quo_blk (n := N e') (x := Q - cum N e') (by omega) hNe'
  obtain ⟨g1, g2, -⟩ := per_facts (n := N e) (by omega) hNe
  obtain ⟨g1', g2', -⟩ := per_facts (n := N e') (by omega) hNe'
  have a4 := Nat.mod_lt (P - cum N e) (show 0 < per (N e) by omega)
  have a4' := Nat.mod_lt (Q - cum N e') (show 0 < per (N e') by omega)
  have a5 := Nat.div_add_mod (P - cum N e) (per (N e))
  have a5' := Nat.div_add_mod (Q - cum N e') (per (N e'))
  obtain ⟨b1, b2⟩ := div240 (q := sumTo N e + (P - cum N e) / per (N e)) (a4.trans_le g2)
  obtain ⟨b1', b2'⟩ := div240 (q := sumTo N e' + (Q - cum N e') / per (N e')) (a4'.trans_le g2')
  rw [← h3] at b1 b2; rw [← h3'] at b1' b2'
  have c1 := b1.symm.trans b1'; have c2 := b2.symm.trans b2'
  clear h3 h3' b1 b2 b1' b2' a4 a4'
  have he : e = e' := sum_one (N := N) (b := sumTo N e + (P - cum N e) / per (N e)) (Nat.le_add_right _ _) (by rw [a2]; exact Nat.add_lt_add_left a3 _) (by rw [c1]; exact Nat.le_add_right _ _) (by rw [c1, a2']; exact Nat.add_lt_add_left a3' _)
  subst he
  have a6 : (P - cum N e) / per (N e) = (Q - cum N e) / per (N e) ∧ (P - cum N e) % per (N e) = (Q - cum N e) % per (N e) := ⟨Nat.add_left_cancel c1, c2⟩
  have a7 : P = Q := by rw [a6.1, a6.2] at a5; omega
  subst a7
  exact ⟨rfl, h4.trans h4'.symm⟩

theorem add_eq {t u : Thread k} {i j R f g a b : Nat} (hN : ∀ e < 16, N e ≤ 17280) (A : AddAt W N t i R f a) (B : AddAt W N u j R g b) : t = u ∧ cnt (W.st t) 395 (i + 1) = cnt (W.st u) 395 (j + 1) := by
  obtain ⟨h1, h2, h3, h4⟩ := turn_eq A.turn B.turn A.two B.two A.w B.w A.l B.l (W.set.cta t) (W.set.cta u)
  refine ⟨Prod.ext (Fin.ext h1) (Fin.ext ?_), h4⟩
  have h11 := Nat.div_add_mod t.2.val 32; have h12 := Nat.div_add_mod u.2.val 32
  change t.2.val / 32 = u.2.val / 32 at h2
  change t.2.val % 32 = u.2.val % 32 at h3
  rw [h2, h3] at h11; omega

/-- **No place is filled twice.** -/
theorem place_once' (TN : Lanes W N) {t u : Thread k} {i j : Nat} (hi : i < (W.runs t).length) (hj : j < (W.runs u).length) (hp : W.Past t i) (hq : W.Past u j) (h1 : W.pc t i = 573 ∨ W.pc t i = 845) (h2 : W.pc u j = 573 ∨ W.pc u j = 845) (h : place W t i = place W u j) : t = u ∧ i = j := by
  obtain ⟨R, f, A⟩ := add_at TN hi hp h1
  obtain ⟨R', g, B⟩ := add_at TN hj hq h2
  obtain ⟨rfl, -⟩ := A.seat.exp TN.each (h ▸ B.seat)
  obtain ⟨rfl, h3⟩ := add_eq TN.each A B
  refine ⟨rfl, (W.way t).once_eq addF hi hj (by rcases h1 with h | h <;> rw [show (W.st t i).pc = _ from h] <;> simp) (by rcases h2 with h | h <;> rw [show (W.st t j).pc = _ from h] <;> simp) ?_⟩
  rwa [cnt_on, cnt_on, ite_eq_right (by change W.pc t i ≠ 395; omega), ite_eq_right (by change W.pc t j ≠ 395; omega)] at h3
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.place_once'
