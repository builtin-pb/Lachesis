import Kernels.MegaMoe.Pull3

/-! # Where a lane stands among the experts, exactly

`Scan` bounds a lane's numbers on its way through the experts; here they are what they should be: the rows and the blocks of the experts before the one it stands at. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

/-- Expert `e`, where its rows end and start among all rows, and the blocks of rows before it; or none yet. -/
def AtE (N : Nat → Nat) (e en st bl : Nat) : Prop := e = 4294967295 ∧ en = 0 ∧ st = 0 ∧ bl = 0 ∨ e ≤ 15 ∧ en = cum N (e + 1) ∧ st = cum N e ∧ bl = sumTo N e

theorem seat_heads : ((List.range len).all fun p => !ownBy p 105133 || Nat.beq p 395) = true ∧ ((List.range len).all fun p => !ownBy p 105129 || Nat.beq p 395) = true ∧ ((List.range len).all fun p => !ownBy p 105635 || Nat.beq p 416) = true ∧
    ([105376, 105377, 105378, 105379].all fun v => (List.range len).all fun p => !ownBy p v || Nat.beq p 399) = true ∧ ((List.range len).all fun p => !ownBy p 109728 || Nat.beq p 630) = true := by decide +kernel
/-- The blocks of what an expert's rows are. -/
def blkE : Term := .binary (.shr 32 false) (.binary (.mulHi 32 false) (.binary (.add 32) (.binary (.sub 32) (.unary .mov (.var 105377)) (.var 105378)) (.lit 239)) (.lit 2290649225)) (.lit 7)
theorem seat1 : (105133, some (Term.lit 0)) ∈ edge 394 395 ∧ (105133, some (Term.var 105635)) ∈ edge 851 395 ∧ (105129, some (Term.var 109728)) ∈ edge 851 395 ∧ (105378, some (Term.var 105132)) ∈ edge 398 399 ∧ (105379, some (Term.var 105133)) ∈ edge 398 399 ∧
    (105378, some (Term.unary .mov (.unary .mov (.var 105377)))) ∈ edge 415 399 ∧ (105379, some (Term.binary (.add 32) blkE (.var 105379))) ∈ edge 415 399 := by decide +kernel
theorem seat2 : (105635, some (Term.var 105133)) ∈ edge 396 416 ∧ (105635, some (Term.binary (.add 32) blkE (.var 105379))) ∈ edge 415 416 := by decide +kernel
theorem seat3 : (109728, some (Term.var 105129)) ∈ edge 617 630 ∧ (109728, some (Term.var 5068)) ∈ edge 629 630 := by decide +kernel
theorem seat_doms : domOk 355 [(356, 852), (5924, 5929)] = true ∧ domOk 395 [(396, 578), (616, 852), (5924, 5929)] = true ∧ domOk 399 [(400, 416)] = true ∧ domOk 416 [(417, 575), (616, 852), (5924, 5929)] = true := by decide +kernel
def mostE : Term := .ternary .selp (.lit 1) (.binary (.shr 32 false) (.binary (.mulHi 32 false) (.binary (.add 32) (.var 104864) (.lit 239)) (.lit 2290649225)) (.lit 7)) (.binary (.setp .lt 32 false) (.binary (.add 32) (.var 104864) (.lit 239)) (.lit 240))
theorem line355 : line 355 = (none, .alu (.div 32 false) 257 [.reg 256, .reg 254]) ∧ rd (bankAt 355) (.reg 256) = some (.binary (.add 32) (.binary (.add 32) (.var 104864) mostE) (.lit 4294967295)) ∧ rd (bankAt 355) (.reg 254) = some mostE := by decide +kernel
theorem line621 : line 621 = (none, .shfl .idx 292 461 (.reg 460) (.reg 294) (.imm 31) (.imm 4294967295)) ∧ rd (bankAt 621) (.reg 460) = some (.ternary .selp (.binary (.and 32) (.binary (.max 32 false) (.binary (.add 32) (.var 2940) (.lit 15)) (.lit 16)) (.lit 4294967280)) (.lit 0) (.binary (.setp .eq 32 false) (.var 105632) (.unary .mov (.var 2)))) ∧ rd (bankAt 621) (.reg 294) = some (.var 105632) := by decide +kernel

theorem mostE_eval (ρ : Valuation) {n : Nat} (h : ρ 104864 = n) (hn : n ≤ 17280) : mostE.eval ρ = most n := most_eval (fun _ => ρ 104864) h hn
theorem blkE_eval {ρ : Valuation} {en st : Nat} (h1 : ρ 105377 = en) (h2 : ρ 105378 = st) (h : st ≤ en) (h3 : en ≤ 17280) : blkE.eval ρ = blk (en - st) := by
  have := blk_eval fun _ => AluOp.apply (.sub 32) [ρ 105377, ρ 105378]
  rw [h1, h2, op_sub _ _ _ h, Nat.mod_eq_of_lt (show en - st < 2 ^ 32 by omega)] at this
  rw [← this]; simp only [blkE, blkT, Term.eval, op_mov, h1, h2]
  rw [op_sub _ _ _ h, Nat.mod_eq_of_lt (show en - st < 2 ^ 32 by omega)]

theorem cum_succ (N : Nat → Nat) {e : Nat} (h : e ≤ 15) : cum N (e + 1) = cum N e + N e := by simp only [cum, nOf]; rw [ite_eq_left (by omega)]
theorem sumTo_succ (N : Nat → Nat) {e : Nat} (h : e ≤ 15) : sumTo N (e + 1) = sumTo N e + blk (N e) := by simp only [sumTo, nOf]; rw [ite_eq_left (by omega)]

/-- From an expert to the next. -/
theorem AtE.next {e en st bl a : Nat} (h : AtE N e en st bl) (hc : ∀ m ≤ 16, cum N m ≤ 17280) (hB : sumTo N 32 ≤ 88) (h15 : (e + 1) % 2 ^ 32 ≤ 15) (ha : a = N ((e + 1) % 2 ^ 32)) :
    (a + en) % 2 ^ 32 = cum N ((e + 1) % 2 ^ 32 + 1) ∧ en = cum N ((e + 1) % 2 ^ 32) ∧ st ≤ en ∧ en ≤ 17280 ∧ (blk (en - st) + bl) % 2 ^ 32 = sumTo N ((e + 1) % 2 ^ 32) := by
  have h1 := hc ((e + 1) % 2 ^ 32 + 1) (by omega)
  rw [cum_succ N h15] at h1
  rw [cum_succ N h15]
  rcases h with ⟨h2, h3, h4, h5⟩ | ⟨h2, h3, h4, h5⟩
  · subst h2; subst h3; subst h4; subst h5
    have e0 : (4294967295 + 1) % 2 ^ 32 = 0 := by decide
    rw [e0] at ha h1 ⊢
    subst ha
    have : cum N 0 = 0 := rfl
    exact ⟨by omega, rfl, le_rfl, by omega, (by decide : (blk (0 - 0) + 0) % 2 ^ 32 = 0)⟩
  · rw [Nat.mod_eq_of_lt (show e + 1 < 2 ^ 32 by omega)] at ha h1 h15 ⊢
    have h6 := sumTo_mono N (show e + 1 ≤ 32 by omega)
    have h7 := cum_succ N h2
    have h8 := sumTo_succ N h2
    subst ha
    refine ⟨by omega, h3, by omega, by omega, ?_⟩
    rw [h3, h4, h5, h7, show cum N e + N e - cum N e = N e by omega, h8]
    omega

namespace World
/-- A lane knows how many rows its expert's blocks have before they are rounded up. -/
theorem knows355 (TN : Lanes W N) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hr : within [(356, 852), (5924, 5929)] (W.pc t i) = true) : W.ρ t i 2940 = (nOf N (ln t) + most (nOf N (ln t)) - 1) / most (nOf N (ln t)) := by
  have T := W.way t
  obtain ⟨m, hm, hK, hs'⟩ := T.since_dom seat_doms.1 hi.le hr (T.pc_lt hi)
  have hK : W.pc t m = 355 := hK
  have hml : m < (W.runs t).length := by omega
  rw [show (2940 : Nat) = ans 355 0 from rfl, T.hold_ans (K := 355) (i := m + 1) (by decide) (by decide) hm hi.le fun q h3 h4 h5 => by
    have := hs' q (by omega) h4.le; rw [h5] at this; revert this; decide]
  have hpm := hp.mono hm.le
  have hn := knows_d TN hml hpm (by rw [hK]; decide)
  have hle := nOf_le TN.each (ln t)
  obtain ⟨n', vs, g1, g2, g3⟩ := alu_gives hml hpm (by rw [hK]; exact line355.1)
  obtain ⟨y1, y2, rfl⟩ := two_vals g2
  have Nx := W.nx (List.getElem?_eq_getElem hml)
  have v1 := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .reg 256) (by rw [show (W.st t m).pc = 355 from hK]; exact line355.2.1)
  have v2 := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .reg 254) (by rw [show (W.st t m).pc = 355 from hK]; exact line355.2.2)
  simp only [List.mapM_cons, List.mapM_nil, v1, v2, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq, List.cons.injEq, and_true] at g2
  obtain ⟨g4, g5⟩ := g2
  have hmo := mostE_eval (W.ρ t m) hn hle
  have hm73 : 1 ≤ most (nOf N (ln t)) ∧ most (nOf N (ln t)) ≤ 73 := by
    generalize nOf N (ln t) = n at hle
    unfold most; rw [blk_low hle]; split <;> omega
  rw [hmo] at g5
  simp only [Term.eval] at g4
  rw [hmo, hn, op_add, op_add] at g4
  subst g4; subst g5
  have g6 := div_is g3 (by omega)
  rw [ans_is W hml (by decide) (by rw [hK]; decide), hK, line355.1]
  change ((W.st t (m + 1)).regs 257).getD 0 = _
  rw [g1, Option.getD_some, g6]
  exact div_low hle hm73.1 hm73.2

/-- The rows of a full block of the expert that a lane has come to. -/
theorem told621 (TN : Lanes W N) {t : Thread k} {i p : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p) (hh : headOf p ≤ 621) (h1 : 621 < p) (hq : W.ρ t i 105632 ≤ 15) (hpl : p < len) : W.ρ t i 5068 = per (N (W.ρ t i 105632)) := by
  obtain ⟨m1, m2, m3, m4⟩ := ans_seen W hi hpc hh h1
  obtain ⟨a1, a2, a3⟩ := line621
  have hold : W.ρ t i 105632 = W.ρ t (i - (p - 621)) 105632 := (W.way t).still' (q := 621) hi.le hpc hpl hh h1.le (t := .var 105632) (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; unfold len at hpl; omega)
  rw [hold] at hq ⊢
  generalize i - (p - 621) = i0 at m1 m2 m3 m4 hold hq
  have hpi := hp.mono m2.le
  obtain ⟨n, ⟨u, i', c1, c2, c3, c4, c5, c6, c7, c8⟩, g5⟩ := shfl_idx m1 hpi (hp i0 m2) (by rw [m3]; exact a1) (by decide) (by rw [m3]; exact a2) (by rw [m3]; exact a3) (by simp only [Term.eval]; omega)
  simp only [Term.eval] at c3
  have d1 : W.ρ t i0 105632 = W.ρ u i' 105632 := same_at c1 c2 m1 c4 hpi c5 c7 (by rw [m3, a1]; rfl) c6 line410.2.2.2.2
  have hk := knows355 TN c4 c5 (by rw [c7, m3]; decide)
  have hln : W.ρ u i' 2 = ln u := ln_num c4.le
  have hN := TN.each _ (show W.ρ t i0 105632 < 16 by omega)
  have hne : nOf N (ln u) = N (W.ρ t i0 105632) := by rw [nOf, ite_eq_left (by omega), c3]
  rw [hne] at hk
  have h240 : per (N (W.ρ t i0 105632)) ≤ 240 := by
    by_cases h0 : N (W.ρ t i0 105632) = 0
    · rw [h0]; decide
    · exact (step239 (q := 0) (by omega) hN (by rw [blk_low hN]; omega)).2.2.2
  have : W.ρ t i 5068 = n % 2 ^ 32 := by
    rw [show (5068 : Nat) = ans 621 0 from rfl, m4 0 (by decide), a1]
    change ((W.st t (i0 + 1)).regs 292).getD 0 = _
    rw [g5, Option.getD_some]
  rw [this, c8]
  simp only [Term.eval, op_eq, op_mov, hln, ← d1, c3, ite_true]
  rw [op_sel, ite_eq_right (by decide), per_num hN hk, Nat.mod_eq_of_lt (by omega)]

/-- **What a lane holds of the experts**, from each head on until it comes there again. -/
structure Seats (W : World k d C) (N : Nat → Nat) (t : Thread k) (i : Nat) : Prop where
  b : 0 < cnt (W.st t) 395 (i + 1) → AtE N (W.ρ t i 105122) (W.ρ t i 105128) (W.ρ t i 105132) (W.ρ t i 105133) ∧ W.ρ t i 105130 = W.ρ t i 105122 ∧ (W.ρ t i 105122 ≤ 15 → W.ρ t i 105129 = per (N (W.ρ t i 105122)))
  c : 0 < cnt (W.st t) 399 (i + 1) → AtE N (W.ρ t i 105376) (W.ρ t i 105377) (W.ρ t i 105378) (W.ρ t i 105379)
  d : 0 < cnt (W.st t) 416 (i + 1) → W.ρ t i 105632 ≤ 15 → W.ρ t i 105633 = cum N (W.ρ t i 105632 + 1) ∧ W.ρ t i 105634 = cum N (W.ρ t i 105632) ∧ W.ρ t i 105635 = sumTo N (W.ρ t i 105632)
  g : W.pc t i = 630 → W.ρ t i 109728 = per (N (W.ρ t i 105632))

theorem cnt_on {st : Nat → State} {K i : Nat} : cnt st K (i + 1) = cnt st K i + if (st i).pc = K then 1 else 0 := rfl

theorem seats (TN : Lanes W N) {t : Thread k} : ∀ i < (W.runs t).length, W.Past t i → Seats W N t i := by
  intro i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hi hp
  have T := W.way t
  have hcum := cum_le N TN.small
  have hB := sum_blk TN.small
  cases i with
  | zero =>
    have h0 : (W.st t 0).pc = 0 := T.pc0
    refine ⟨fun h => absurd h ?_, fun h => absurd h ?_, fun h => absurd h ?_, fun h => absurd (h0.symm.trans h) (by decide)⟩ <;> simp [cnt, h0]
  | succ j =>
  have hj : j < (W.runs t).length := by omega
  have hpj := hp.mono (Nat.le_succ j)
  have S := ih j (Nat.lt_succ_self j) hj hpj
  obtain ⟨p1, p2, p3, -, -, p6, -, -, -, q1, q2, q3, q4, q5, q6, q7, q8, q9, -, -, -⟩ := pull_heads
  obtain ⟨o1, o2, o3, o4, o5⟩ := seat_heads
  have been : ∀ {K l}, domOk K l = true → within l (W.pc t j) = true → 0 < cnt (W.st t) K (j + 1) := fun {K l} h1 h2 => by
    have := T.dom h1 hj.le h2 (T.pc_lt hj); rw [cnt_on]; omega
  have same : ∀ {K}, W.pc t (j + 1) ≠ K → cnt (W.st t) K (j + 1 + 1) = cnt (W.st t) K (j + 1) := fun {K} h => by
    rw [cnt_on, ite_eq_right h]; rfl
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
  · by_cases hq : W.pc t (j + 1) = 395
    · have hpr := came_from W hj hq (by decide) (by decide +kernel)
      rw [p1] at hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with h | h
      · obtain ⟨-, a2, a3, a4, a5⟩ := pull1
        have e2 : W.ρ t (j + 1) 105122 = 4294967295 := edge_far W hj h hq rfl a2 rfl
        have e3 : W.ρ t (j + 1) 105128 = 0 := edge_far W hj h hq rfl a3 rfl
        have e4 : W.ρ t (j + 1) 105130 = 4294967295 := edge_far W hj h hq rfl a4 rfl
        have e5 : W.ρ t (j + 1) 105132 = 0 := edge_far W hj h hq rfl a5 rfl
        have e6 : W.ρ t (j + 1) 105133 = 0 := edge_far W hj h hq rfl seat1.1 rfl
        exact ⟨.inl ⟨e2, e3, e5, e6⟩, e4.trans e2.symm, fun h => by omega⟩
      · obtain ⟨-, a2, a3, a4, a5, -⟩ := pull2
        have e2 := edge_far W hj h hq rfl a2 (by decide)
        have e3 := edge_far W hj h hq rfl a3 (by decide)
        have e4 := edge_far W hj h hq rfl a4 (by decide)
        have e5 := edge_far W hj h hq rfl a5 (by decide)
        have e6 := edge_far W hj h hq rfl seat1.2.1 (by decide)
        have e7 := edge_far W hj h hq rfl seat1.2.2.1 (by decide)
        obtain ⟨m, hm, hK, hs⟩ := T.since_dom pull_doms.2.1 hj.le (by rw [show (W.st t j).pc = 851 from h]; decide) (T.pc_lt hj)
        have hK : W.pc t m = 630 := hK
        have k1 := held_own W (v := 105632) (H := 416) (by simp) hm.le hj.le hs (by decide)
        have k2 : W.ρ t j 109728 = W.ρ t m 109728 := T.hold (H := 630) (fun q hq ho => by
          have := List.all_eq_true.1 o5 q (List.mem_range.2 hq); rw [ho] at this; simpa using this) (by decide) hm.le hj.le fun q h1 h2 h3 => by
          have := hs q h1 h2; rw [h3] at this; revert this; decide
        have hg := (ih m (by omega) (by omega) (hpj.mono hm.le)).g hK
        have h15 := exp_low (W := W) (t := t) (i := j) hj.le hpj (by rw [h]; decide +kernel) (by rw [h]; decide)
        obtain ⟨d1, d2, d3⟩ := S.d (been seat_doms.2.2.2 (by rw [h]; decide)) h15
        simp only [Term.eval, op_mov] at e2 e3 e4 e5 e6 e7
        exact ⟨.inr ⟨by rw [e2]; exact h15, by rw [e3, e2, d1], by rw [e5, e2, d2], by rw [e6, e2, d3]⟩, by rw [e4, e2], fun _ => by rw [e7, e2, k2, hg, k1]⟩
    · have keep : ∀ v, 100000 ≤ v → ((List.range len).all fun p => !ownBy p v || Nat.beq p 395) = true → W.ρ t (j + 1) v = W.ρ t j v := fun v hv ho => stays W hj hv ho hq
      have k1 := fun v hv => keep v (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; omega) (List.all_eq_true.1 own395 v hv)
      rw [k1 105122 (by simp), k1 105128 (by simp), k1 105130 (by simp), k1 105132 (by simp), keep _ (by decide) o1, keep _ (by decide) o2]
      exact S.b (by rwa [same hq] at h)
  · by_cases hq : W.pc t (j + 1) = 399
    · have hpr := came_from W hj hq (by decide) (by decide +kernel)
      rw [p2] at hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      obtain ⟨a1, a2, a3, a4⟩ := pull3
      obtain ⟨-, -, -, b1, b2, b3, b4⟩ := seat1
      rcases hpr with h | h
      · have e1 := edge_far W hj h hq rfl a1 (by decide)
        have e2 := edge_far W hj h hq rfl a2 (by decide)
        have e3 := edge_far W hj h hq rfl b1 (by decide)
        have e4 := edge_far W hj h hq rfl b2 (by decide)
        simp only [Term.eval, op_mov] at e1 e2 e3 e4
        rw [e1, e2, e3, e4]
        exact (S.b (been seat_doms.2.1 (by rw [h]; decide))).1
      · have e1 := edge_far W hj h hq rfl a3 (by decide)
        have e2 := edge_far W hj h hq rfl a4 (by decide)
        have e3 := edge_far W hj h hq rfl b3 (by decide)
        have e4 := edge_far W hj h hq rfl b4 (by decide)
        have hx := T.passed1 (i := j) (p := 415) (q := 402) (r := 297) (u := 416) hj.le h (by decide) (by omega) (by decide) pull_tests.2.2.1.1 pull_tests.2.2.1.2 (by decide)
        simp only [Term.eval, op_gt, op_add] at hx
        have h15 : (W.ρ t j 105376 + 1) % 2 ^ 32 ≤ 15 := by
          by_contra hc; rw [ite_eq_left (by omega)] at hx; cases hx
        obtain ⟨c1, c2, c3, c4, c5⟩ := (S.c (been seat_doms.2.2.1 (by rw [h]; decide))).next hcum hB h15 (told410 TN hj hpj h (by omega) (by decide) h15 (by decide))
        rw [Term.eval, blkE_eval rfl rfl c3 c4] at e4
        simp only [Term.eval, op_mov, op_add] at e1 e2 e3 e4
        rw [e1, e2, e3, e4]
        exact .inr ⟨h15, c1, c2, c5⟩
    · have k1 : ∀ v ∈ [105376, 105377, 105378, 105379], W.ρ t (j + 1) v = W.ρ t j v := fun v hv => stays W hj (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; omega) (List.all_eq_true.1 o4 v hv) hq
      rw [k1 105376 (by simp), k1 105377 (by simp), k1 105378 (by simp), k1 105379 (by simp)]
      exact S.c (by rwa [same hq] at h)
  · by_cases hq : W.pc t (j + 1) = 416
    · have hpr := came_from W hj hq (by decide) (by decide +kernel)
      rw [p3] at hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := pull4
      obtain ⟨b1, b2⟩ := seat2
      rcases hpr with h | h | h
      · have e1 : W.ρ t (j + 1) 105634 = W.ρ t j 105132 := edge_far W hj h hq rfl a1 (by decide)
        have e2 : W.ρ t (j + 1) 105633 = W.ρ t j 105128 := edge_far W hj h hq rfl a2 (by decide)
        have e3 : W.ρ t (j + 1) 105632 = W.ρ t j 105130 := edge_far W hj h hq rfl a3 (by decide)
        have e4 : W.ρ t (j + 1) 105635 = W.ρ t j 105133 := edge_far W hj h hq rfl b1 (by decide)
        obtain ⟨s1, s2, -⟩ := S.b (been seat_doms.2.1 (by rw [h]; decide))
        intro h15
        rw [e1, e2, e3, e4, s2]
        rw [e3, s2] at h15
        rcases s1 with ⟨s1, -⟩ | ⟨-, s1⟩
        · omega
        · exact s1
      · have e3 := edge_far W hj h hq rfl a4 (by decide)
        have hb := (took_br hj h pull_tests.2.2.1.1 pull_tests.2.2.1.2).1 (by rw [hq]; decide)
        simp only [Term.eval, op_gt, op_add] at hb e3
        intro h15
        rw [e3] at h15
        rw [ite_eq_right (by omega)] at hb; exact absurd rfl hb
      · have e1 := edge_far W hj h hq rfl a5 (by decide)
        have e2 := edge_far W hj h hq rfl a6 (by decide)
        have e3 := edge_far W hj h hq rfl a7 (by decide)
        have e4 := edge_far W hj h hq rfl b2 (by decide)
        intro h15
        have h15' : (W.ρ t j 105376 + 1) % 2 ^ 32 ≤ 15 := by rw [e3] at h15; exact h15
        obtain ⟨c1, c2, c3, c4, c5⟩ := (S.c (been seat_doms.2.2.1 (by rw [h]; decide))).next hcum hB h15' (told410 TN hj hpj h (by omega) (by decide) h15' (by decide))
        rw [Term.eval, blkE_eval rfl rfl c3 c4] at e4
        simp only [Term.eval, op_mov, op_add] at e1 e2 e3 e4
        rw [e1, e2, e3, e4]
        exact ⟨c1, c2, c5⟩
    · have k1 := fun v hv => stays W (t := t) hj (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; omega) (List.all_eq_true.1 own416 v hv) hq
      rw [k1 105632 (by simp), k1 105633 (by simp), k1 105634 (by simp), stays W hj (by decide) o3 hq]
      exact S.d (by rwa [same hq] at h)
  · have hq : W.pc t (j + 1) = 630 := h
    have hpr := came_from W hj hq (by decide) (by decide +kernel)
    rw [p6] at hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    rw [stays W hj (by decide) (List.all_eq_true.1 own416 105632 (by simp)) (by rw [hq]; decide)]
    have h15 := exp_low (W := W) (t := t) (i := j) hj.le hpj (by rcases hpr with h | h <;> rw [h] <;> decide +kernel) (by rcases hpr with h | h <;> rw [h] <;> decide)
    rcases hpr with h | h
    · have e1 : W.ρ t (j + 1) 109728 = W.ρ t j 105129 := edge_far W hj h hq rfl seat3.1 (by decide)
      have hb := (took_br hj h pull_tests.2.2.2.2.2.1.1 pull_tests.2.2.2.2.2.1.2).1 (by rw [hq]; decide)
      simp only [Term.eval, op_eq] at hb
      obtain ⟨s1, -, s3⟩ := S.b (been seat_doms.2.1 (by rw [h]; decide))
      have he : W.ρ t j 105122 % 2 ^ 32 = W.ρ t j 105632 % 2 ^ 32 := by
        by_contra hc; rw [ite_eq_right hc] at hb; exact hb rfl
      have he : W.ρ t j 105122 = W.ρ t j 105632 := by
        rcases s1 with ⟨s1, -⟩ | ⟨s1, -⟩
        · rw [s1] at he; omega
        · omega
      rw [e1, s3 (by omega), he]
    · have e1 : W.ρ t (j + 1) 109728 = W.ρ t j 5068 := edge_far W hj h hq rfl seat3.2 (by decide)
      rw [e1]
      obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := by
        cases j with
        | zero => exact absurd (T.pc0.symm.trans h) (by decide)
        | succ m => exact ⟨m, rfl⟩
      have hm : m < (W.runs t).length := by omega
      have hpr := came_from W hm h (by decide) (by decide +kernel)
      rw [show predT 629 = [623, 628] from pull_heads.2.2.2.2.1] at hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      have k2 := stays W hm (by decide) (List.all_eq_true.1 own416 105632 (by simp)) (by rw [h]; decide)
      rw [k2] at h15 ⊢
      rw [keep_ans W hm (by decide) (by rcases hpr with h | h <;> rw [h] <;> decide)]
      rcases hpr with h | h
      · exact told621 TN hm (hpj.mono (by omega)) h (by omega) (by decide) h15 (by decide)
      · exact told621 TN hm (hpj.mono (by omega)) h (by omega) (by decide) h15 (by decide)
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.seats
