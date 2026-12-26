import Kernels.MegaMoe.Places2

/-! # A lane's turns, and the place that it fetches a row for -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

/-- Row `P` of all experts' rows in a line goes to place `p` of the pool, and `f` says if it is its block's last. -/
def Seat (N : Nat → Nat) (P p f : Nat) : Prop := ∃ e ≤ 15, cum N e ≤ P ∧ P < cum N (e + 1) ∧ p = 240 * (sumTo N e + (P - cum N e) / per (N e)) + (P - cum N e) % per (N e) ∧
  f = if P + 1 = cum N (e + 1) ∨ (P - cum N e) % per (N e) + 1 = per (N e) then 1 else 0

theorem per_facts {n : Nat} (h0 : 0 < n) (h : n ≤ 17280) : 16 ≤ per n ∧ per n ≤ 240 ∧ n ≤ blk n * per n := by
  have h240 := (step239 (q := 0) h0 h (by rw [blk_low h]; omega)).2.2.2
  refine ⟨by unfold per; omega, h240, ?_⟩
  have hm : most n = blk n := by unfold most; rw [blk_low h]; split <;> omega
  have hb : 0 < blk n := by rw [blk_low h]; omega
  have h1 : (n + blk n - 1) / blk n ≤ per n := by unfold per; rw [hm]; omega
  have h2 : n + blk n - 1 < blk n * ((n + blk n - 1) / blk n) + blk n := (Nat.lt_mul_div_succ _ hb).trans_eq (by ring)
  have h3 := Nat.mul_le_mul_left (blk n) h1
  omega

/-- A row's block is one of its expert's. -/
theorem quo_blk {n x : Nat} (hx : x < n) (h : n ≤ 17280) : x / per n < blk n := by
  obtain ⟨h1, -, h2⟩ := per_facts (by omega) h
  exact (Nat.div_lt_iff_lt_mul (by omega)).2 (hx.trans_le h2)

theorem turn_heads : ([105120, 105123, 105125].all fun v => (List.range len).all fun p => !ownBy p v || Nat.beq p 395) = true ∧ ([110240, 110241].all fun v => (List.range len).all fun p => !ownBy p v || Nat.beq p 678) = true := by decide +kernel
set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 1000 in
theorem turn1 : (105120, some (Term.lit 0)) ∈ edge 394 395 ∧ (105120, some (Term.var 113057)) ∈ edge 851 395 ∧ (105123, some (Term.var 110240)) ∈ edge 851 395 ∧ (105125, some (Term.var 110241)) ∈ edge 851 395 ∧ (110240, some (Term.var 105123)) ∈ edge 656 678 ∧ (110241, some (Term.var 105125)) ∈ edge 656 678 ∧
    (113057, some (Term.lit 1)) ∈ edge 681 849 ∧ (113057, some (Term.lit 0)) ∈ edge 848 849 := by decide +kernel
/-- The row among its expert's, and among its block's. -/
def rowI : Term := .binary (.sub 32) (.var 105121) (.var 105634)
def rowX : Term := .binary (.sub 32) rowI (.binary (.mulLo 32) (.var 5420) (.var 109728))
theorem turn2 : (110240, some (Term.ternary .selp (.lit 1) (.lit 0) (.binary (.or 1) (.binary (.setp .eq 32 false) (.binary (.add 32) (.var 105121) (.lit 1)) (.var 105633)) (.binary (.setp .eq 32 false) (.binary (.add 32) rowX (.lit 1)) (.var 109728))))) ∈ edge 677 678 ∧
    (110241, some (Term.binary (.min 32 false) (.ternary (.madLo 32) (.binary (.add 32) (.var 5420) (.var 105635)) (.lit 240) rowX) (.lit 21119))) ∈ edge 677 678 := by decide +kernel
theorem line665 : line 665 = (none, .alu (.div 32 false) 500 [.reg 467, .reg 292]) ∧ rd (bankAt 665) (.reg 467) = some rowI ∧ rd (bankAt 665) (.reg 292) = some (.var 109728) := by decide +kernel
theorem turn_preds : predT 678 = [656, 677] ∧ predT 849 = [681, 848] ∧ headOf 656 = 634 ∧ headOf 677 = 634 ∧ headOf 851 = 849 := by decide +kernel
theorem turn_tests : (line 681 = (some (510, true), .bra 849) ∧ look (bankAt 681) 510 = some (.binary (.setp .ne 32 false) (.var 105120) (.lit 1))) ∧ (line 656 = (some (491, true), .bra 678) ∧ look (bankAt 656) 491 = some (.binary (.setp .ne 32 false) (.unary .mov (.var 2)) (.var 105120))) := by decide +kernel
theorem turn_doms : domOk 681 [(682, 849)] = true ∧ domOk 678 [(679, 852)] = true := by decide +kernel
theorem turn0 : ∀ q < len, potOk (tab [(0, 395, 0)]) [(395, 1)] q = true := tab_ok (by decide +kernel)

theorem or_two (a b : Prop) [Decidable a] [Decidable b] : AluOp.apply .selp [1, 0, AluOp.apply (.or 1) [if a then 1 else 0, if b then 1 else 0]] = if a ∨ b then 1 else 0 := by
  by_cases a <;> by_cases b <;> simp [op_sel, op_or, *]

/-- The numbers of line 677. -/
theorem seat_num {P en st bl e pr a x fl p : Nat} (he : e ≤ 15) (hc : cum N (e + 1) ≤ 17280) (hB : sumTo N (e + 1) ≤ 88) (h1 : en = cum N (e + 1)) (h2 : st = cum N e) (h3 : bl = sumTo N e) (h4 : pr = per (N e)) (h5 : st ≤ P) (h6 : P < en)
    (ha : a = (P - st) / pr) (hx : x = P - st - a * pr) (hf : fl = if P + 1 = en ∨ x + 1 = pr then 1 else 0) (hp : p = min ((a + bl) * 240 + x) 21119) : Seat N P p fl := by
  have h7 := cum_succ N he
  have h8 := sumTo_succ N he
  have h9 := quo_blk (n := N e) (x := P - st) (by omega) (by omega)
  obtain ⟨g1, g2, -⟩ := per_facts (n := N e) (by omega) (by omega)
  have h10 := Nat.div_add_mod (P - st) (per (N e))
  have h11 := Nat.mod_lt (P - st) (show 0 < per (N e) by omega)
  rw [← h4] at h9 h10 h11
  have h12 : x = (P - st) % pr := by rw [hx, ha, Nat.mul_comm]; omega
  refine ⟨e, he, by omega, by omega, ?_, ?_⟩
  · rw [hp, ← h2, ← h3, ← h4, ← h12, ← ha]
    rw [← ha] at h9
    omega
  · rw [hf, ← h1, ← h2, ← h4, ← h12]

namespace World
/-- **Behind the scan a lane stands at an expert among whose rows its row is.** -/
theorem here (TN : Lanes W N) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hr : within [(631, 852), (5924, 5929)] (W.pc t i) = true) : W.ρ t i 105632 ≤ 15 ∧ W.ρ t i 105633 = cum N (W.ρ t i 105632 + 1) ∧ W.ρ t i 105634 = cum N (W.ρ t i 105632) ∧ W.ρ t i 105635 = sumTo N (W.ρ t i 105632) ∧ W.ρ t i 109728 = per (N (W.ρ t i 105632)) ∧
    cum N (W.ρ t i 105632) ≤ W.ρ t i 105121 ∧ W.ρ t i 105121 < cum N (W.ρ t i 105632 + 1) := by
  have T := W.way t
  obtain ⟨m, hm, hK, hs⟩ := T.since_dom pull_doms.2.1 hi.le hr (T.pc_lt hi)
  have hK : W.pc t m = 630 := hK
  have k0 := held_own W (v := 105121) (H := 395) (by simp) hm.le hi.le hs (by decide)
  have k1 := held_own W (v := 105632) (H := 416) (by simp) hm.le hi.le hs (by decide)
  have k3 := held_own W (v := 105633) (H := 416) (by simp) hm.le hi.le hs (by decide)
  have k4 := held_own W (v := 105634) (H := 416) (by simp) hm.le hi.le hs (by decide)
  have k5 : W.ρ t i 105635 = W.ρ t m 105635 := T.hold (H := 416) (fun q hq ho => by
    have := List.all_eq_true.1 seat_heads.2.2.1 q (List.mem_range.2 hq); rw [ho] at this; simpa using this) (by decide) hm.le hi.le fun q h1 h2 h3 => by
    have := hs q h1 h2; rw [h3] at this; revert this; decide
  have k2 : W.ρ t i 109728 = W.ρ t m 109728 := T.hold (H := 630) (fun q hq ho => by
    have := List.all_eq_true.1 seat_heads.2.2.2.2 q (List.mem_range.2 hq); rw [ho] at this; simpa using this) (by decide) hm.le hi.le fun q h1 h2 h3 => by
    have := hs q h1 h2; rw [h3] at this; revert this; decide
  have hml : m < (W.runs t).length := by omega
  have S := seats TN m hml (hp.mono hm.le)
  have K := scan_ok TN m hml.le (hp.mono hm.le)
  have h15 := K.e (by rw [hK]; decide)
  obtain ⟨d1, d2, -, -⟩ := K.d (by rw [hK]; decide) h15
  have hd := T.dom seat_doms.2.2.2 hml.le (show within _ (W.st t m).pc = true by rw [show (W.st t m).pc = 630 from hK]; decide) (T.pc_lt hml)
  obtain ⟨s1, s2, s3⟩ := S.d (by rw [cnt_on]; omega) h15
  rw [k0, k1, k2, k3, k4, k5]
  exact ⟨h15, s1, s2, s3, S.g hK, by omega, by omega⟩

/-- What a lane has of a row of its own at the end of line 677's block. -/
theorem seat677 (TN : Lanes W N) {t : Thread k} {j : Nat} (hj : j < (W.runs t).length) (hp : W.Past t j) (h : W.pc t j = 677) (hq : W.pc t (j + 1) = 678) : Seat N (W.ρ t j 105121) (W.ρ t (j + 1) 110241) (W.ρ t (j + 1) 110240) := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := here TN hj hp (by rw [h]; decide)
  have hc := cum_le N TN.small (W.ρ t j 105632 + 1) (by omega)
  have hB := (sumTo_mono N (show W.ρ t j 105632 + 1 ≤ 32 by omega)).trans (sum_blk TN.small)
  have e1 := edge_far W hj h hq rfl turn2.1 (by decide)
  have e2 := edge_far W hj h hq rfl turn2.2 (by decide)
  have hNe := TN.each _ (show W.ρ t j 105632 < 16 by omega)
  have hsu := cum_succ N h1
  obtain ⟨g1, g2, -⟩ := per_facts (n := N (W.ρ t j 105632)) (by omega) hNe
  have q665 : W.ρ t j 5420 = (W.ρ t j 105121 - W.ρ t j 105634) / W.ρ t j 109728 := by
    obtain ⟨m1, m2, m3, m4⟩ := ans_seen W hj h (q := 665) (by rw [turn_preds.2.2.2.1]; decide) (by decide)
    obtain ⟨n', vs, f1, f2, f3⟩ := alu_gives m1 (hp.mono m2.le) (by rw [m3]; exact line665.1)
    have Nx := W.nx (List.getElem?_eq_getElem m1)
    have v1 := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .reg 467) (by rw [show (W.st t _).pc = 665 from m3]; exact line665.2.1)
    have v2 := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .reg 292) (by rw [show (W.st t _).pc = 665 from m3]; exact line665.2.2)
    simp only [List.mapM_cons, List.mapM_nil, v1, v2, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at f2
    have kk : ∀ v ∈ [105121, 105634, 109728], W.ρ t j v = W.ρ t (j - (677 - 665)) v := fun v hv =>
      (W.way t).still' (q := 665) hj.le h (by decide) (by rw [turn_preds.2.2.2.1]; decide) (by decide) (t := .var v) (by revert v; decide)
    rw [← f2] at f3
    simp only [rowI, Term.eval, ← kk 105121 (by simp), ← kk 105634 (by simp), ← kk 109728 (by simp)] at f3
    rw [op_sub _ _ _ (by omega)] at f3
    have := div_is f3 (by omega)
    rw [show (5420 : Nat) = ans 665 0 from rfl, m4 0 (by decide), line665.1]
    change ((W.st t (j - (677 - 665) + 1)).regs 500).getD 0 = _
    rw [f1, Option.getD_some, this, Nat.mod_mod, Nat.mod_eq_of_lt (show W.ρ t j 105121 - W.ρ t j 105634 < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show W.ρ t j 109728 < 2 ^ 32 by omega)]
  have hle : W.ρ t j 5420 * W.ρ t j 109728 ≤ W.ρ t j 105121 - W.ρ t j 105634 := by rw [q665]; exact Nat.div_mul_le_self _ _
  have h9 := quo_blk (n := N (W.ρ t j 105632)) (x := W.ρ t j 105121 - W.ρ t j 105634) (by omega) hNe
  rw [← h5, ← q665] at h9
  have hsb := sumTo_succ N h1
  have hX : rowX.eval (W.ρ t j) = W.ρ t j 105121 - W.ρ t j 105634 - W.ρ t j 5420 * W.ρ t j 109728 := by
    simp only [rowX, rowI, Term.eval, op_mul]
    rw [op_sub _ _ _ (show W.ρ t j 105634 ≤ W.ρ t j 105121 by omega), Nat.mod_eq_of_lt (show W.ρ t j 105121 - W.ρ t j 105634 < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show W.ρ t j 5420 * W.ρ t j 109728 < 2 ^ 32 by omega), op_sub _ _ _ hle, Nat.mod_eq_of_lt (by omega)]
  simp only [Term.eval, hX, op_eq, op_add, op_min, op_mad] at e1 e2
  rw [or_two] at e1
  refine seat_num h1 hc hB h2 h3 h4 h5 (by omega) (by omega) q665 rfl ?_ ?_
  · rw [e1]
    have hx : W.ρ t j 105121 - W.ρ t j 105634 - W.ρ t j 5420 * W.ρ t j 109728 ≤ 17280 := by omega
    generalize W.ρ t j 105121 - W.ρ t j 105634 - W.ρ t j 5420 * W.ρ t j 109728 = x at hx ⊢
    exact if_congr (or_congr (by omega) (by omega)) rfl rfl
  · rw [e2]
    have hx : W.ρ t j 105121 - W.ρ t j 105634 - W.ρ t j 5420 * W.ρ t j 109728 ≤ 17280 := by omega
    generalize W.ρ t j 105121 - W.ρ t j 105634 - W.ρ t j 5420 * W.ρ t j 109728 = x at hx ⊢
    omega

/-- **A lane's turns**: its warp's row number and the lane of the warp whose turn it is; the place of the row that lane 0 holds for its mate's turn; and the places of both when lane 1 has its own. -/
structure Turns (W : World k d C) (N : Nat → Nat) (t : Thread k) (i : Nat) : Prop where
  p : 0 < cnt (W.st t) 395 (i + 1) → W.ρ t i 105121 + 592 = 4 * t.1.val + wp t + 592 * cnt (W.st t) 395 (i + 1) ∧ W.ρ t i 105120 = (cnt (W.st t) 395 (i + 1) + 1) % 2 ∧ W.ρ t i 105121 ≤ 20000
  s : 0 < cnt (W.st t) 395 (i + 1) → W.ρ t i 105120 = 1 → ln t = 0 → Seat N (W.ρ t i 105121 - 592) (W.ρ t i 105125) (W.ρ t i 105123)
  r : 678 ≤ W.pc t i ∧ W.pc t i < 852 → (ln t = W.ρ t i 105120 → Seat N (W.ρ t i 105121) (W.ρ t i 110241) (W.ρ t i 110240)) ∧ (W.ρ t i 105120 = 1 → ln t = 0 → Seat N (W.ρ t i 105121 - 592) (W.ρ t i 110241) (W.ρ t i 110240))

/-- Each turn is the other lane's. -/
theorem flip851 {t : Thread k} {j : Nat} (hj : j < (W.runs t).length) (h : W.pc t j = 851) (hb : W.ρ t j 105120 ≤ 1) : W.ρ t j 113057 = 1 - W.ρ t j 105120 := by
  have T := W.way t
  obtain ⟨a1, a2⟩ := at_head W hj.le h (by decide) turn_preds.2.2.2.2 (by decide)
  rw [a2 113057 (by decide), a2 105120 (by decide)] at *
  obtain ⟨m, hm⟩ : ∃ m, j - (851 - 849) = m + 1 := by
    cases h0 : j - (851 - 849) with
    | zero => rw [h0] at a1; exact absurd (T.pc0.symm.trans a1) (by decide)
    | succ m => exact ⟨m, rfl⟩
  rw [hm] at a1 a2 hb ⊢
  have hml : m < (W.runs t).length := by omega
  have hpr := came_from W hml a1 (by decide) (by decide +kernel)
  rw [turn_preds.2.1] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  have k1 := stays W hml (v := 105120) (H := 395) (by decide) (List.all_eq_true.1 turn_heads.1 _ (by simp)) (by rw [a1]; decide)
  rw [k1] at hb ⊢
  rcases hpr with h | h
  · have e1 : W.ρ t (m + 1) 113057 = 1 := edge_far W hml h a1 rfl turn1.2.2.2.2.2.2.1 rfl
    have hb' := (took_br hml h turn_tests.1.1 turn_tests.1.2).1 (by rw [a1]; decide)
    simp only [Term.eval, op_ne] at hb'
    rw [e1]
    have : W.ρ t m 105120 ≠ 1 := fun h => hb' (by rw [h]; decide)
    omega
  · have e1 : W.ρ t (m + 1) 113057 = 0 := edge_far W hml h a1 rfl turn1.2.2.2.2.2.2.2 rfl
    obtain ⟨m0, g1, g2, g3⟩ := T.since_dom turn_doms.1 hml.le (show within _ (W.st t m).pc = true by rw [show (W.st t m).pc = 848 from h]; decide) (T.pc_lt hml)
    have g2 : W.pc t m0 = 681 := g2
    have g4 := g3 (m0 + 1) (by omega) (by omega)
    have hb' := (took_br (by omega) g2 turn_tests.1.1 turn_tests.1.2).2 (fun h5 => by rw [show (W.st t (m0 + 1)).pc = 849 from h5] at g4; revert g4; decide)
    have k2 : W.ρ t m 105120 = W.ρ t m0 105120 := T.hold (H := 395) (fun q hq ho => by
      have := List.all_eq_true.1 (List.all_eq_true.1 turn_heads.1 105120 (by simp)) q (List.mem_range.2 hq); rw [ho] at this; simpa using this) (by decide) g1.le hml.le fun q h1 h2 h3 => by
      have := g3 q h1 h2; rw [h3] at this; revert this; decide
    simp only [Term.eval, op_ne, ← k2] at hb'
    rw [e1]
    have : W.ρ t m 105120 = 1 := by
      by_contra hc; rw [ite_eq_left (by omega)] at hb'; cases hb'
    omega

theorem turns (TN : Lanes W N) {t : Thread k} : ∀ i < (W.runs t).length, W.Past t i → Turns W N t i := by
  intro i
  induction i with
  | zero =>
    intro hi hp
    have h0 : (W.st t 0).pc = 0 := (W.way t).pc0
    refine ⟨fun h => absurd h ?_, fun h => absurd h ?_, fun h => ?_⟩
    · simp [cnt, h0]
    · simp [cnt, h0]
    · change 678 ≤ (W.st t 0).pc ∧ _ at h; omega
  | succ j ih =>
  intro hi hp
  have T := W.way t
  have hj : j < (W.runs t).length := by omega
  have hpj := hp.mono (Nat.le_succ j)
  have S := ih hj hpj
  have same : ∀ {K}, W.pc t (j + 1) ≠ K → cnt (W.st t) K (j + 1 + 1) = cnt (W.st t) K (j + 1) := fun {K} h => by
    rw [cnt_on, ite_eq_right h]; rfl
  have been : ∀ {l}, domOk 395 l = true → within l (W.pc t j) = true → 0 < cnt (W.st t) 395 (j + 1) := fun {l} h1 h2 => by
    have := T.dom h1 hj.le h2 (T.pc_lt hj); rw [cnt_on]; omega
  by_cases hq : W.pc t (j + 1) = 395
  · have hpr := came_from W hj hq (by decide) (by decide +kernel)
    rw [pull_heads.1] at hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    have h20 := ((scan_ok TN (j + 1) hi.le hp).b (by rw [hq]; decide)).1
    have hon : cnt (W.st t) 395 (j + 1 + 1) = cnt (W.st t) 395 (j + 1) + 1 := by rw [cnt_on, ite_eq_left hq]
    rcases hpr with h | h
    · have e1 := edge_far W hj h hq rfl pull1.1 (by decide)
      have e2 : W.ρ t (j + 1) 105120 = 0 := edge_far W hj h hq rfl turn1.1 rfl
      have h0 := T.pot turn0 hj.le (T.pc_lt hj) (a := 0) (by rw [show (W.st t j).pc = 394 from h]; decide)
      simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h0
      have h1 : cnt (W.st t) 395 (j + 1) = 0 := by rw [cnt_on, ite_eq_right (show ¬W.pc t j = 395 by rw [h]; decide)]; omega
      have hf := (fit hj.le hpj (by rw [h]; decide)).1
      have hc : W.ρ t j 3 = t.1.val := by
        rw [(T.inv hj.le).2.2 3 (by decide)]
        change ((env k d t).start.regs _).getD 0 = _
        rw [W.set.initial t]; rfl
      have hc' := W.set.cta t
      have h284 : W.ρ t j 284 = wp t := hf.base 284 rfl
      have hw := W.wp_lt t
      simp only [Term.eval, h284, hc, op_add, op_mov, op_shl _ _ _ (show 2 ≤ 32 by decide) (show 2 < 2 ^ 32 by decide)] at e1
      refine ⟨fun _ => ⟨by rw [e1, hon, h1]; omega, by rw [e2, hon, h1], h20⟩, fun _ h => ?_, fun h => ?_⟩
      · rw [e2] at h; cases h
      · omega
    · have hb := been seat_doms.2.1 (by rw [h]; decide)
      obtain ⟨s1, s2, s3⟩ := S.p hb
      have e1 := edge_far W hj h hq rfl pull2.1 (by decide)
      have e2 := edge_far W hj h hq rfl turn1.2.1 (by decide)
      have e3 : W.ρ t (j + 1) 105123 = W.ρ t j 110240 := edge_far W hj h hq rfl turn1.2.2.1 (by decide)
      have e4 : W.ρ t (j + 1) 105125 = W.ρ t j 110241 := edge_far W hj h hq rfl turn1.2.2.2.1 (by decide)
      have hf := flip851 hj h (by omega)
      simp only [Term.eval, op_add] at e1 e2
      rw [hf] at e2
      have e1' : W.ρ t (j + 1) 105121 = W.ρ t j 105121 + 592 := by omega
      refine ⟨fun _ => ⟨by rw [e1', hon]; omega, by rw [e2, hon, s2]; omega, h20⟩, fun _ h1 h2 => ?_, fun h => by omega⟩
      rw [e1', e3, e4, Nat.add_sub_cancel]
      exact (S.r (by omega)).1 (by omega)
  · have k1 : ∀ v ∈ [105120, 105123, 105125], W.ρ t (j + 1) v = W.ρ t j v := fun v hv => stays W hj (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; omega) (List.all_eq_true.1 turn_heads.1 v hv) hq
    have k2 := stays W (t := t) hj (by decide) (List.all_eq_true.1 own395 105121 (by simp)) hq
    refine ⟨?_, ?_, fun h => ?_⟩
    · rw [same hq, k1 105120 (by simp), k2]; exact S.p
    · rw [same hq, k1 105120 (by simp), k1 105123 (by simp), k1 105125 (by simp), k2]; exact S.s
    · by_cases h8 : W.pc t (j + 1) = 678
      · have hpr := came_from W hj h8 (by decide) (by decide +kernel)
        rw [turn_preds.1] at hpr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
        have hln : W.ρ t j 2 = ln t := ln_num hj.le
        have h32 := ln_lt t
        obtain ⟨-, s2, -⟩ := S.p (been seat_doms.2.1 (by rcases hpr with h | h <;> rw [h] <;> decide))
        rcases hpr with h | h
        · have hb := (took_br hj h turn_tests.2.1 turn_tests.2.2).1 (by rw [h8]; decide)
          simp only [Term.eval, op_ne, op_mov, hln] at hb
          have e3 : W.ρ t (j + 1) 110240 = W.ρ t j 105123 := edge_far W hj h h8 rfl turn1.2.2.2.2.1 (by decide)
          have e4 : W.ρ t (j + 1) 110241 = W.ρ t j 105125 := edge_far W hj h h8 rfl turn1.2.2.2.2.2.1 (by decide)
          rw [k1 105120 (by simp), k2, e3, e4]
          refine ⟨fun h1 => absurd (ite_eq_right (by rw [h1]; simp)) hb, S.s (been seat_doms.2.1 (by rw [h]; decide))⟩
        · have hb := T.passed1 (i := j) (p := 677) (q := 656) (r := 491) (u := 678) hj.le h (by decide) (by rw [turn_preds.2.2.2.1]; decide) (by decide) turn_tests.2.1 turn_tests.2.2 (by decide)
          simp only [Term.eval, op_ne, op_mov, hln] at hb
          rw [k1 105120 (by simp), k2]
          refine ⟨fun _ => seat677 TN hj hpj h h8, fun h1 h2 => ?_⟩
          rw [h1, h2] at hb; exact absurd hb (by decide)
      · have hin : 678 ≤ W.pc t j ∧ W.pc t j < 852 := by
          obtain ⟨m, g1, g2, g3⟩ := T.since_dom turn_doms.2 hi.le (show within _ (W.pc t (j + 1)) = true by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega) (T.pc_lt hi)
          rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 g1) with g4 | g4
          · have := g3 j g4 (by omega)
            simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at this
            change 679 ≤ W.pc t j ∧ W.pc t j < 852 at this; omega
          · subst g4; have g2 : W.pc t m = 678 := g2; omega
        have k3 : ∀ v ∈ [110240, 110241], W.ρ t (j + 1) v = W.ρ t j v := fun v hv => stays W hj (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hv; omega) (List.all_eq_true.1 turn_heads.2 v hv) h8
        rw [k1 105120 (by simp), k2, k3 110240 (by simp), k3 110241 (by simp)]
        exact S.r hin
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.turns
