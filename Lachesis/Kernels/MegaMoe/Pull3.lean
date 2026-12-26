import Kernels.MegaMoe.Pull2

/-! # The word of the table of rows that a lane waits for -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

theorem line639 : line 639 = (none, .redux (.add 32) 0 476 (.reg 474) (.reg 475)) ∧ rd (bankAt 639) (.reg 474) = some (.ternary .selp (.lit 1) (.lit 0) (.binary (.setp .ne 32 false) (.var 109985) (.lit 0))) := by decide +kernel
theorem line640 : line 640 = (none, .redux (.min 32 false) 4294967295 477 (.reg 472) (.reg 475)) ∧ rd (bankAt 640) (.reg 472) = some (.ternary .selp (.lit 4294967295) (.var 109985) (.binary (.setp .eq 32 false) (.var 109985) (.lit 0))) := by decide +kernel
theorem line649 : line 649 = (none, .vote .ballot 485 (.reg 480) false (.reg 484)) ∧ rd (bankAt 649) (.reg 480) = some (.binary (.setp .ne 32 false) (.var 109985) (.lit 0)) := by decide +kernel
theorem line645 : line 645 = (none, .alu (.div 32 false) 481 [.reg 470, .reg 476]) ∧ rd (bankAt 645) (.reg 470) = some (.var 109986) ∧ rd (bankAt 645) (.reg 476) = some (.var 5212) := by decide +kernel
theorem line653 : line 653 = (none, .alu .fns 489 [.reg 485, .imm 0, .reg 488]) ∧ rd (bankAt 653) (.reg 485) = some (.var 5292) ∧ rd (bankAt 653) (.reg 488) = some (.binary (.add 32) (.binary (.sub 32) (.var 109986) (.binary (.mulLo 32) (.var 5260) (.var 5212))) (.lit 1)) := by decide +kernel
def seatT : Term := .ternary .selp (.var 5324) (.lit 0) (.binary (.setp .lt 32 false) (.binary (.sub 32) (.var 109986) (.binary (.mulLo 32) (.var 5260) (.var 5212))) (.unary (.popc 32) (.var 5292)))
def addrT : Term := .disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) (.binary (.add 32) (.ternary (.madLo 32) (.binary (.add 32) seatT (.var 105632)) (.lit 17280) (.var 109984)) (.var 5260)) (.lit 4))) (.lit 21140224)) 64 0
theorem line663 : (gtaps (line 663).2) = [(.disp 497 64 0, 4)] ∧ rd (bankAt 663) (.disp 497 64 0) = some addrT ∧ headOf 663 = 634 ∧ headOf 643 = 634 ∧ (∀ q ∈ List.range' 634 30, headOf q ≤ 634) := by decide +kernel
theorem popc_one : AluOp.apply (.popc 32) [1] = 1 := by decide +kernel
theorem fns_one : ∀ {n}, AluOp.gives .fns [1, 0, 1] n = true → n = 0 := by
  intro n h
  have e1 : AluOp.gives .fns [1, 0, 1] n = (n == AluOp.apply .fns [1, 0, 1]) := rfl
  rw [e1] at h
  exact (beq_iff_eq.1 h).trans (by decide +kernel)

theorem fold_ones : (((List.finRange 32).map fun q : Fin 32 => if q = 0 then 1 else 0).foldl (fun a y => AluOp.apply (.add 32) [a, y]) 0) = 1 := by decide +kernel
theorem list_min (n M : Nat) : ((List.finRange 32).map fun q : Fin 32 => if q = 0 then n else M) = n :: List.replicate 31 M := by
  simp [List.finRange_succ, List.replicate]
theorem fold_min {n : Nat} (hn : n ≤ 4294967295) : (((List.finRange 32).map fun q : Fin 32 => if q = 0 then n else 4294967295).foldl (fun a y => AluOp.apply (.min 32 false) [a, y]) 4294967295) = n := by
  rw [list_min, List.foldl_cons, op_min, show min (4294967295 % 2 ^ 32) (n % 2 ^ 32) = n by omega]
  have : ∀ m, (List.replicate m 4294967295).foldl (fun a y => AluOp.apply (.min 32 false) [a, y]) n = n := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih => rw [List.replicate_succ, List.foldl_cons, op_min, show min (n % 2 ^ 32) (4294967295 % 2 ^ 32) = n by omega, ih]
  exact this 31
theorem redux_of {o : AluOp} {e : Nat} {ins : Offers} {g : Fin 32 → Nat} (h : ∀ q, (ins q).map (·.arg) = some (g q)) : reduxOf o e ins = ((List.finRange 32).map g).foldl (fun a y => o.apply [a, y]) e := by
  unfold reduxOf
  rw [show (fun k => (ins k).map (·.arg)) = some ∘ g from funext h, List.filterMap_eq_map]

theorem addr_num {B e s : Nat} (he : e ≤ 15) (hs : s < 17280) (hB : B + 371311872 ≤ 2 ^ 64) :
    (((B + (((0 + e) % 2 ^ 32 * 17280 + 0) % 2 ^ 32 + s) % 2 ^ 32 % 2 ^ 32 * (4 % 2 ^ 32)) % 2 ^ 64 + 21140224) % 2 ^ 64 + 0) % 2 ^ 64 = B + 21140224 + 4 * (17280 * e + s) := by
  have h1 : (0 + e) % 2 ^ 32 * 17280 + 0 = e * 17280 := by omega
  have h2 : (e * 17280 % 2 ^ 32 + s) % 2 ^ 32 % 2 ^ 32 * (4 % 2 ^ 32) = (e * 17280 + s) * 4 := by omega
  rw [h1, h2]
  have h3 : (e * 17280 + s) * 4 ≤ 1105916 := by omega
  rw [show 17280 * e + s = e * 17280 + s by omega]
  rw [Nat.mul_comm 4 (e * 17280 + s)]
  generalize (e * 17280 + s) * 4 = z at *
  omega

/-- What a lane has at the loop of the places: its expert, whether it holds the total, its place among the expert's. -/
structure KG (N : Nat → Nat) (l : Nat) (ρ : Valuation) : Prop where
  e : ρ 105632 ≤ 15
  a : ρ 109984 = 0
  b : ρ 109985 = lane0 N l (ρ 105632)
  c : ρ 109986 < N (ρ 105632)

namespace World
/-- The mates at a line of the loop. -/
theorem sums639 (TN : Totals W N) {t : Thread k} {i p : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = p) (h1 : 640 < p) (h2 : p < 664) (hG : KG N (ln t) (W.ρ t i))
    (IH : ∀ (u : Thread k) (i' : Nat), (W.st u i').meets < (W.st t i).meets → i' < (W.runs u).length → W.Past u i' → W.pc u i' ∈ [639, 640, 649] → KG N (ln u) (W.ρ u i')) :
    W.ρ t i 5212 = 1 ∧ W.ρ t i 5220 = N (W.ρ t i 105632) ∧ (649 < p → W.ρ t i 5292 = 1) := by
  have T := W.way t
  have hh : headOf p ≤ 634 := line663.2.2.2.2 p (by simp; omega)
  have hl : p < len := by unfold len; omega
  have hNe := TN.each _ (show W.ρ t i 105632 < 16 from Nat.lt_succ_of_le hG.e)
  have hpos : N (W.ρ t i 105632) ≠ 0 := by have := hG.c; omega
  -- a lane's word at such a line, by the lane
  have mate : ∀ {q tm}, q ∈ [639, 640, 649] → q < p → ∀ (hmk : (line q).2.mask.isSome), ∀ {r : Nat} {n : Nat}, Says W t (i - (p - q)) r tm n → ∃ ρu : Valuation, n = tm.eval ρu ∧ ρu 109985 = lane0 N r (W.ρ t i 105632) := fun {q tm} hq hqp hmk {r n} hsay => by
    have hq' : 634 ≤ q ∧ q < 664 := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; omega
    obtain ⟨m1, m2, m3, m4⟩ := T.at_ (q := q) hi.le hpc hl (hh.trans hq'.1) hqp
    obtain ⟨u, i', c1, c2, c3, c4, c5, c6, c7, c8⟩ := hsay
    have hmt := meets_next m3 (hp.mono (by omega)) (by rw [show W.pc t _ = q from m2]; exact hmk)
    have hmo := T.mono T.code T.small (i := i - (p - q) + 1) (j := i) (by omega) hi.le
    have G := IH u i' (by omega) c4 c5 (by rw [c7, show W.pc t _ = q from m2]; exact hq)
    have d1 : W.ρ t (i - (p - q)) 105632 = W.ρ u i' 105632 := same_at c1 c2 m3 c4 (hp.mono (by omega)) c5 c7 (by rw [show W.pc t _ = q from m2]; exact hmk) c6 line410.2.2.2.2
    have d2 : W.ρ t i 105632 = W.ρ t (i - (p - q)) 105632 := T.still' (q := q) hi.le hpc hl (hh.trans hq'.1) hqp.le (t := .var 105632) (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; omega)
    exact ⟨W.ρ u i', c8, by rw [G.b, c3, d2, d1]⟩
  refine ⟨?_, ?_, fun h49 => ?_⟩
  · obtain ⟨m1, m2, m3, m4⟩ := ans_seen W hi hpc (q := 639) (hh.trans (by decide)) (by omega)
    obtain ⟨ins, g1, g2⟩ := sum_all m1 (hp.mono m2.le) (hp _ m2) (by rw [m3]; exact line639.1) (by rw [m3]; exact line639.2)
    rw [show (5212 : Nat) = ans 639 0 from rfl, m4 0 (by decide), line639.1]
    change ((W.st t (i - (p - 639) + 1)).regs 476).getD 0 = _
    rw [g1, Option.getD_some, redux_of (g := fun q => if q = 0 then 1 else 0) fun q => ?_, fold_ones]
    obtain ⟨n, hsay, g3⟩ := g2 q
    obtain ⟨ρu, e1, e2⟩ := mate (by simp) (by omega) (by rw [line639.1]; rfl) hsay
    rw [g3, e1]
    simp only [Term.eval, e2, op_ne, op_sel, lane0]
    by_cases hq : q = 0
    · subst hq
      simp only [Fin.val_zero, ite_true]
      rw [ite_eq_left (show N (W.ρ t i 105632) % 2 ^ 32 ≠ 0 % 2 ^ 32 by omega)]; rfl
    · have : q.val ≠ 0 := fun h => hq (Fin.ext h)
      simp only [this, hq, ite_false]; rfl
  · obtain ⟨m1, m2, m3, m4⟩ := ans_seen W hi hpc (q := 640) (hh.trans (by decide)) (by omega)
    obtain ⟨ins, g1, g2⟩ := sum_all m1 (hp.mono m2.le) (hp _ m2) (by rw [m3]; exact line640.1) (by rw [m3]; exact line640.2)
    rw [show (5220 : Nat) = ans 640 0 from rfl, m4 0 (by decide), line640.1]
    change ((W.st t (i - (p - 640) + 1)).regs 477).getD 0 = _
    rw [g1, Option.getD_some, redux_of (g := fun q => if q = 0 then N (W.ρ t i 105632) else 4294967295) fun q => ?_, fold_min (by omega)]
    obtain ⟨n, hsay, g3⟩ := g2 q
    obtain ⟨ρu, e1, e2⟩ := mate (by simp) (by omega) (by rw [line640.1]; rfl) hsay
    rw [g3, e1]
    simp only [Term.eval, e2, op_eq, op_sel, lane0]
    by_cases hq : q = 0
    · subst hq
      simp only [Fin.val_zero, ite_true]
      rw [ite_eq_right (show ¬N (W.ρ t i 105632) % 2 ^ 32 = 0 % 2 ^ 32 by omega), ite_eq_left rfl, Nat.mod_eq_of_lt (by omega)]
    · have : q.val ≠ 0 := fun h => hq (Fin.ext h)
      simp only [this, hq, ite_false]; rfl
  · obtain ⟨m1, m2, m3, m4⟩ := ans_seen W hi hpc (q := 649) (hh.trans (by decide)) (by omega)
    obtain ⟨ins, g1, g2⟩ := vote_all m1 (hp.mono m2.le) (hp _ m2) (by rw [m3]; exact line649.1) (by rw [m3]; exact line649.2)
    rw [show (5292 : Nat) = ans 649 0 from rfl, m4 0 (by decide), line649.1]
    change ((W.st t (i - (p - 649) + 1)).regs 485).getD 0 = _
    rw [g1, Option.getD_some, ballot_is 0 fun q => ?_]
    · rfl
    obtain ⟨n, hsay, g3⟩ := g2 q
    obtain ⟨ρu, e1, e2⟩ := mate (by simp) (by omega) (by rw [line649.1]; rfl) hsay
    rw [g3, e1]
    simp only [Term.eval, e2, op_ne, lane0]
    by_cases hq : q = 0
    · subst hq
      simp only [Fin.val_zero, ite_true]
      rw [ite_eq_left (show N (W.ρ t i 105632) % 2 ^ 32 ≠ 0 % 2 ^ 32 by omega)]; rfl
    · have : q.val ≠ 0 := fun h => hq (Fin.ext h)
      simp only [this, hq, ite_false]; rfl

/-- **The loop of the places goes round once.** -/
theorem places (TN : Totals W N) : ∀ (n : Nat) (t : Thread k) (i : Nat), (W.st t i).meets ≤ n → i < (W.runs t).length → W.Past t i → (W.pc t i = 634 ∨ within [(635, 678), (5924, 5929)] (W.pc t i) = true) → W.pc t i < 678 ∧ KG N (ln t) (W.ρ t i) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro t i
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  intro hm hi hp hr
  have T := W.way t
  obtain ⟨-, -, -, -, -, -, p7, p8, -⟩ := pull_heads
  -- at the head
  have head : ∀ j ≤ i, W.pc t j = 634 → KG N (ln t) (W.ρ t j) := fun j hji hK => by
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := by
      cases j with
      | zero => exact absurd (T.pc0.symm.trans hK) (by decide)
      | succ m => exact ⟨m, rfl⟩
    have hm' : m < (W.runs t).length := by omega
    have hpr := came_from W hm' hK (by decide) (by decide +kernel)
    rw [p7] at hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with h | h
    · obtain ⟨g1, g⟩ := at_head W hm'.le h (by decide) (show headOf 633 = 630 by exact pull_heads.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1) (by decide)
      have K := scan_ok TN.toLanes (m - (633 - 630)) (by omega) (hp.mono (by omega))
      have h15 := K.e (by rw [g1]; decide)
      obtain ⟨d1, d2, d3, d4⟩ := K.d (by rw [g1]; decide) h15
      have hg := K.g g1 TN.whole
      have hc := cum_le N TN.small (W.ρ t (m - (633 - 630)) 105632 + 1) (by omega)
      have e0 : W.ρ t (m + 1) 105632 = W.ρ t m 105632 := stays W hm' (by decide) (List.all_eq_true.1 own416 _ (by simp)) (by rw [hK]; decide)
      have e1 : W.ρ t (m + 1) 109984 = 0 := edge_far W hm' h hK rfl pull5.2.2.2.2.1 rfl
      have e2 := edge_far W hm' h hK rfl pull5.2.2.2.2.2.1 (by decide)
      have e3 := edge_far W hm' h hK rfl pull5.2.2.2.2.2.2.1 (by decide)
      have f1 := g 105121 (.inl (by decide)); have f2 := g 105634 (.inl (by decide)); have f3 := g 105632 (.inl (by decide)); have f4 := g 109729 (.inl (by decide))
      simp only [Term.eval, op_mov] at e2 e3
      rw [f1, f2, op_sub _ _ _ d1] at e3
      rw [f4, hg] at e2
      exact ⟨by rw [e0, f3]; exact h15, e1, by rw [e2, e0, f3], by rw [e3, e0, f3]; omega⟩
    · exfalso
      have hmo := T.mono T.code T.small (i := m) (j := i) (by omega) hi.le
      have := (ih m (by omega) (by omega) hm' (hp.mono (by omega)) (.inr (by rw [h]; decide))).1
      rw [h] at this; revert this; decide
  -- behind it
  have low : ∀ j ≤ i, 634 ≤ W.pc t j → W.pc t j < 678 → KG N (ln t) (W.ρ t j) := fun j hji h1 h2 => by
    rcases Nat.lt_or_eq_of_le h1 with h1 | h1
    swap
    · exact head j hji h1.symm
    obtain ⟨j0, g1, g2, g3⟩ := T.since_dom pull_doms.2.2.1 (i := j) (by omega) (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact .inl ⟨h1, h2⟩) (by change W.pc t j < len; unfold len; omega)
    have G := head j0 (by omega) g2
    have kk : ∀ v ∈ [105632, 109984, 109985, 109986], W.ρ t j v = W.ρ t j0 v := fun v hv => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl
      · exact held_own W (H := 416) (by simp) g1.le (by omega) g3 (by decide)
      · exact held_own W (H := 634) (by simp) g1.le (by omega) g3 (by decide)
      · exact held_own W (H := 634) (by simp) g1.le (by omega) g3 (by decide)
      · exact held_own W (H := 634) (by simp) g1.le (by omega) g3 (by decide)
    exact ⟨by rw [kk _ (by simp)]; exact G.e, by rw [kk _ (by simp)]; exact G.a, by rw [kk _ (by simp), kk _ (by simp)]; exact G.b, by rw [kk _ (by simp), kk _ (by simp)]; exact G.c⟩
  by_cases hlow : W.pc t i < 678
  · refine ⟨hlow, low i le_rfl ?_ hlow⟩
    rcases hr with h | h
    · omega
    · simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h; omega
  · exfalso
    have hr : 5924 ≤ W.pc t i ∧ W.pc t i < 5929 := by
      rcases hr with h | h
      · omega
      · simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h; omega
    obtain ⟨j, hji, hK⟩ : ∃ j ≤ i, W.pc t j = 5924 := by
      rcases Nat.lt_or_eq_of_le hr.1 with h | h
      · obtain ⟨j0, g1, g2, -⟩ := T.since_dom pull_doms.2.2.2 hi.le (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact ⟨h, hr.2⟩) (T.pc_lt hi)
        exact ⟨j0, g1.le, g2⟩
      · exact ⟨i, le_rfl, h.symm⟩
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := by
      cases j with
      | zero => exact absurd (T.pc0.symm.trans hK) (by decide)
      | succ m => exact ⟨m, rfl⟩
    have hm' : m < (W.runs t).length := by omega
    have hpr := came_from W hm' hK (by decide) (by decide +kernel)
    rw [p8, List.mem_singleton] at hpr
    have G := low m (by omega) (by rw [hpr]; decide) (by rw [hpr]; decide)
    have hmo := T.mono T.code T.small (i := m) (j := i) (by omega) hi.le
    obtain ⟨s1, s2, -⟩ := sums639 TN hm' (hp.mono (by omega)) hpr (by decide) (by decide) G fun u i' h1 h2 h3 h4 => by
      refine (ihn _ (h1.trans_le (hmo.trans hm)) u i' le_rfl h2 h3 (.inr ?_)).2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
      rcases h4 with h4 | h4 | h4 <;> rw [h4] <;> decide
    have hb := (took_br hm' hpr pull_tests.2.2.2.2.2.2.2.1 pull_tests.2.2.2.2.2.2.2.2).1 (by rw [hK]; decide)
    simp only [Term.eval, op_ge, op_mul, s1, s2] at hb
    have := G.c
    have := TN.each _ (show W.ρ t m 105632 < 16 from Nat.lt_succ_of_le G.e)
    rw [ite_eq_right (by omega)] at hb; exact hb rfl

/-- **The word that a lane waits for is its place's in the table of rows.** -/
theorem poll663 (TN : Totals W N) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 663) :
    ∃ e ≤ 15, ∃ s < N e, addrT.eval (W.ρ t i) = bufA k + 21140224 + 4 * (17280 * e + s) := by
  have G := (places TN _ t i le_rfl hi hp (.inr (by rw [hpc]; decide))).2
  have hh : headOf 663 ≤ 634 := line663.2.2.1.le
  have hNe := TN.each _ (show W.ρ t i 105632 < 16 from Nat.lt_succ_of_le G.e)
  have hc := G.c
  obtain ⟨s1, s2, s3⟩ := sums639 TN hi hp hpc (by decide) (by decide) G fun u i' h1 h2 h3 h4 => by
    refine (places TN _ u i' le_rfl h2 h3 (.inr ?_)).2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h4
    rcases h4 with h4 | h4 | h4 <;> rw [h4] <;> decide
  have s3 := s3 (by decide)
  have hh' : ∀ {q}, 634 ≤ q → headOf 663 ≤ q := fun h => hh.trans h
  -- the quotient
  have q645 : W.ρ t i 5260 = W.ρ t i 109986 := by
    obtain ⟨m1, m2, m3, m4⟩ := ans_seen W hi hpc (q := 645) (hh' (by decide)) (by decide)
    obtain ⟨n', vs, g1, g2, g3⟩ := alu_gives m1 (hp.mono m2.le) (by rw [m3]; exact line645.1)
    have Nx := W.nx (List.getElem?_eq_getElem m1)
    have v1 := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .reg 470) (by rw [show (W.st t _).pc = 645 from m3]; exact line645.2.1)
    have v2 := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .reg 476) (by rw [show (W.st t _).pc = 645 from m3]; exact line645.2.2)
    simp only [List.mapM_cons, List.mapM_nil, v1, v2, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at g2
    have k1 : W.ρ t i 109986 = W.ρ t (i - (663 - 645)) 109986 := (W.way t).still' (q := 645) hi.le hpc (by decide) (hh' (by decide)) (by decide) (t := .var 109986) (by decide)
    have k2 : W.ρ t i 5212 = W.ρ t (i - (663 - 645)) 5212 := (W.way t).still' (q := 645) hi.le hpc (by decide) (hh' (by decide)) (by decide) (t := .var 5212) (by decide)
    rw [← g2] at g3
    simp only [Term.eval, ← k1, ← k2, s1] at g3
    have := div_is g3 (by decide)
    rw [show (5260 : Nat) = ans 645 0 from rfl, m4 0 (by decide), line645.1]
    change ((W.st t (i - (663 - 645) + 1)).regs 481).getD 0 = _
    rw [g1, Option.getD_some, this, show 1 % 2 ^ 32 = 1 by rfl, Nat.div_one, Nat.mod_eq_of_lt (by omega), k1]
  have zero : AluOp.apply (.sub 32) [W.ρ t i 109986, AluOp.apply (.mulLo 32) [W.ρ t i 5260, W.ρ t i 5212]] = 0 := by
    rw [q645, s1, op_mul, Nat.mul_one, Nat.mod_eq_of_lt (by omega), op_sub _ _ _ le_rfl, Nat.sub_self]; rfl
  have q653 : W.ρ t i 5324 = 0 := by
    obtain ⟨m1, m2, m3, m4⟩ := ans_seen W hi hpc (q := 653) (hh' (by decide)) (by decide)
    obtain ⟨n', vs, g1, g2, g3⟩ := alu_gives m1 (hp.mono m2.le) (by rw [m3]; exact line653.1)
    have Nx := W.nx (List.getElem?_eq_getElem m1)
    have v1 := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .reg 485) (by rw [show (W.st t _).pc = 653 from m3]; exact line653.2.1)
    have v2 := rd_ok Nx.win Nx.lt32 Nx.on.2 (a := .reg 488) (by rw [show (W.st t _).pc = 653 from m3]; exact line653.2.2)
    have v0 : (W.st t (i - (663 - 653))).val (env k d t) (.imm 0) = some 0 := rfl
    simp only [List.mapM_cons, List.mapM_nil, v0, v1, v2, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at g2
    have kk : ∀ v ∈ [109986, 5260, 5212, 5292], W.ρ t i v = W.ρ t (i - (663 - 653)) v := fun v hv =>
      (W.way t).still' (q := 653) hi.le hpc (by decide) (hh' (by decide)) (by decide) (t := .var v) (by revert v; decide)
    rw [← g2] at g3
    simp only [Term.eval, ← kk 109986 (by simp), ← kk 5260 (by simp), ← kk 5212 (by simp), ← kk 5292 (by simp), s3, zero, op_add] at g3
    rw [show (5324 : Nat) = ans 653 0 from rfl, m4 0 (by decide), line653.1]
    change ((W.st t (i - (663 - 653) + 1)).regs 489).getD 0 = _
    rw [g1, Option.getD_some]; exact fns_one g3
  refine ⟨_, G.e, _, hc, ?_⟩
  have hb := buf hi.le hp (by rw [hpc]; decide) (by rw [hpc]; decide)
  have hB := (buf_room W).2.1
  rw [addrT, show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval]
  simp only [seatT, Term.eval, zero, q653, s3, popc_one, G.a, op_sel, op_lt, op_add, op_mad, op_wide32, hb, q645]
  simp only [ite_self]
  exact addr_num G.e (hc.trans_le hNe) hB
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.poll663
