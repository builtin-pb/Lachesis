import Kernels.MegaMoe.Owed

/-! # The expert that a lane of the first part fetches for

A lane goes through the experts, from the one it stands at, until its place is before the next one's end. So the expert is below 16, or 16 at the end. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- From the test on, the expert is below 16. -/
def expF : List (Nat × List (Nat × Iv)) := [616, 629, 630, 634, 678, 701, 717, 728, 736, 764, 779, 806, 825, 845, 846, 849, 5924].map fun h => (h, [(105632, ⟨0, 0, 15, 1, 0⟩)])
def expB : List (Nat × Iv) := [105632, 105130, 105376, 105122].map fun v => (v, ⟨0, 0, 4294967295, 1, 0⟩)
theorem expF_ok : (expF.all fun x => factOk expF (expB ++ []) x) = true := by decide +kernel
theorem expB_ok : (expB.all fun x => rangeOk expF (expB ++ []) x) = true := by decide +kernel

theorem edge394 : (105122, some (Term.lit 4294967295)) ∈ edge 394 395 ∧ (105130, some (Term.lit 4294967295)) ∈ edge 394 395 ∧ (105128, some (Term.lit 0)) ∈ edge 394 395 := by decide +kernel
theorem edge851 : (105122, some (Term.unary .mov (.var 105632))) ∈ edge 851 395 ∧ (105130, some (Term.var 105632)) ∈ edge 851 395 := by decide +kernel
theorem edge398 : (105376, some (Term.unary .mov (.var 105122))) ∈ edge 398 399 ∧ (105376, some (Term.binary (.add 32) (.var 105376) (.lit 1))) ∈ edge 415 399 := by decide +kernel
theorem edge416 : (105632, some (Term.var 105130)) ∈ edge 396 416 ∧ (105632, some (Term.binary (.add 32) (.var 105376) (.lit 1))) ∈ edge 402 416 ∧ (105632, some (Term.binary (.add 32) (.var 105376) (.lit 1))) ∈ edge 415 416 := by decide +kernel
theorem preds_exp : predT 395 = [394, 851] ∧ predT 399 = [398, 415] ∧ predT 416 = [396, 402, 415] := by decide +kernel
theorem line396 : line 396 = (some (295, true), .bra 416) ∧ look (bankAt 396) 295 = some (.binary (.setp .lt 32 false) (.var 105121) (.var 105128)) := by decide +kernel
theorem line402 : line 402 = (some (297, true), .bra 416) ∧ look (bankAt 402) 297 = some (.binary (.setp .gt 32 false) (.binary (.add 32) (.var 105376) (.lit 1)) (.lit 15)) := by decide +kernel

namespace World
theorem exp_low {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : headOf (W.pc t i) ∈ [616, 629, 630, 634, 678, 701, 717, 728, 736, 764, 779, 806, 825, 845, 846, 849, 5924]) (hl : W.pc t i < len) : W.ρ t i 105632 ≤ 15 := by
  have K := (wide (F := expF) (T := expB) (G := []) expF_ok expB_ok rfl hi hp (fun _ _ x hx => by cases hx)).2 hl
  have hm : (105632, (⟨0, 0, 15, 1, 0⟩ : Iv)) ∈ factsAt expF (W.pc t i) := by
    have key : ∀ q ∈ [616, 629, 630, 634, 678, 701, 717, 728, 736, 764, 779, 806, 825, 845, 846, 849, 5924], ∀ x, headOf x = q → (105632, (⟨0, 0, 15, 1, 0⟩ : Iv)) ∈ factsAt expF x := by
      have h : ∀ q ∈ [616, 629, 630, 634, 678, 701, 717, 728, 736, 764, 779, 806, 825, 845, 846, 849, 5924], (105632, (⟨0, 0, 15, 1, 0⟩ : Iv)) ∈ (match expF.find? fun x => Nat.beq x.1 q with | some x => x.2 | none => []) := by decide +kernel
      intro q hq x hx
      unfold factsAt; rw [hx]; exact h q hq
    exact key _ h _ rfl
  obtain ⟨y, e, -, g, -⟩ := K _ hm
  have e : W.ρ t i 105632 = 0 + y := e
  rw [e, Nat.zero_add]; exact g

/-- What a lane stands at on coming to the scan. -/
theorem at395 {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 395) : (W.ρ t i 105122 = 4294967295 ∨ W.ρ t i 105122 ≤ 15) ∧ (W.ρ t i 105128 = 0 ∨ W.ρ t i 105130 ≤ 15) := by
  refine head_inv W (R := fun i => W.Past t i → (W.ρ t i 105122 = 4294967295 ∨ W.ρ t i 105122 ≤ 15) ∧ (W.ρ t i 105128 = 0 ∨ W.ρ t i 105130 ≤ 15)) (by decide) (by decide) (by decide +kernel) (fun j hj hq hpr ih hp => ?_) hi hpc hp
  rw [preds_exp.1] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  have hpj := hp.mono (Nat.le_succ j)
  rcases hpr with h | h
  · have e1 := edge_far W hj h hq rfl edge394.1 rfl
    have e2 := edge_far W hj h hq rfl edge394.2.2 rfl
    exact ⟨.inl e1, .inl e2⟩
  · have e1 := edge_far W hj h hq rfl edge851.1 (by decide)
    have e2 := edge_far W hj h hq rfl edge851.2 (by decide)
    have := exp_low hj.le hpj (by rw [h]; decide +kernel) (by rw [h]; decide)
    simp only [Term.eval, op_mov] at e1
    exact ⟨.inr (by rw [e1]; omega), .inr (by rw [e2]; exact this)⟩

/-- A number of a head's own that a line of its block sees. -/
theorem from_head (W : World k d C) {t : Thread k} {i p q v : Nat} (hi : i ≤ (W.runs t).length) (hp : W.pc t i = p) (hl : p < len) (h1 : headOf p = q) (h2 : q < p) (hv : 100000 ≤ v ∨ v < ans q 0) : ∃ m < i, W.pc t m = q ∧ W.ρ t i v = W.ρ t m v := by
  obtain ⟨h3, h4⟩ := at_head W hi hp hl h1 h2
  have := (W.way t).at_ (q := q) hi hp hl h1.le h2
  exact ⟨_, by omega, h3, h4 v hv⟩

/-- **The expert is 16 at most.** -/
theorem at399 {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (hpc : W.pc t i = 399) : W.ρ t i 105376 = 4294967295 ∨ W.ρ t i 105376 ≤ 15 := by
  refine head_inv W (R := fun i => W.Past t i → W.ρ t i 105376 = 4294967295 ∨ W.ρ t i 105376 ≤ 15) (by decide) (by decide) (by decide +kernel) (fun j hj hq hpr ih hp => ?_) hi hpc hp
  rw [preds_exp.2.1] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  have hpj := hp.mono (Nat.le_succ j)
  rcases hpr with h | h
  · have e1 := edge_far W hj h hq rfl edge398.1 (by decide)
    simp only [Term.eval, op_mov] at e1
    obtain ⟨m, hm, h1, h2⟩ := from_head W (v := 105122) hj.le h (by decide) (q := 395) (by decide +kernel) (by decide) (.inl (by decide))
    have := (at395 (by omega) (hpj.mono (by omega)) h1).1
    rw [e1, h2]; omega
  · have e1 := edge_far W hj h hq rfl edge398.2 (by decide)
    have h1 := (W.way t).passed1 (i := j) (p := 415) (q := 402) (r := 297) (u := 416) hj.le h (by decide) (by decide +kernel) (by decide) line402.1 line402.2 (by decide)
    simp only [Term.eval, op_add, op_gt] at h1 e1
    rw [e1]
    split at h1
    · cases h1
    · right; omega

theorem exp_at {t : Thread k} {j : Nat} (hj : j < (W.runs t).length) (hp : W.Past t (j + 1)) (hpc : W.pc t (j + 1) = 416) : W.ρ t (j + 1) 105632 ≤ 16 := by
  have hpr : W.pc t j ∈ predT 416 := by
    have h1 := ((W.way t).came hj (by change W.pc t (j + 1) < len; rw [hpc]; decide)).2
    change W.pc t j ∈ (match cutOf (W.pc t (j + 1)) with | some _ => predT (W.pc t (j + 1)) | none => [W.pc t (j + 1) - 1]) at h1
    rw [hpc] at h1
    obtain ⟨B, hB⟩ := Option.isSome_iff_exists.1 (show (cutOf 416).isSome by decide +kernel)
    rw [hB] at h1; exact h1
  rw [preds_exp.2.2] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  have hpj := hp.mono (Nat.le_succ j)
  have step : ∀ {p}, W.pc t j = p → headOf p = 399 → 399 < p → p < len → (105632, some (Term.binary (.add 32) (.var 105376) (.lit 1))) ∈ edge p 416 → (Term.binary (.add 32) (.var 105376) (.lit 1)).avoids (ans p 0) (ans p 8) = true → W.ρ t (j + 1) 105632 ≤ 16 := fun {p} h h1 h2 h3 h4 h5 => by
    have e1 := edge_far W hj h hpc rfl h4 h5
    obtain ⟨m, hm, g1, g2⟩ := from_head W (v := 105376) hj.le h h3 h1 h2 (.inl (by decide))
    have := at399 (by omega) (hpj.mono (by omega)) g1
    simp only [Term.eval, op_add] at e1
    rw [e1, g2]; omega
  rcases hpr with h | h | h
  · have e1 : W.ρ t (j + 1) 105632 = W.ρ t j 105130 := edge_far W hj h hpc rfl edge416.1 (by decide)
    obtain ⟨g1, g⟩ := at_head W hj.le h (by decide) (show headOf 396 = 395 by decide +kernel) (by decide)
    have g2 := g 105130 (.inl (by decide))
    have g3 := g 105128 (.inl (by decide))
    have hb := (took_br hj h line396.1 line396.2).1 (by rw [hpc]; decide)
    simp only [Term.eval, op_lt] at hb
    have h6 : W.ρ t j 105121 % 2 ^ 32 < W.ρ t j 105128 % 2 ^ 32 := by
      by_contra h6; rw [ite_eq_right h6] at hb; exact hb rfl
    rcases (at395 (by omega) (hpj.mono (by omega)) g1).2 with h5 | h5
    · rw [g3, h5] at h6; omega
    · rw [e1, g2]; exact h5.trans (by decide)
  · exact step h (by decide +kernel) (by decide) (by decide) edge416.2.1 (by decide)
  · exact step h (by decide +kernel) (by decide) (by decide) edge416.2.2 (by decide)

/-- **What the first part is told by the table of rows**: the word that a lane waits for is a row, and one more. -/
def RowWord (W : World k d C) : Prop := ∀ (t : Thread k) (i : Nat), i < (W.runs t).length → W.Past t (i + 1) → W.pc t i = 663 → 1 ≤ W.ρ t (i + 1) 5404 ∧ W.ρ t (i + 1) 5404 ≤ 17280

/-- The row that a lane fetches. -/
def rowG : List (Nat × Iv) := [(105127, ⟨0, 0, 17279, 1, 0⟩), (110243, ⟨0, 0, 17279, 1, 0⟩)]
theorem rowG_ok : (rowG.all givenOk) = true := by decide +kernel
theorem rowE : predT 678 = [656, 677] ∧ (105127, some (Term.lit 0)) ∈ edge 394 395 ∧ (105127, some (Term.var 110243)) ∈ edge 851 395 ∧ (110243, some (Term.var 105127)) ∈ edge 656 678 ∧ (110243, some (Term.binary (.add 32) (.var 5404) (.lit 4294967295))) ∈ edge 677 678 := by decide +kernel

theorem came_from (W : World k d C) {t : Thread k} {j q : Nat} (hj : j < (W.runs t).length) (hpc : W.pc t (j + 1) = q) (hq : q < len) (hc : (cutOf q).isSome) : W.pc t j ∈ predT q := by
  have h1 := ((W.way t).came hj (by change W.pc t (j + 1) < len; rw [hpc]; exact hq)).2
  change W.pc t j ∈ (match cutOf (W.pc t (j + 1)) with | some _ => predT (W.pc t (j + 1)) | none => [W.pc t (j + 1) - 1]) at h1
  rw [hpc] at h1
  obtain ⟨B, hB⟩ := Option.isSome_iff_exists.1 hc
  rw [hB] at h1; exact h1

theorem row_given (R : RowWord W) {t : Thread k} : ∀ i ≤ (W.runs t).length, W.Past t i → Given W rowG t i := by
  intro i
  induction i with
  | zero => intro _ _ j hj; omega
  | succ i ih =>
    intro hi hp j hj x hx hne
    by_cases hji : j < i
    · exact ih (by omega) (hp.mono (by omega)) j hji x hx hne
    obtain rfl : j = i := by omega
    have hil : j < (W.runs t).length := by omega
    have hpj : W.Past t j := hp.mono (by omega)
    have K := (wide (F := []) (T := []) rfl rfl rowG_ok (by omega) hpj (ih (by omega) hpj)).1
    have K' : ∀ v, (v, (⟨0, 0, 17279, 1, 0⟩ : Iv)) ∈ rowG → W.ρ t j v ≤ 17279 := fun v hv => by
      obtain ⟨y, e, -, g, -⟩ := K _ (List.mem_append_right _ hv)
      have e : W.ρ t j v = 0 + y := e
      rw [e, Nat.zero_add]; exact g
    simp only [rowG, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · have hq := head_change W hil (v := 105127) (q := 395) (by decide) (by decide +kernel) hne
      have hpr := came_from W hil hq (by decide) (by decide +kernel)
      rw [preds_exp.1] at hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with h | h
      · have e1 := edge_far W hil h hq rfl rowE.2.1 rfl
        change InIv _ (W.ρ t (j + 1) 105127) _
        rw [e1]; exact num_ok W (Nat.zero_le _)
      · have e1 : W.ρ t (j + 1) 105127 = W.ρ t j 110243 := edge_far W hil h hq rfl rowE.2.2.1 (by decide)
        change InIv _ (W.ρ t (j + 1) 105127) _
        rw [e1]; exact num_ok W (K' _ (by simp [rowG]))
    · have hq := head_change W hil (v := 110243) (q := 678) (by decide) (by decide +kernel) hne
      have hpr := came_from W hil hq (by decide) (by decide +kernel)
      rw [rowE.1] at hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      change InIv _ (W.ρ t (j + 1) 110243) _
      rcases hpr with h | h
      · have e1 : W.ρ t (j + 1) 110243 = W.ρ t j 105127 := edge_far W hil h hq rfl rowE.2.2.2.1 (by decide)
        rw [e1]; exact num_ok W (K' _ (by simp [rowG]))
      · have e1 := edge_far W hil h hq rfl rowE.2.2.2.2 (by decide)
        simp only [Term.eval, op_add] at e1
        obtain ⟨m1, m2, m3, m4⟩ := (W.way t).at_ (q := 663) hil.le h (by decide) (by decide +kernel) (by decide)
        have s1 := (W.way t).still' (q := 664) hil.le h (by decide) (by decide +kernel) (by decide) (t := .var 5404) (by decide)
        have r1 := R t (j - (677 - 663)) m3 (hpj.mono (by omega)) m2
        have e2 : W.ρ t j 5404 = W.ρ t (j - (677 - 663) + 1) 5404 := by
          rw [show j - (677 - 663) + 1 = j - (677 - 664) by omega]; exact s1
        rw [← e2] at r1
        rw [e1]; exact num_ok W (by omega)
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.row_given
