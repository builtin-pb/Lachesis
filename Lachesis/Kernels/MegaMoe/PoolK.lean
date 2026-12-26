import Kernels.MegaMoe.StageB
import Kernels.MegaMoe.Short2

/-! # Which maps the tokens' loader names, by its task's kind -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

/-- A choice by the task's kind: tests of 1, 2 and 3 from line `A` on, and the number `v` that the lines behind them give, `v1` or `v2`, at line `A + 10`. -/
def choiceOk (A rA rB rD v v1 v2 : Nat) : Bool :=
  let x := Term.var 11132
  let eq (n : Nat) := Term.binary (.setp .eq 32 false) x (.lit n)
  decide (predT (A + 10) = [A, A + 6, A + 8, A + 9]) && decide (predT (A + 9) = [A + 2]) && decide (predT (A + 7) = [A + 5]) && (cutOf (A + 10)).isSome && (cutOf (A + 9)).isSome && (cutOf (A + 7)).isSome && Nat.beq (headOf (A + 8)) (A + 7) &&
    sets A (A + 10) v (.lit v1) && sets (A + 9) (A + 10) v (.lit v2) && passOk (A + 6) (A + 5) rD (A + 7) (.binary (.setp .ne 32 false) x (.lit 3)) && passOk (A + 5) (A + 2) rB (A + 9) (eq 2) && passOk (A + 5) A rA (A + 10) (eq 1) &&
    backOk A rA (A + 10) (eq 1) && backOk (A + 2) rB (A + 9) (eq 2) && Nat.ble 1383 A && Nat.blt A 5000
theorem choices : choiceOk 1392 1067 1069 1070 122016 1310720 2621440 = true ∧ choiceOk 1413 1078 1080 1081 123040 1572864 2883584 = true := by decide +kernel

theorem not_eq1 {a b : Nat} (h : (if a % 2 ^ 32 = b % 2 ^ 32 then 1 else 0) ≠ 0) : a % 2 ^ 32 = b % 2 ^ 32 := by by_contra hc; rw [ite_eq_right hc] at h; exact h rfl

namespace World
/-- **What a choice gives.** -/
theorem choice {A rA rB rD v v1 v2 : Nat} (ok : choiceOk A rA rB rD v v1 v2 = true) {t : Thread k} {j : Nat} (hj : j < (W.runs t).length) (hq : W.pc t (j + 1) = A + 10) (hx : W.ρ t j 11132 = 1 ∨ W.ρ t j 11132 = 2) :
    W.ρ t (j + 1) v = if W.ρ t j 11132 = 1 then v1 else v2 := by
  have T := W.way t
  unfold choiceOk at ok
  simp only [Bool.and_eq_true, decide_eq_true_eq, Nat.beq_eq, ble_dec, blt_dec] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩, h14⟩, h15⟩, h16⟩ := ok
  have hl : ∀ {n}, n ≤ 10 → A + n < len := fun h => by unfold len; omega
  have keep : ∀ {m}, m < (W.runs t).length → 1383 ≤ W.pc t m → W.ρ t (m + 1) 11132 = W.ρ t m 11132 := fun hm h => keep_ans W hm (by decide) (.inl (by unfold ans; omega))
  have back : ∀ {m}, m ≤ j → ∀ {q}, q ≠ 0 → W.pc t m = q → ∃ m', m = m' + 1 := fun {m} _ {q} h0 h => by
    cases m with
    | zero => exact absurd (T.pc0.symm.trans h).symm h0
    | succ m => exact ⟨m, rfl⟩
  have hpr := came_from W hj hq (hl (by decide)) h4
  rw [h1] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with h | h | h | h
  · have := back_ok h13 hj h hq
    simp only [Term.eval, op_eq] at this
    have := not_eq1 this
    have e : W.ρ t j 11132 = 1 := by omega
    rw [ite_eq_left e, T.set (i := j) hj h hq h8 rfl]; rfl
  · -- it would be kind 3
    exfalso
    have := pass_ok h10 hj.le h
    simp only [Term.eval, op_ne] at this
    rcases hx with e | e <;> rw [e] at this <;> exact absurd this (by decide)
  · exfalso
    obtain ⟨g1, g2⟩ := at_head W hj.le h (hl (by decide)) h7 (by omega)
    obtain ⟨m, hm⟩ := back (Nat.sub_le ..) (by omega) g1
    have g3 := g2 11132 (.inr (by unfold ans; omega))
    rw [hm] at g1 g3
    have hml : m < (W.runs t).length := by omega
    have hpr := came_from W hml g1 (hl (by decide)) h6
    rw [h3, List.mem_singleton] at hpr
    rw [keep hml (by omega)] at g3
    have c1 := pass_ok h12 hml.le hpr
    have c2 := pass_ok h11 hml.le hpr
    simp only [Term.eval, op_eq, ← g3] at c1 c2
    rcases hx with e | e <;> rw [e] at c1 c2
    · exact absurd c1 (by decide)
    · exact absurd c2 (by decide)
  · obtain ⟨m, rfl⟩ := back le_rfl (by omega) h
    have hml : m < (W.runs t).length := by omega
    have hpr := came_from W hml h (hl (by decide)) h5
    rw [h2, List.mem_singleton] at hpr
    have := back_ok h14 hml hpr h
    simp only [Term.eval, op_eq] at this
    have := not_eq1 this
    have e : W.ρ t (m + 1) 11132 = 2 := by rw [keep hml (by omega)] at hx ⊢; omega
    rw [e, T.set (i := m + 1) hj h hq h9 rfl]; rfl

theorem held_heads : ((List.range len).all fun p => !ownBy p 122016 || Nat.beq p 1402) = true ∧ ((List.range len).all fun p => !ownBy p 123040 || Nat.beq p 1423) = true ∧ ((List.range len).all fun p => !ownBy p 122272 || Nat.beq p 1411) = true ∧
    domOk 1423 [(1424, 1534)] = true ∧ domOk 1411 [(1412, 1534)] = true ∧ domOk 1402 [(1403, 1411)] = true := by decide +kernel

/-- What a thread behind head `H` has of the numbers that it had there. -/
theorem behind_head {t : Thread k} {i H v a b : Nat} (hD : domOk H [(a, b)] = true) (hH : ((List.range len).all fun p => !ownBy p v || Nat.beq p H) = true) (h0 : 1400 < H ∧ H < a) (hv : 100000 ≤ v) (hi : i < (W.runs t).length) (h : a ≤ W.pc t i ∧ W.pc t i < b) :
    ∃ m < i, W.pc t (m + 1) = H ∧ m + 1 < i ∧ W.ρ t i v = W.ρ t (m + 1) v ∧ (1383 ≤ W.pc t m → W.ρ t i 11132 = W.ρ t m 11132 ∧ W.ρ t i (ans 1383 0) = W.ρ t (m + 1) (ans 1383 0)) := by
  have T := W.way t
  have rg : ∀ {q}, within [(a, b)] q = true ↔ a ≤ q ∧ q < b := fun {q} => by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]
  obtain ⟨j, h1, h2, h3⟩ := T.since_dom hD hi.le (rg.2 h) (T.pc_lt hi)
  have h2 : W.pc t j = H := h2
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := by
    cases j with
    | zero => exact absurd (T.pc0.symm.trans h2) (by omega)
    | succ m => exact ⟨m, rfl⟩
  have h3 : ∀ q, m + 1 < q → q ≤ i → a ≤ W.pc t q ∧ W.pc t q < b := fun q g1 g2 => rg.1 (h3 q g1 g2)
  refine ⟨m, by omega, h2, h1, ?_, fun hm => ⟨?_, ?_⟩⟩
  · exact T.hold (H := H) (fun q hq ho => by have := List.all_eq_true.1 hH q (List.mem_range.2 hq); rw [ho] at this; simpa using this) hv h1.le hi.le fun q g1 g2 g3 => by
      have := h3 q g1 g2; change W.pc t q = H at g3; omega
  · exact T.hold_ans (K := 1379) (k := 0) (by decide) (by decide) (by omega) hi.le fun q g1 g2 g3 => by
      change W.pc t q = 1379 at g3
      rcases (show q = m ∨ q = m + 1 ∨ m + 1 < q by omega) with rfl | rfl | g4
      · omega
      · omega
      · have := h3 q g4 g2.le; omega
  · exact T.hold_ans (K := 1383) (k := 0) (by decide) (by decide) h1.le hi.le fun q g1 g2 g3 => by
      change W.pc t q = 1383 at g3
      rcases (show q = m + 1 ∨ m + 1 < q by omega) with rfl | g4
      · omega
      · have := h3 q g4 g2.le; omega

/-- **The maps of a task of the first kind, and of the second**: of the pool and its scales, and of the numbers between the products and theirs. -/
theorem loader_map (TN : Totals W N) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 1424 ≤ W.pc t i ∧ W.pc t i < 1534) :
    (W.ρ t i 11132 = 1 ∨ W.ρ t i 11132 = 2) ∧ W.ρ t i 123040 = (if W.ρ t i 11132 = 1 then 1572864 else 2883584) ∧
      (W.ρ t i 122272 = (if W.ρ t i 11132 = 1 then 1310720 else 2621440) ∨ ∃ q < 14, (W.ρ t i (ans 1383 0) + 15) / 16 = q + 1 ∧ W.ρ t i 122272 = 6029312 + 128 * (14 * (W.ρ t i 11132 - 1) + q)) := by
  have T := W.way t
  obtain ⟨c1, c2⟩ := choices
  obtain ⟨o1, o2, o3, d1, d2, d3⟩ := held_heads
  obtain ⟨n, -, -, r1, r2, hx⟩ := token_rows TN hi hp (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; omega)
  have hx : W.ρ t i 11132 = 1 ∨ W.ρ t i 11132 = 2 := hx
  refine ⟨hx, ?_, ?_⟩
  · obtain ⟨m, m1, m2, m3, m4, m5⟩ := behind_head d1 o2 (by decide) (by decide) hi h
    have hm : m < (W.runs t).length := by omega
    have hpr := came_from W hm m2 (by decide) (by decide +kernel)
    have hge : 1383 ≤ W.pc t m := (by decide +kernel : ∀ p ∈ predT 1423, 1383 ≤ p) _ hpr
    rw [m4, (m5 hge).1]
    exact choice c2 hm m2 (by rw [← (m5 hge).1]; exact hx)
  · obtain ⟨m, m1, m2, m3, m4, m5⟩ := behind_head d2 o3 (by decide) (by decide) hi (by omega)
    have hm : m < (W.runs t).length := by omega
    have hmp := came_from W hm m2 (by decide) (by decide +kernel)
    obtain ⟨e0, e1, e2, e3, e4, e5⟩ := edges1411
    rw [e0] at hmp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmp
    obtain ⟨m6, m7⟩ := m5 (by omega)
    rcases hmp with h' | h'
    · left
      have f1 : W.ρ t (m + 1) 122272 = W.ρ t m 122016 := edge_far W hm h' m2 rfl e1 (by decide)
      obtain ⟨m', n1, n2, n3, n4, n5⟩ := behind_head d3 o1 (by decide) (by decide) hm (by omega)
      have hm' : m' < (W.runs t).length := by omega
      have hpr := came_from W hm' n2 (by decide) (by decide +kernel)
      have hge : 1383 ≤ W.pc t m' := (by decide +kernel : ∀ p ∈ predT 1402, 1383 ≤ p) _ hpr
      rw [m4, f1, n4, m6, (n5 hge).1]
      exact choice c1 hm' n2 (by rw [← (n5 hge).1, ← m6]; exact hx)
    · right
      have f1 := edge_far W hm h' m2 rfl e2 (by decide)
      have hb := T.passed1 (i := m) (p := 1410) (q := 1403) (r := 1071) (u := 1411) hm.le h' (by decide) e5 (by decide) e3 e4 (by decide)
      have g5 : W.ρ t (m + 1) (ans 1383 0) = W.ρ t m 11164 := keep_ans W hm (by decide) (.inl (by rw [h']; decide))
      rw [g5] at m7
      rw [m7] at r1 r2 ⊢
      simp only [Term.eval, op_gt, op_add] at hb
      rw [m4, f1, m6]
      rw [m6] at hx
      have hr224 : W.ρ t m 11164 ≤ 224 := by
        by_contra hc
        rw [ite_eq_left (by omega)] at hb; cases hb
      refine ⟨(W.ρ t m 11164 + 15) / 16 - 1, by omega, by omega, ?_⟩
      simp only [lastT, Term.eval, op_add, op_wide32, op_shr _ _ _ (show 4 ≤ 32 by decide) (show 4 < 2 ^ 32 by decide)]
      generalize W.ρ t m 11164 = r at *
      rcases hx with e | e <;> rw [e] <;> omega
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.loader_map
