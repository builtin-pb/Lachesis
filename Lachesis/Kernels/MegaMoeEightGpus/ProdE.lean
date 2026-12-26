import Kernels.MegaMoeEightGpus.CellsFeed

/-! # The products of a round follow one another

The elected lane does each step's four products. So before a product that is not a round's first comes, of all products of that thread, the one before it: the step's quarter before, or the last quarter of the step before. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t : Thread k} {i j δ n : Nat}

theorem mul_prev : ∀ x ∈ mulL, ∀ y ∈ mmaPrev, y.1 = x.1 → ∃ z ∈ mulL, z.1 = y.2 ∧ if x.1 = 2223 ∨ x.1 = 2321 then z.2.2 = 3 ∧ x.2.2 = 0 else z.2.2 + 1 = x.2.2 := by decide

namespace World
/-- **The product before.** -/
theorem prev_mul (TN : Sums W) (NC : Counted W.X) (hi : i < (W.runs t).length) (hp : W.Past t i) (hx : (W.pc t i, δ, j) ∈ mulL) (hn : W.rnd t i = n + 1) (h : ¬(stp W t i = begins W t.1 n + 1 ∧ j = 0)) :
    ∃ i' δ' j', i' < i ∧ (W.pc t i', δ', j') ∈ mulL ∧ W.rnd t i' = n + 1 ∧ 4 * stp W t i' + j' + 1 = 4 * stp W t i + j ∧ ∀ m, i' < m → m < i → W.pc t m ∉ mmaLs := by
  have hpm := (mul_lines.1 _ hx).1
  obtain ⟨n', x, _, m1, m2, -, -, -, m3, -⟩ := mat_step hi hp (List.mem_append_left _ hpm)
  obtain rfl : n' = n := by omega
  obtain ⟨i', h1, -, h3, h4, h5, h6⟩ := prev_prod TN NC hi hp hpm fun hpc h0 => h (by
    have hj : j = 0 := (by decide : ∀ x ∈ mulL, x.1 = 2223 → x.2.2 = 0) _ hx hpc
    rw [ite_eq_left (by omega)] at m2
    exact ⟨by omega, hj⟩)
  obtain ⟨⟨p, δ', j'⟩, z1, z2, z3⟩ := mul_prev _ hx _ h5 rfl
  simp only at z2 z3
  subst z2
  refine ⟨i', δ', j', h1, z1, h3.trans hn, ?_, h4⟩
  split at z3 <;> rename_i hc
  · rw [ite_eq_left hc] at h6; omega
  · rw [ite_eq_right hc] at h6; omega
end World
end Lachesis.MegaMoeEightGpus
