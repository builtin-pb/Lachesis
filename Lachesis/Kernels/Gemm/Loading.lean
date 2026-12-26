import Kernels.Gemm.LoadingJoin

/-! # The loading warp -/

namespace Lachesis.Gemm
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k}

/-- **The warp that loads.** -/
theorem loading_walk (h : Setup k d) (hw : wp t = 2) : Role k d t := by
  intro V
  refine ⟨38 + (72 + (82 + 62 * steps k) * V), fun a hV f => ?_⟩
  obtain ⟨f', rfl⟩ : ∃ f', V = f' + 1 := ⟨V - 1, by have := hV.1; omega⟩
  have hrk := h.rk_lt t.1
  rw [hw]
  simp only [before, visit, show ¬(2 : Nat) = 0 by decide, show ¬4 ≤ (2 : Nat) by decide, ite_true, ite_false, List.nil_append]
  obtain hr | hr | hr | hr : rk k t.1 = 0 ∨ rk k t.1 = 1 ∨ rk k t.1 = 2 ∨ rk k t.1 = 3 := by omega
  · by_cases hl : ln t = el t
    · have S := squares_0 (q := { fl := f }) (f := f') h hr (ite_eq_left hl).symm hV (v := 0) (by omega)
      simp only [Nat.zero_mul, Nat.add_zero] at S
      have I := load_in01 (m := m0 2) (x8 := k.grid.1) (x9 := k.grid.2.1) h hr S
      exact (Go.sel (by simp [Keeps, regsOpen, hw, hr, hl, List.lookup, mate]) I).mono (by omega)
    · have S := squares_0 (q := { fl := f }) (f := f') h hr (ite_eq_right hl).symm hV (v := 0) (by omega)
      simp only [Nat.zero_mul, Nat.add_zero] at S
      have I := load_in00 (m := m0 2) (x8 := k.grid.1) (x9 := k.grid.2.1) h hr S
      exact (Go.sel (by simp [Keeps, regsOpen, hw, hr, hl, List.lookup, mate]) I).mono (by omega)
  · have S := squares_1 (q := { fl := f }) (f := f') h hr rfl hV (v := 0) (by omega)
    simp only [Nat.zero_mul, Nat.add_zero] at S
    have I := load_in10 (m := m0 2) (x8 := k.grid.1) (x9 := k.grid.2.1) h hr S
    exact (Go.sel (by simp [Keeps, regsOpen, hw, hr, List.lookup, mate]) I).mono (by omega)
  · by_cases hl : ln t = el t
    · have S := squares_2 (q := { fl := f }) (f := f') h hr (ite_eq_left hl).symm hV (v := 0) (by omega)
      simp only [Nat.zero_mul, Nat.add_zero] at S
      have I := load_in21 (m := m0 2) (x8 := k.grid.1) (x9 := k.grid.2.1) h hr S
      exact (Go.sel (by simp [Keeps, regsOpen, hw, hr, hl, List.lookup, mate]) I).mono (by omega)
    · have S := squares_2 (q := { fl := f }) (f := f') h hr (ite_eq_right hl).symm hV (v := 0) (by omega)
      simp only [Nat.zero_mul, Nat.add_zero] at S
      have I := load_in20 (m := m0 2) (x8 := k.grid.1) (x9 := k.grid.2.1) h hr S
      exact (Go.sel (by simp [Keeps, regsOpen, hw, hr, hl, List.lookup, mate]) I).mono (by omega)
  · have S := squares_3 (q := { fl := f }) (f := f') h hr rfl hV (v := 0) (by omega)
    simp only [Nat.zero_mul, Nat.add_zero] at S
    have I := load_in30 (m := m0 2) (x8 := k.grid.1) (x9 := k.grid.2.1) h hr S
    exact (Go.sel (by simp [Keeps, regsOpen, hw, hr, List.lookup, mate]) I).mono (by omega)

end Lachesis.Gemm
