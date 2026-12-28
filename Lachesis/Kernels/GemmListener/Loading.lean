import Kernels.GemmListener.LoadingJoin

/-! # The loading warp -/

namespace Lachesis.GemmListener
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k}

/-- **The warp that loads.** -/
theorem loading_walk (h : Setup k d) (hw : wp t = 2) : Role k d t := by
  intro V
  refine ⟨60 + (72 + (100 + 60 * steps k) * V), fun a hV f => ?_⟩
  obtain ⟨f', rfl⟩ : ∃ f', V = f' + 1 := ⟨V - 1, by have := hV.1; omega⟩
  rw [hw]
  simp only [before, visit, show ¬(2 : Nat) = 0 by decide, show ¬4 ≤ (2 : Nat) by decide, ite_true, ite_false, List.nil_append]
  have S {x : Nat} (hx : x = if ln t = el t then 0 else 1) := load_squares (q := { fl := f }) (f := f') h hx hV (v := 0) (by omega)
  simp only [lHead, Nat.zero_mul, Nat.add_zero, Nat.zero_mod, Nat.zero_div, Nat.sub_zero, ite_self] at S
  by_cases hl : ln t = el t
  · exact (Go.sel (by simp [Keeps, regsOpen, hw, hl, List.lookup]) (load_in1 (n := 72 + (100 + 60 * steps k) * (f' + 1)) (x8 := k.grid.1) (x9 := k.grid.2.1) h (S (ite_eq_left hl).symm))).mono (by omega)
  · exact (Go.sel (by simp [Keeps, regsOpen, hw, hl, List.lookup]) (load_in0 (n := 72 + (100 + 60 * steps k) * (f' + 1)) (x8 := k.grid.1) (x9 := k.grid.2.1) h (S (ite_eq_right hl).symm))).mono (by omega)

end Lachesis.GemmListener
