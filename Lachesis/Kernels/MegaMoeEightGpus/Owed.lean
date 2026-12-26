import Kernels.MegaMoeEightGpus.OwedT

/-! # A thread's numbers are in their ranges, if those that it reads from memory are -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem owed_loads : ∀ x ∈ owed, (loads.any fun y => Nat.beq y.1 x.1) = true → ∃ y ∈ loads, y.1 = x.1 ∧ y.2.b = x.2.b ∧ y.2.lo = x.2.lo ∧ y.2.hi = x.2.hi ∧ y.2.m = x.2.m ∧ y.2.r = x.2.r := by decide +kernel

namespace World
/-- **A thread's numbers are in their ranges**, if those read from memory are. -/
theorem owed_of (GL : ∀ (t : Thread k) (j : Nat), j < (W.runs t).length → W.Past t (j + 1) → W.Owed t j → ∀ x ∈ loads, W.ρ t (j + 1) x.1 ≠ W.ρ t j x.1 → InIv (starts k C t) (W.ρ t (j + 1) x.1) x.2)
    (GN : ∀ (t : Thread k) (j : Nat), j ≤ (W.runs t).length → W.Past t j → Given W owed t j → (∀ m < j, Near W t m) → Near W t j) (t : Thread k) (i : Nat) (hi : i ≤ (W.runs t).length) (hp : W.Past t i) : W.Owed t i := by
  induction i using Nat.strong_induction_on with
  | _ i ih =>
    have G : Given W owed t i := fun j hj x hx hne => by
      cases h : loads.any fun y => Nat.beq y.1 x.1 with
      | false => exact owed_text hi hp j hj x (List.mem_filter.2 ⟨hx, by rw [h]; rfl⟩) hne
      | true =>
        obtain ⟨⟨v, y⟩, h1, h2, h3, h4, h5, h6, h7⟩ := owed_loads x hx h
        obtain ⟨u, z⟩ := x
        cases y; cases z
        simp only at h2 h3 h4 h5 h6 h7
        subst h2 h3 h4 h5 h6 h7
        exact GL t j (by omega) (hp.mono hj) (ih j hj (by omega) (hp.mono hj.le)) _ h1 hne
    refine ⟨G, fun j hj => ?_⟩
    have near : ∀ m < i, Near W t m := fun m hm => (ih m hm (by omega) (hp.mono hm.le)).2 m le_rfl
    rcases Nat.lt_or_eq_of_le hj with h | rfl
    · exact near j h
    · exact GN t j hi hp G near
end World
end Lachesis.MegaMoeEightGpus
