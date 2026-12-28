import Kernels.SpeculativeTree.ScanGroups
import Kernels.SpeculativeTree.ScanDelta
import Kernels.SpeculativeTree.CoarseApprox

/-! # One dyadic scan with a rounded incoming prefix

The two children share their parent's mass allowance in the upsweep.
Each of the internal forks performs at most one downsweep addition,
charged against the whole scan including the incoming prefix. -/

namespace Lachesis.SpeculativeTree.Scan
noncomputable section
open Finset

variable {f : Nat → Nat} {g : Nat → ℝ} {d h a D s : Nat} {τ B : ℝ}
  {zs : List Nat} {φ : Nat → Nat}

local notation "ε" => (1.000002 / 2^24 : ℝ)

theorem tree (ord : zs.Pairwise (· < ·)) (mono : Monotone φ)
    (hf : ∀ j ∈ Ico a (a+2^h), Approx (f j) (g j) d)
    (hs : Approx s τ (D-h))
    (hu : τ + ∑ j ∈ Ico a (a+2^h), g j ≤ B) (hb : B ≤ 3/2)
    (hd : d+2*h ≤ D) (hD : D ≤ 20) :
    Approx (balanced f h a) (∑ j ∈ Ico a (a+2^h), g j) (d+h) ∧
    (∀ i ∈ Ico a (a+2^h), Approx (exclusive f i h a s)
      (τ + ∑ j ∈ Ico a i, g j) D) ∧
    variation 0 (zs.map fun z => delta f h a s (φ z)) ≤
      h * ε * (∑ j ∈ Ico a (a+2^h), g j) + ((2:ℝ)^h-1) * ε * B := by
  induction h generalizing s τ a with
  | zero =>
    simp only [pow_zero, Nat.Ico_succ_singleton, mem_singleton, sum_singleton] at hf ⊢
    refine ⟨hf a rfl, ?_, ?_⟩
    · rintro i rfl
      simpa [exclusive] using hs
    · simp only [delta_leaf, variation.zero]
      simp
  | succ h ih =>
    let b := a+2^h
    let c := b+2^h
    have h₁ : a ≤ b := Nat.le_add_right _ _
    have h₂ : b ≤ c := Nat.le_add_right _ _
    have width : a+2^(h+1) = c := by unfold c b; rw [pow_succ]; omega
    rw [width] at hf hu ⊢
    let L := ∑ j ∈ Ico a b, g j
    let R := ∑ j ∈ Ico b c, g j
    have mass : (∑ j ∈ Ico a c, g j) = L + R := (sum_Ico_consecutive g h₁ h₂).symm
    rw [mass] at hu ⊢
    have left (j) (hj : j ∈ Ico a b) := hf j
      (mem_Ico.mpr ⟨(mem_Ico.mp hj).1, (mem_Ico.mp hj).2.trans_le h₂⟩)
    have right (j) (hj : j ∈ Ico b c) := hf j
      (mem_Ico.mpr ⟨h₁.trans (mem_Ico.mp hj).1,(mem_Ico.mp hj).2⟩)
    have rpos : 0 ≤ R := sum_nonneg (fun i hi => (right i hi).nonneg)
    have hL : τ+L ≤ B := by linarith only [rpos,hu]
    have hR : τ+L+R ≤ B := by rw [add_assoc]; exact hu
    have hM : L+R ≤ 3/2 := by linarith only [hs.nonneg,hu,hb]
    obtain ⟨hl,el,vl⟩ := ih left (hs.mono (show D-(h+1) ≤ D-h by omega)) hL (by omega)
    have hl' := hl.mono (show d+h ≤ D-(h+1) by omega)
    have next := hs.add hl' (hL.trans hb) (by omega)
    rw [show D-(h+1)+1 = D-h by omega] at next
    obtain ⟨hr,er,vr⟩ := ih right next hR (by omega)
    refine ⟨?_, ?_, ?_⟩
    · rw [balanced]
      exact hl.add hr hM (by omega)
    · intro i hi
      obtain ⟨lo,hi⟩ := mem_Ico.mp hi
      rw [exclusive]
      by_cases lt : i < b
      · rw [ite_eq_left lt]
        exact el i (mem_Ico.mpr ⟨lo,lt⟩)
      rw [ite_eq_right lt, ← sum_Ico_consecutive g h₁ (le_of_not_gt lt), ← add_assoc]
      exact er i (mem_Ico.mpr ⟨le_of_not_gt lt,hi⟩)
    · have down : variation 0 (zs.map fun z =>
          if b ≤ φ z ∧ φ z < c then roundError s (balanced f h a) else 0) ≤ ε*B := by
        refine (variation.interval (fun z => b ≤ φ z ∧ φ z < c) _ ?_ ord).trans
          ((hs.local_error hl' (hL.trans hb) (by omega)).trans
            (mul_le_mul_of_nonneg_left hL (by positivity)))
        intro i j k hij hjk hi hk
        exact ⟨hi.1.trans (mono hij.le), (mono hjk.le).trans_lt hk.2⟩
      have up : variation 0 (zs.map fun z =>
          if c ≤ φ z then roundError (balanced f h a) (balanced f h b) else 0) ≤ ε*(L+R) := by
        refine (variation.interval (fun z => c ≤ φ z) _ ?_ ord).trans
          (hl.local_error hr hM (by omega))
        exact fun _ _ _ hij _ hi _ => hi.trans (mono hij.le)
      simp only [delta_fork]
      refine (vadd (vadd vl vr) (vadd down up)).trans ?_
      change _ * ε * L + _ + (_ * ε * R + _) + _ ≤ _
      rw [pow_succ, Nat.cast_add, Nat.cast_one]
      exact le_of_eq (by ring)

end
end Lachesis.SpeculativeTree.Scan
