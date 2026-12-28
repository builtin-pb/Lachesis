import Kernels.SpeculativeTree.Spec

/-! The numerical induction. A child continuation receives the exact
edge weight. Only the walk charge accumulates a whole row of errors at
each tested node. The residual comparison pays in proportion to the
probability of stopping, plus the absolute product error per visit. -/

namespace Lachesis.SpeculativeTree.Cuts
noncomputable section

/-- Charge at most one more residual comparison than the number of
remaining tests. The support coefficient for one full draw is 1/2. -/
def cost (δ κ h : ℝ) (d m : Nat) : ℝ :=
  ((min d m : Nat) : ℝ) * δ + (m : ℝ) / 2^24 + h +
  ((min d m : Nat) + 1 : ℝ) / 2^140 +
  min κ (δ + (1 - (1/2:ℝ)^(min d m + 1)) * κ)

variable {δ κ h r e : ℝ} {d m i ℓ : Nat}

theorem cost_mono (hd : 0 ≤ δ) (hk : 0 ≤ κ) (hi : i ≤ m) :
    cost δ κ h d i ≤ cost δ κ h d m := by
  have hpow : (1/2 : ℝ)^(min d m + 1) ≤ (1/2 : ℝ)^(min d i + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  unfold cost
  gcongr

theorem cost_full (hd : 0 ≤ δ) (hk : 0 ≤ κ)
    (he : e ≤ 1 * (h + κ) + 1/2^140 ∧
      e ≤ 1 * (h + δ) + min 1 (1/2) * κ + 1/2^140) :
    e ≤ cost δ κ h d m := by
  refine le_trans (b := cost δ κ h d 0) ?_ (cost_mono hd hk (Nat.zero_le _))
  simp only [cost, min_eq_right (Nat.zero_le d), Nat.cast_zero, Nat.zero_add, pow_one]
  rw [min_eq_right (by norm_num : (1/2 : ℝ) ≤ 1)] at he
  rcases le_total κ (δ + (1 - (1/2 : ℝ)) * κ) with h|h
  · rw [min_eq_left h]; linarith [he.1]
  · rw [min_eq_right h]; linarith [he.2]

private theorem support_step (t : Nat) :
    min r (1/2) + (1-r)*(1-(1/2 : ℝ)^t) ≤ 1-(1/2 : ℝ)^(t+1) := by
  have h0 : 0 ≤ (1/2 : ℝ)^t := by positivity
  have h1 : (1/2 : ℝ)^t ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rw [pow_succ]
  rcases le_total r (1/2) with h|h
  · rw [min_eq_left h]
    nlinarith
  · rw [min_eq_right h]
    nlinarith

theorem cost_step (hd : 0 ≤ δ) (hk : 0 ≤ κ) (hr : r ∈ Set.Icc (0:ℝ) 1)
    (hℓ : 0 < ℓ) (hm : ℓ ≤ m)
    (he : e ≤ r * (h + κ) + 1/2^140 ∧
      e ≤ r * (h + δ) + min r (1/2) * κ + 1/2^140) :
    δ + (ℓ : ℝ)/2^24 + (e + (1-r) * cost δ κ h d (m-ℓ)) ≤ cost δ κ h (d+1) m := by
  let t := min d (m-ℓ)
  let T := min (d+1) m
  let rest := ((t : ℝ)*δ + ((m-ℓ : Nat) : ℝ)/2^24) + ((t:ℝ)+1)/2^140
  have hstep : t + 1 ≤ T := by unfold t T; omega
  have hrest : δ + (ℓ : ℝ)/2^24 + (1/2^140 + (1-r)*rest) ≤
      (T:ℝ)*δ + (m:ℝ)/2^24 + ((T:ℝ)+1)/2^140 := by
    have h0 : (1-r)*rest ≤ rest :=
      mul_le_of_le_one_left (by unfold rest; positivity) (sub_le_self _ hr.1)
    have hlen : (ℓ:ℝ) + ((m-ℓ : Nat) : ℝ) = m := by exact_mod_cast Nat.add_sub_of_le hm
    have hT : (t:ℝ)+1 ≤ T := by exact_mod_cast hstep
    unfold rest at h0 ⊢
    linarith [mul_le_mul_of_nonneg_right hT hd]
  let support := min κ (δ + (1-(1/2:ℝ)^(t+1))*κ)
  have hcost : cost δ κ h d (m-ℓ) = rest + h + support := by
    unfold rest support cost t
    ring
  have hbound : e + (1-r)*(h+support) ≤ h + 1/2^140 +
      min κ (δ + (1-(1/2:ℝ)^(T+1))*κ) := by
    have h0 : 0 ≤ 1-r := sub_nonneg.mpr hr.2
    rw [← sub_le_iff_le_add']
    apply le_min
    · have hs : support ≤ κ := min_le_left _ _
      linarith [he.1,mul_le_mul_of_nonneg_left hs h0]
    · have hs : support ≤ δ + (1-(1/2:ℝ)^(t+1))*κ := min_le_right _ _
      have hP : min r (1/2) + (1-r)*(1-(1/2:ℝ)^(t+1)) ≤ 1-(1/2:ℝ)^(T+1) :=
        (support_step (r := r) (t+1)).trans (sub_le_sub_left
          (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)) _)
      linarith [he.2,mul_le_mul_of_nonneg_left hs h0,mul_le_mul_of_nonneg_right hP hk]
  rw [hcost]
  unfold cost
  unfold T at hrest hbound
  linarith

end
end Lachesis.SpeculativeTree.Cuts
