import Proofs.FA4.Output.Soft.Sum
import Proofs.FA4.Output.Statement
import Proofs.Kit.Value.Packed
import Proofs.Kit.Value.Round.Compare
import Proofs.Kit.Value.Round.Sum

/-! # Propagating error along the interleaved packed sums -/

namespace Lachesis.FA4.Out.Softmax.Sum

open Lachesis.Float (f32 SumEstimate)
open Finset (range)

variable {u a i d n m prev factor : Nat} {x y : ℝ} {s t : Set Nat} {P : Nat → Nat}

/-- One lane of a set of packed results. -/
def Lane (i d n : Nat) (x : ℝ) (s : Set Nat) : Prop :=
  ∀ u ∈ s, SumEstimate d n x (element u i)

theorem Lane.add (h : Lane i d n x s) (g : Lane i d m y t)
    (hi : i < 2) (hd : d ≤ 2^16) (hn : n+m ≤ 2^16) :
    Lane i (d+1) (n+m+1) (x+y) ((packed .add).image [s,t]) := by
  intro u hu
  simp [AluOp.image,List.forall₂_cons_left_iff] at hu
  obtain ⟨v,w,⟨hv,hw⟩,hg⟩ := hu
  have hg := Float.packed_lane (o := .add) hg hi
  exact (h v hv).add (g w hw) hg hd hn

private theorem first_seed (hi : i < 2)
    (hp : (f32.ex false prev).fin = true) (hf : (f32.ex false factor).fin = true)
    (hl : 0 ≤ val f32 prev*val f32 factor) (hu : val f32 prev*val f32 factor ≤ 2^64) :
    Lane i 1 1 (if i = 0 then val f32 prev*val f32 factor else 0)
      (initial AluOp.image {prev} {factor} {0}) := by
  intro u he
  simp [initial,AluOp.image,List.forall₂_cons_left_iff] at he
  obtain ⟨v,hv,h⟩ := he
  change (u == cat 32 0 v) = true at h
  rw [beq_iff_eq.mp h,element,bits_cat hi (AluOp.gives_f32_lt hv) (by decide)]
  split
  · exact SumEstimate.product hv hp hf hl hu
  · have h₀ := SumEstimate.input (a := 0) (d := 1) rfl Float.f32_zero.ge
      (Float.f32_zero.le.trans (by norm_num)) (le_refl 1)
    rwa [Float.f32_zero] at h₀

private theorem pair (hi : i < 2) (ha : a < 64)
    (h : ∀ k < 128, P k < 2^32 ∧ (f32.ex false (P k)).fin = true ∧
      0 ≤ val f32 (P k) ∧ val f32 (P k) ≤ 257)
    (hn : 1 ≤ n) :
    Lane i d n (val f32 (P (2*a+i))) {cat 32 (P (2*a+1)) (P (2*a))} := by
  rintro u rfl
  rw [element,bits_cat hi (h _ (by omega)).1 (h _ (by omega)).1,
    show (if i = 0 then P (2*a) else P (2*a+1)) = P (2*a+i) by split <;> congr 1 <;> omega]
  obtain ⟨-,hf,hp,hb⟩ := h (2*a+i) (by omega)
  exact SumEstimate.input hf hp (hb.trans (by norm_num)) hn

theorem arm {p : Bool} (hi : i < 2) (ha : a < 4)
    (hp : (f32.ex false prev).fin = true) (hf : (f32.ex false factor).fin = true)
    (hl : 0 ≤ val f32 prev*val f32 factor) (hu : val f32 prev*val f32 factor ≤ 2^64)
    (hz : p = true → val f32 prev = 0)
    (h : ∀ k < 128, P k < 2^32 ∧ (f32.ex false (P k)).fin = true ∧
      0 ≤ val f32 (P k) ∧ val f32 (P k) ≤ 257)
    (j : Nat) (hj : j ≤ 15) :
    Lane i (j+2) (2*j+3)
      ((if a = 0 ∧ i = 0 then val f32 prev*val f32 factor else 0) +
        ∑ k ∈ range (j+1), val f32 (P (2*(4*k+a)+i)))
      (chain AluOp.image p (initial AluOp.image {prev} {factor} {0})
        (fun k => {cat 32 (P (2*k+1)) (P (2*k))}) a j) := by
  induction j with
  | zero =>
    rw [chain]
    simp only [Finset.sum_range_one,mul_zero,zero_add]
    by_cases h₀ : (!p && a == 0) = true
    · rw [ite_eq_left h₀]
      have h₁ : a = 0 := by simp at h₀; exact h₀.2
      simp only [and_iff_right h₁]
      exact (first_seed hi hp hf hl hu).add (pair hi (by omega) h (le_refl 1)) hi (by decide) (by decide)
    · rw [ite_eq_right h₀]
      have h₁ : (if a = 0 ∧ i = 0 then val f32 prev*val f32 factor else 0) = 0 := by
        split
        next he =>
          have ht : p = true := by cases p <;> simp [he.1] at h₀ ⊢
          rw [hz ht,zero_mul]
        rfl
      rw [h₁,zero_add]
      exact pair hi (by omega) h (by decide)
  | succ j ih =>
    rw [chain,Finset.sum_range_succ,← add_assoc,
      show 2*(j+1)+3 = (2*j+3)+1+1 by omega]
    exact (ih (by omega)).add (pair hi (by omega) h (le_refl 1)) hi (by omega) (by omega)

#print axioms arm

end Lachesis.FA4.Out.Softmax.Sum
