import Kernels.FA4SplitContext.CombineMaximum

/-! # A common exact mass for all butterfly trees -/

namespace Lachesis.FA4SplitContext.Combine
set_option maxRecDepth 4096
open Flow Finset
open FA4Causal (value negInf ex_negInf)
open Lachesis.Float (f32 MaxInput)
local notation "v[" x "]" => value f32 x
variable {x y z i j k d : Nat} {R : Replies} {κ A : ℝ}

structure Center (R : Replies) (d : Nat) (A : ℝ) : Prop where
  lower : ∀ i < d, v[R.padded d i] ≤ A
  attained : ∃ i < d, v[R.padded d i] = A

theorem Logs.center (h : Logs R d κ) (hi : i < 32)
    (leader : Highest (R.padded d) (bucket 1 i) x) :
    (f32.ex false x).fin ∧ Center R d v[x] := by
  rw [bucket1] at leader
  have d' := h.small
  have fin := (leader.le 0 (mem_range.mpr (by decide)) (h.live _ h.pos).1).1
  refine ⟨fin,?_,?_⟩
  · intro j hj
    exact (leader.le j (mem_range.mpr (by omega)) (h.live _ hj).1).2
  obtain ⟨j,hj,rfl⟩ := leader.member
  have hit : j < d := by
    by_contra! le
    rw [R.pad d j (mem_range.mp hj) le,ex_negInf] at fin
    cases fin
  exact ⟨j,hit,rfl⟩

theorem Logs.ex_center (h : Logs R d κ) (all : ∀ i < 32, Contributions R d i) :
    ∃ A, Center R d A := by
  obtain ⟨_,_,⟨x,_,_,_,_,_,_,top,_⟩,_⟩ := (all 0 (by decide)).weight
  exact ⟨_,(h.center (by decide : 0 < 32) (h.maximum all _ (by decide) _ top)).2⟩

theorem Center.equal (g : Center R d A) {B : ℝ} (h : Center R d B) : A = B := by
  obtain ⟨i,hi,rfl⟩ := g.attained
  obtain ⟨j,hj,rfl⟩ := h.attained
  exact le_antisymm (h.lower _ hi) (g.lower _ hj)

theorem Center.bound (g : Center R d A) (h : Logs R d κ) : |A| ≤ κ + 13 := by
  obtain ⟨i,hi,rfl⟩ := g.attained
  exact (h.live _ hi).2

noncomputable def term (R : Replies) (d : Nat) (A : ℝ) (j : Nat) :=
  if j < d then Real.exp (value f32 (R.padded d j) - A) else 0

noncomputable def totalMass (R : Replies) (d : Nat) (A : ℝ) :=
  ∑ j ∈ range d, term R d A j

theorem Center.term_range (g : Center R d A) (j : Nat) :
    0 ≤ term R d A j ∧ term R d A j ≤ 1 := by
  unfold term
  split
  · next hj =>
      exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (sub_nonpos.mpr (g.lower j hj))⟩
  norm_num

theorem Center.range (g : Center R d A) (h : Logs R d κ) :
    1 ≤ totalMass R d A ∧ totalMass R d A ≤ 9 := by
  unfold totalMass
  constructor
  · obtain ⟨i,hi,eq⟩ := g.attained
    have hit : term R d A i = 1 := by simp [term,hi,eq]
    exact hit.ge.trans (single_le_sum (f:=term R d A) (fun j _ => (g.term_range j).1)
      (mem_range.mpr hi))
  calc
    _ ≤ ∑ _ ∈ Finset.range d, (1:ℝ) := sum_le_sum (fun j _ => (g.term_range j).2)
    _ ≤ 9 := by simp; exact h.small

theorem full_mass (h : Logs R d κ) (A : ℝ) :
    (∑ i ∈ range 32, term R d A i) = totalMass R d A := by
  have hd := h.small
  symm
  apply sum_subset (range_mono (by omega : d ≤ 32))
  intro i _ no
  exact if_neg (mt mem_range.mpr no)

end Lachesis.FA4SplitContext.Combine
