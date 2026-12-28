import Kernels.FA4SplitContext.CombineFactors

/-! # Each reduction result is accurate, independently of its neighbors

A tree carries a sum X of the actual ex2 choices at its leaves.
The choices need not agree with a different tree. The leaves cover
each split in their residue class once, including the padded zeros.
-/

namespace Lachesis.FA4SplitContext.Combine
set_option maxRecDepth 4096
open Finset
open FA4Causal (SumEstimate G value value_zero)
open Lachesis.Float (f32)
local notation "v[" x "]" => value f32 x
variable {x y z i j k d a b w depth n : Nat} {R : Replies} {κ A : ℝ}
  {S T : Finset Nat} {ks : List Nat}

def Tree (R : Replies) (d : Nat) (A κ : ℝ) (S : Finset Nat) (depth n z : Nat) : Prop :=
  ∃ X, SumEstimate True depth n X z ∧
    |X - ∑ j ∈ S, term R d A j| ≤ ∑ j ∈ S, fee R d A κ j

theorem Factor.small (f : Factor R d A κ j w) (g : Center R d A) (hu : κ ≤ 1024) :
    v[w] ≤ 2 := by
  obtain ⟨pos,lim⟩ := g.term_range j
  linarith only [lim,(abs_le.mp f.relative).2,mul_le_mul_of_nonneg_right hu pos]

theorem Tree.first (f : Factor R d A κ i w) (g : Center R d A) (hu : κ ≤ 1024)
    (hi : i < 32) (step : G .add [w,0] z) : Tree R d A κ (bucket 32 i) 1 3 z := by
  have a : SumEstimate True 0 1 v[w] w :=
    SumEstimate.input f.finite f.nonneg ((f.small g hu).trans (by norm_num)) (by decide)
  have b : SumEstimate True 0 1 v[0] 0 :=
    SumEstimate.input rfl value_zero.ge (by rw [value_zero]; norm_num) (by decide)
  have sum := a.add b step (by decide) (by decide)
  rw [value_zero,add_zero] at sum
  exact ⟨_,sum,by simpa only [bucket32 hi,sum_singleton] using f.sum⟩

theorem Tree.add (a : Tree R d A κ S depth n x) (b : Tree R d A κ T depth n y)
    (dis : Disjoint S T) (step : G .add [x,y] z)
    (dep : depth ≤ 2^16) (sz : n+n ≤ 2^16) :
    Tree R d A κ (S ∪ T) (depth+1) (n+n+1) z := by
  obtain ⟨X,s,h⟩ := a
  obtain ⟨Y,t,k⟩ := b
  refine ⟨X+Y,s.add t step dep sz,?_⟩
  rw [sum_union dis,sum_union dis,add_sub_add_comm]
  exact (abs_add_le _ _).trans (add_le_add h k)

def Forest (R : Replies) (d : Nat) (A κ : ℝ) (ks : List Nat) (k depth n : Nat) :=
  ∀ i < 32, ∀ z, total (R.padded d) R.max R.sums i ks z →
    Tree R d A κ (bucket k i) depth n z

theorem Forest.start (hκ : 0 ≤ κ) (hu : κ ≤ 1024) (h : Logs R d κ) (g : Center R d A)
    (all : ∀ i < 32, Contributions R d i) :
    Forest R d A κ [] 32 1 3 := by
  rintro i hi z ⟨y,w,top,scale,step⟩
  exact Tree.first (factor hκ hu h g all hi top scale).2.2 g hu hi step

theorem Forest.next (prev : Forest R d A κ ks (2*k) depth n)
    (hk : k ∈ [16,8,4,2,1]) (dep : depth ≤ 2^16) (sz : n+n ≤ 2^16)
    (sent : ∀ i < 32, total (R.padded d) R.max R.sums i ks (R.sums k i)) :
    Forest R d A κ (ks ++ [k]) k (depth+1) (n+n+1) := by
  rintro i hi z ⟨y,w,top,scale,s⟩
  rw [subtotal,List.foldl_append] at s
  obtain ⟨x,base,step⟩ := s
  have hj := partner_bound i k
  obtain ⟨union,dis⟩ := branches hi hk
  rw [union,union_comm]
  exact (prev _ hj _ (sent _ hj)).add (prev i hi x ⟨y,w,top,scale,base⟩) dis.symm step dep sz

theorem forest (hκ : 0 ≤ κ) (hu : κ ≤ 1024) (h : Logs R d κ) (g : Center R d A)
    (all : ∀ i < 32, Contributions R d i) :
    Forest R d A κ [16,8,4,2,1] 1 6 127 := by
  have s := Forest.start hκ hu h g all
  have t := s.next (k:=16) (by simp) (by decide) (by decide) (fun i hi => (all i hi).s16)
  have u := t.next (k:=8) (by simp) (by decide) (by decide) (fun i hi => (all i hi).s8)
  have v := u.next (k:=4) (by simp) (by decide) (by decide) (fun i hi => (all i hi).s4)
  have r := v.next (k:=2) (by simp) (by decide) (by decide) (fun i hi => (all i hi).s2)
  exact r.next (k:=1) (by simp) (by decide) (by decide) (fun i hi => (all i hi).s1)

end Lachesis.FA4SplitContext.Combine
