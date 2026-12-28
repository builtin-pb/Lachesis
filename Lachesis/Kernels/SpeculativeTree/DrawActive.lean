import Kernels.SpeculativeTree.DrawCuts
import Kernels.SpeculativeTree.CoarseBound
import Mathlib.Algebra.BigOperators.Intervals

/-! # Ordered positive tokens of each chunk -/

namespace Lachesis.SpeculativeTree.Draw
open Finset
open Lachesis.Float (f32_zero)

variable {r : Nat → Nat} {v m c i : Nat}

/-- Actual scan range, with its zeros deleted. -/
def active (r : Nat → Nat) (v c : Nat) : List Nat :=
  (List.range' (4096*c) (min v (4096*(c+1))-4096*c)).filter (fun z => below 0 (r z))

theorem active_sorted : (active r v c).Pairwise (· < ·) :=
  (List.pairwise_lt_range' 1).filter _

theorem active_nodup : (active r v c).Nodup := (List.nodup_range' 1).filter _

variable (hu : ∀ z, r z < 0x7f800000) (pad : ∀ z, v ≤ z → r z = 0)

include hu pad in
theorem active_mem : i ∈ active r v c ↔
    4096*c ≤ i ∧ i < 4096*(c+1) ∧ 0 < value (r i) := by
  rw [active,List.mem_filter,List.mem_range'_1,below_zero_iff (unsigned_fin (hu i)).1]
  have hi : 0 < value (r i) → i < v := by
    intro h
    by_contra! h'
    rw [pad _ h',show value 0 = 0 from f32_zero] at h
    exact lt_irrefl _ h
  constructor <;> rintro ⟨_,_⟩ <;> grind

include hu pad in
theorem active_sum (f : Nat → ℝ) (hz : ∀ z, value (r z) = 0 → f z = 0) :
    ((active r v c).map f).sum = ∑ i ∈ Ico (4096*c) (4096*(c+1)), f i := by
  rw [← List.sum_toFinset _ active_nodup]
  apply sum_subset
  · intro i hi
    rw [List.mem_toFinset,active_mem hu pad] at hi
    exact mem_Ico.mpr ⟨hi.1,hi.2.1⟩
  · intro i hi hn
    rw [List.mem_toFinset,active_mem hu pad] at hn
    obtain ⟨h,h'⟩ := mem_Ico.mp hi
    exact hz _ (le_antisymm (not_lt.mp fun hp => hn ⟨h,h',hp⟩) (unsigned_fin (hu i)).2)

include hu pad in
theorem active_prefix {xs ys : List Nat} (he : active r v c = xs ++ i::ys) :
    (xs.map (fun j => value (r j))).sum + value (r i) =
      ∑ j ∈ Ico (4096*c) (i+1), value (r j) := by
  have hip : i ∈ active r v c := by rw [he];simp
  have hi := (active_mem hu pad).mp hip
  let f (j : Nat) := if j ≤ i then value (r j) else 0
  have h := active_sum (c := c) hu pad f (fun z h => by simp [f,h])
  have ord : (xs ++ i::ys).Pairwise (· < ·) := he ▸ active_sorted
  obtain ⟨_,h₁,h₂⟩ := List.pairwise_append.mp ord
  have hx : xs.map f = xs.map (fun j => value (r j)) :=
    List.map_congr_left fun j hj => ite_eq_left (h₂ j hj i List.mem_cons_self).le
  have hy : (ys.map f).sum = 0 := by
    have hg := (List.pairwise_cons.mp h₁).1
    have hh : ys.map f = ys.map (fun _ => (0 : ℝ)) :=
      List.map_congr_left fun j hj => ite_eq_right (hg j hj).not_ge
    simp [hh]
  rw [he,List.map_append,hx,List.sum_append,List.map_cons,List.sum_cons,hy,add_zero,
    show f i = value (r i) by simp [f]] at h
  rw [h]
  unfold f
  rw [← sum_filter]
  congr 1
  ext j
  simp only [mem_filter,mem_Ico]
  omega

theorem padded_sum (f : Nat → ℝ) (pad : ∀ z, v ≤ z → f z = 0) (hv : v ≤ 4096*m) :
    (∑ c ∈ range m, ∑ z ∈ Ico (4096*c) (4096*(c+1)), f z) = ∑ z ∈ range v, f z := by
  have he : (∑ c ∈ range m, ∑ z ∈ Ico (4096*c) (4096*(c+1)), f z) =
      ∑ z ∈ range (4096*m), f z := by
    simpa [Nat.Ico_zero_eq_range] using sum_blocks f 0 4096 m
  rw [he]
  symm
  apply sum_subset (range_mono hv)
  intro z _ hn
  exact pad _ (le_of_not_gt (fun h => hn (mem_range.mpr h)))

include hu pad in
theorem active_count (hv : v ≤ 4096*m) :
    (∑ c ∈ range m, ((active r v c).length : ℝ)) =
      (((range v).filter (fun z => 0 < value (r z))).card:ℝ) := by
  let f (z : Nat) := if 0 < value (r z) then (1:ℝ) else 0
  have h (c : Nat) : ((active r v c).length:ℝ) = ∑ z ∈ Ico (4096*c) (4096*(c+1)), f z := by
    rw [← active_sum hu pad f (fun z h => by simp [f,h])]
    have he : (active r v c).map f = (active r v c).map (fun _ => (1:ℝ)) :=
      List.map_congr_left fun j hj => ite_eq_left ((active_mem hu pad).mp hj).2.2
    rw [he]
    simp
  rw [sum_congr rfl (fun c _ => h c), padded_sum f (fun z hz => by
    simp [f,pad z hz,show value 0 = 0 from f32_zero]) hv]
  unfold f
  rw [←sum_filter]
  simp

end Lachesis.SpeculativeTree.Draw
