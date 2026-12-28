import Kernels.SpeculativeTree.WalkProbability
import Kernels.SpeculativeTree.FPBase

/-! Partition a target row into matching edges and the stopped
distribution. Distinct sibling labels make the edge lookup unique. -/

namespace Lachesis.SpeculativeTree.Cuts
open Lachesis.Float
noncomputable section
open scoped Classical

variable {n p v d : Nat} {t : Tree}

def weight (t : Tree) (v p i : Nat) : ℝ := value (t.prob p (t.token i)) / mass t v p

def stopWeight (t : Tree) (v : Nat) (w : Walk) : ℝ :=
  (∑ z ∈ Finset.range v, value (residual t w v z)) / mass t v w.stop

def stopped (t : Tree) (v : Nat) (w : Walk) (A : Set (List Nat)) : ℝ :=
  ∑ z ∈ Finset.range v, if [z] ∈ A then value (residual t w v z) / mass t v w.stop else 0

theorem miss_value {z : Nat} (hz : z < v)
    (hq : (f32.ex false (t.prob p z)).fin ∧ 0 ≤ value (t.prob p z)) :
    value (residual t (miss t p) v z) =
      if z ∈ (t.children p).map t.token then 0 else value (t.prob p z) := by
  have h : (p,z) ∈ (miss t p).rejected ↔ z ∈ (t.children p).map t.token := by
    change (p,z) ∈ ((t.children p).map t.token).map (p, ·) ↔ _
    simp
  simp only [residual, show (miss t p).stop = p from rfl, h, ite_eq_left hz]
  split
  · rw [pick_sub_self hq]
    exact f32_zero
  · exact (pick_sub_zero hq).2.1

private theorem partition (ht : t.Valid n v) (hp : p < n)
    (hd : ((t.children p).map t.token).Nodup)
    (hq : ∀ z < v, (f32.ex false (t.prob p z)).fin ∧ 0 ≤ value (t.prob p z))
    (f g : Nat → ℝ) :
    (∑ z ∈ Finset.range v, value (t.prob p z) / mass t v p *
      match (t.children p).find? (fun i => t.token i == z) with
      | none => g z
      | some i => f i) =
    (∑ z ∈ Finset.range v, value (residual t (miss t p) v z) / mass t v p * g z) +
    ∑ i ∈ (t.children p).toFinset, weight t v p i * f i := by
  let cs := (t.children p).toFinset
  let C := cs.image t.token
  let F := fun z => value (t.prob p z) / mass t v p *
    match (t.children p).find? (fun i => t.token i == z) with
    | none => g z
    | some i => f i
  let G := fun z => value (residual t (miss t p) v z) / mass t v p * g z
  have hinj : Set.InjOn t.token (↑cs) := fun i hi j hj =>
    List.inj_on_of_nodup_map hd (List.mem_toFinset.mp hi) (List.mem_toFinset.mp hj)
  have hsub : C ⊆ Finset.range v := by
    obtain ⟨rank,hr⟩ := ht.acyclic
    intro z hz
    obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hz
    exact Finset.mem_range.mpr (hr p hp i (List.mem_toFinset.mp hi)).2.2.2
  have he : ∑ z ∈ C, (F z - G z) = ∑ i ∈ cs, weight t v p i * f i := by
    unfold C
    rw [Finset.sum_image hinj]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hv := Finset.mem_range.mp (hsub (Finset.mem_image_of_mem _ hi))
    have hm : t.token i ∈ (t.children p).map t.token :=
      List.mem_map_of_mem (List.mem_toFinset.mp hi)
    have hfind : (t.children p).find? (fun j => t.token j == t.token i) = some i := by
      cases e : (t.children p).find? (fun j => t.token j == t.token i) with
      | none => exact (List.find?_eq_none.mp e _ (List.mem_toFinset.mp hi) (by simp)).elim
      | some j =>
        exact congrArg some (hinj (List.mem_toFinset.mpr (List.mem_of_find?_eq_some e)) hi
          (beq_iff_eq.mp (List.find?_some (p := fun j => t.token j == t.token i) e)))
    simp [F,G,hfind,weight,miss_value hv (hq _ hv),hm]
  have he' : ∑ z ∈ C, (F z - G z) = ∑ z ∈ Finset.range v, (F z - G z) := by
    refine Finset.sum_subset hsub fun z hz he => ?_
    have hv := Finset.mem_range.mp hz
    have hn : z ∉ (t.children p).map t.token := by
      simpa [C,cs,Finset.mem_image,List.mem_map] using he
    have hfind : (t.children p).find? (fun i => t.token i == z) = none := by
      refine List.find?_eq_none.mpr fun i hi hb => hn ?_
      exact List.mem_map.mpr ⟨i,hi,beq_iff_eq.mp hb⟩
    simp [F,G,hfind,miss_value hv (hq _ hv),hn]
  change ∑ z ∈ Finset.range v, F z =
    (∑ z ∈ Finset.range v, G z) + ∑ i ∈ cs, weight t v p i * f i
  rw [← he, he', Finset.sum_sub_distrib]
  ring

theorem stop_total (ht : t.Valid n v) (hp : p < n)
    (hd : ((t.children p).map t.token).Nodup)
    (hq : ∀ z < v, (f32.ex false (t.prob p z)).fin ∧ 0 ≤ value (t.prob p z))
    (hs : 0 < mass t v p) :
    stopWeight t v (miss t p) + ∑ i ∈ (t.children p).toFinset, weight t v p i = 1 := by
  have h := partition ht hp hd hq (fun _ => 1) (fun _ => 1)
  have h1 (q : Option Nat) : (match q with | none => (1:ℝ) | some _ => 1) = 1 := by cases q <;> rfl
  simp only [h1, mul_one, ← Finset.sum_div] at h
  change (mass t v p / mass t v p) = _ at h
  rw [div_self hs.ne'] at h
  exact h.symm

theorem target_step (ht : t.Valid n v) (hp : p < n)
    (hd : ((t.children p).map t.token).Nodup)
    (hq : ∀ z < v, (f32.ex false (t.prob p z)).fin ∧ 0 ≤ value (t.prob p z))
    (A : Set (List Nat)) :
    target t v (d+1) p A = stopped t v (miss t p) A +
      ∑ i ∈ (t.children p).toFinset, weight t v p i *
        target t v d i {zs | t.token i :: zs ∈ A} := by
  rw [target]
  let f := fun z i => target t v d i {zs | z :: zs ∈ A}
  have h := partition ht hp hd hq (fun i => f (t.token i) i)
    (fun z => if [z] ∈ A then 1 else 0)
  simp only [mul_ite, mul_one, mul_zero] at h
  unfold stopped
  rw [show (miss t p).stop = p from rfl, ← h]
  refine Finset.sum_congr rfl fun z _ => ?_
  cases e : (t.children p).find? (fun i => t.token i == z) with
  | none => rfl
  | some i =>
    have he : t.token i = z := beq_iff_eq.mp (List.find?_some (p := fun i => t.token i == z) e)
    subst z
    rfl

theorem target_full (hq : ∀ z < v, (f32.ex false (t.prob p z)).fin ∧ 0 ≤ value (t.prob p z))
    (h : d = 0 ∨ t.children p = []) (A : Set (List Nat)) :
    target t v (d+1) p A = stopped t v ⟨[],[],p⟩ A := by
  rw [target]
  refine Finset.sum_congr rfl fun z hz => ?_
  have hv := Finset.mem_range.mp hz
  have he : value (residual t ⟨[],[],p⟩ v z) = value (t.prob p z) := by
    simpa [residual,hv] using (pick_sub_zero (hq z hv)).2.1
  rw [he]
  rcases h with rfl|h
  · cases (t.children p).find? (fun i => t.token i == z) <;> simp [target]
  · simp [h]

end
end Lachesis.SpeculativeTree.Cuts
