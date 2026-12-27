import Kernels.GatedDelta.HostParts
import Kernels.GatedDelta.HostSlots

/-! # Pairing shared and global bytes by their index in the unit

The actual lists used by the step preserve the same copy order. A missing global byte
is a zero fill on a load and has no writer on a store.
-/

namespace Lachesis.GatedDelta
open Front

variable {k : KLaunch} {d : KDecoded}

theorem mem_shared {c o : Nat} {I : List (Nat × Nat × Nat)} {l : Loc} :
    l ∈ tileShared c o I ↔ ∃ i ∈ I, sm c (o + spot i.1 i.2.1 i.2.2) = l :=
  List.mem_map

theorem shared_low {c o : Nat} {I : List (Nat × Nat × Nat)} {l : Loc}
    (hI : I ⊆ idx) (hl : l ∈ tileShared c o I) :
    ∃ u < 8192, l = sm c (o + u) := by
  obtain ⟨i, hi, rfl⟩ := mem_shared.1 hl
  obtain ⟨hr,he,hy⟩ := mem_idx.1 (hI hi)
  exact ⟨_, spot_lt hr he hy, rfl⟩

theorem shared_inj {c o : Nat} {i j : Nat × Nat × Nat} (hi : i ∈ idx) (hj : j ∈ idx)
    (he : sm c (o + spot i.1 i.2.1 i.2.2) = sm c (o + spot j.1 j.2.1 j.2.2)) : i = j := by
  obtain ⟨_, hi1, hi2⟩ := mem_idx.1 hi
  obtain ⟨_, hj1, hj2⟩ := mem_idx.1 hj
  obtain ⟨a,b,d⟩ := spot_inj hi1 hi2 hj1 hj2 (Nat.add_left_cancel (Loc.byte.inj he).2.2)
  exact Prod.ext a (Prod.ext b d)

theorem shared_nodup (c o : Nat) {I : List (Nat × Nat × Nat)} (hI : I ⊆ idx) (h : I.Nodup) :
    (tileShared c o I).Nodup :=
  List.Nodup.map_on (fun _ hi _ hj he => shared_inj (hI hi) (hI hj) he) h

theorem shared_covered (c o n t : Nat) {l : Loc} :
    l ∈ tileShared c o (inside n t) ∨ l ∈ tileShared c o (outside n t) ↔
      ∃ u < 8192, l = sm c (o + u) := by
  constructor
  · rintro (hl | hl) <;> exact shared_low (fun _ hi => (List.mem_filter.1 hi).1) hl
  · rintro ⟨u,hu,rfl⟩
    obtain ⟨i,hi,rfl⟩ := spot_onto hu
    by_cases ht : t + i.1 < n
    · exact .inl (mem_shared.2 ⟨i, mem_inside.2 ⟨hi,ht⟩,rfl⟩)
    · exact .inr (mem_shared.2 ⟨i, mem_outside.2 ⟨hi, Nat.le_of_not_gt ht⟩,rfl⟩)

theorem shared_apart {c o n t : Nat} {l : Loc} (hl : l ∈ tileShared c o (inside n t))
    (hl' : l ∈ tileShared c o (outside n t)) : False := by
  obtain ⟨i, hi, rfl⟩ := mem_shared.1 hl
  obtain ⟨j, hj, h⟩ := mem_shared.1 hl'
  obtain ⟨hi, hi'⟩ := mem_inside.1 hi
  obtain ⟨hj, hj'⟩ := mem_outside.1 hj
  obtain rfl := shared_inj hj hi h
  omega

theorem tile_index {j : Fin 4} {n h t u : Nat} {i : Nat × Nat × Nat} (hi : i ∈ inside n t)
    (c o : Nat) :
    ∃ z : Nat, (tileGlobal k j n h t u)[z]? = some (hostAt k (gaddr k j h t u i)) ∧
      (tileShared c o (inside n t))[z]? = some (sm c (o + spot i.1 i.2.1 i.2.2)) := by
  obtain ⟨z,hz⟩ := List.mem_iff_getElem?.1 hi
  exact ⟨z, by rw [tileGlobal,List.getElem?_map,hz]; rfl,
    by rw [tileShared,List.getElem?_map,hz]; rfl⟩

theorem all_pad {n t : Nat} (h : n ≤ t) : inside n t = [] ∧ outside n t = idx := by
  constructor
  · apply List.eq_nil_iff_forall_not_mem.2
    intro i hi
    have := (mem_inside.1 hi).2
    omega
  · apply List.filter_eq_self.2
    intro i _
    simp; omega

namespace Setup
variable (s : Setup k d) {n h t u b : Nat} {j : Fin 4}
include s

theorem tile_location (hn : n ≤ T k) (hh : h < 32) (hu : u < 2)
    {l : Loc} (hl : l ∈ tileGlobal k j n h t u) :
    ∃ i ∈ inside n t, k.allocLoc 1 (gaddr k j h t u i) = some l := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hl
  exact ⟨i,hi,s.tile_at j hn hh hu hi⟩

theorem tile_within (hn : n ≤ T k) (hh : h < 32) (hu : u < 2)
    {l : Loc} (hl : l ∈ tileGlobal k j n h t u) :
    ∃ i < (tensor j).size k, k.allocLoc 1 ((tensor j).addr k + i) = some l := by
  obtain ⟨i, hi, hloc⟩ := s.tile_location hn hh hu hl
  obtain ⟨h1,h2⟩ := gaddr_bounds (j := j) hn hh hu hi
  exact ⟨gaddr k j h t u i - (tensor j).addr k, by omega, by rwa [Nat.add_sub_of_le h1]⟩

theorem tile_input (hj : j.val < 3) (hn : n ≤ T k) (hh : h < 32) (hu : u < 2)
    {r e y : Nat} (hi : (r,e,y) ∈ inside n t) :
    let d' := 64*u+e
    let row := if j.val < 2 then 16 * (t+r) + h/2 else 32 * (t+r) + h
    let v := (k.word ((tensor j).addr k + 256 * row + 4 * (d'/2))).field (2 * (d'%2)) 2
    k.init d (hostAt k (gaddr k j h t u (r,e,y))) = .num (v / 256 ^ y % 256) := by
  obtain ⟨-,he,hy⟩ := mem_idx.1 (mem_inside.1 hi).1
  dsimp only at he hy ⊢
  have ha := s.tile_at j hn hh hu hi
  have hwr := s.host.written (tensor j) (by fin_cases j <;> first | decide | exact False.elim ((by decide : ¬ (3 : Nat) < 3) hj))
  have hs : (tensor j).size k = if j.val < 2 then T k * 4096 else T k * 8192 := by
    fin_cases j <;> rfl
  have ht : t + r < n := (mem_inside.1 hi).2
  rw [field_byte _ _ hy]
  apply KLaunch.Holds.init s.admits (s.wordHolds hwr (by omega) (by rw [hs]; split_ifs <;> omega)) (by omega)
  convert ha using 2
  dsimp only [gaddr]
  split_ifs <;> omega

theorem tile_nodup (j : Fin 4) (t : Nat) (hn : n ≤ T k) (hh : h < 32) (hu : u < 2) :
    (tileGlobal k j n h t u).Nodup := by
  apply List.Nodup.map_on _ (idx_nodup.filter _)
  intro i hi a ha heq
  have eq := KLaunch.allocLoc_inj (s.tile_at j hn hh hu hi) (heq.symm ▸ s.tile_at j hn hh hu ha)
  obtain ⟨-, he, hy⟩ := mem_idx.1 (mem_inside.1 hi).1
  obtain ⟨-, he', hy'⟩ := mem_idx.1 (mem_inside.1 ha).1
  dsimp only [gaddr] at eq
  split_ifs at eq <;> exact Prod.ext (by omega) (Prod.ext (by omega) (by omega))

theorem row_unique {b' i i' : Nat} (hb : b < B k) (hb' : b' < B k)
    (hi : i < rows k b) (hi' : i' < rows k b') (heq : start k b + i = start k b' + i') :
    b = b' ∧ i = i' := by
  rcases lt_trichotomy b b' with lt | rfl | gt
  · have := s.start_mono (b := b+1) lt hb'.le; unfold rows at hi; omega
  · omega
  · have := s.start_mono (b := b'+1) gt hb.le; unfold rows at hi'; omega

/-- Any two stores with a destination byte in common are for the same half of the same chunk. -/
theorem out_overlap {b' h' t' u' : Nat}
    (hb : b < B k) (hh : h < 32) (hu : u < 2)
    (hb' : b' < B k) (hh' : h' < 32) (hu' : u' < 2)
    {l : Loc} (hl : l ∈ tileGlobal k 3 (start k (b+1)) h (start k b + 64*t) u)
    (hl' : l ∈ tileGlobal k 3 (start k (b'+1)) h' (start k b' + 64*t') u') :
    b = b' ∧ h = h' ∧ t = t' ∧ u = u' := by
  obtain ⟨i,hi,h1⟩ := s.tile_location (s.start_le (b := b+1) hb) hh hu hl
  obtain ⟨a,ha,h2⟩ := s.tile_location (s.start_le (b := b'+1) hb') hh' hu' hl'
  have eq := KLaunch.allocLoc_inj h1 h2
  obtain ⟨hi,ht⟩ := mem_inside.1 hi
  obtain ⟨ha,ht'⟩ := mem_inside.1 ha
  obtain ⟨hr,he,hy⟩ := mem_idx.1 hi
  obtain ⟨hr',he',hy'⟩ := mem_idx.1 ha
  simp only [gaddr, show ¬(3 : Fin 4).val < 2 by decide, ↓reduceIte] at eq
  have hsame : start k b + (64*t + i.1) = start k b' + (64*t' + a.1) := by omega
  have := s.row_unique (i := 64*t + i.1) (i' := 64*t' + a.1) hb hb' (by unfold rows; omega) (by unfold rows; omega) hsame
  omega

end Setup
end Lachesis.GatedDelta
