import Kernels.SparseAttention.BoxCover

/-!
# Gather write footprints

The source list may contain duplicates. The destination list cannot, and
no destination is also written by the zeros. For a copied byte its source
and destination have the same list index after filtering.
-/

namespace Lachesis.SparseAttention.Box
open Front

variable {k : KLaunch} {r t s u g i c : Nat}

theorem landed_inj {x y : Nat × Nat × Nat}
    (hs : s < 3) (hu : u < 4) (hg : g < 4) (hi : i < 8)
    (hx : x ∈ indices 4 64) (hy : y ∈ indices 4 64)
    (eq : sm c (landed s u g i x) = sm c (landed s u g i y)) :
    x = y := by
  obtain ⟨hv,hf,hz⟩ := mem_indices.mp hy
  have hj := (owns hu hg hv).1
  have he : 64*i+y.2.1 < 512 := by omega
  have e := (landed_eq hs hu hg hi hx hs hj he hz).mp (Loc.byte.inj eq).2.2
  have e' := (landed_eq hs hu hg hi hy hs hj he hz).mp rfl
  exact e.2.2.2.2.trans e'.2.2.2.2.symm

theorem gather_nodup (hs : s < 3) (hu : u < 4) (hg : g < 4) (hi : i < 8)
    (c : Nat) (P : Nat × Nat × Nat → Bool) :
    (((indices 4 64).filter P).map fun x => sm c (landed s u g i x)).Nodup :=
  List.Nodup.map_on (fun _ hx _ hy eq =>
    landed_inj hs hu hg hi (List.mem_filter.mp hx).1 (List.mem_filter.mp hy).1 eq)
    ((indices_nodup 4 64).filter P)

theorem gather_apart (hs : s < 3) (hu : u < 4) (hg : g < 4) (hi : i < 8)
    (c : Nat) (P : Nat × Nat × Nat → Bool) :
    List.Disjoint (((indices 4 64).filter P).map fun x => sm c (landed s u g i x))
      (((indices 4 64).filter fun x => !P x).map fun x => sm c (landed s u g i x)) := by
  intro l h h'
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h
  obtain ⟨y,hy,eq⟩ := List.mem_map.mp h'
  obtain ⟨hx,px⟩ := List.mem_filter.mp hx
  obtain ⟨hy,py⟩ := List.mem_filter.mp hy
  obtain rfl := landed_inj hs hu hg hi hy hx eq
  simp [px] at py

theorem gather_paired {q : Nat × Nat × Nat}
    (hq : q ∈ indices 4 64) (hv : live k r t u g q = true) (c s i : Nat) :
    let js := (indices 4 64).filter (live k r t u g)
    ∃ z : Nat, (js.map fun x => hostAt k (fetched k r t u g i x))[z]? =
           some (hostAt k (fetched k r t u g i q)) ∧
      (js.map fun x => sm c (landed s u g i x))[z]? = some (sm c (landed s u g i q)) := by
  have h : q ∈ (indices 4 64).filter (live k r t u g) := List.mem_filter.mpr ⟨hq,hv⟩
  obtain ⟨z,hz⟩ := List.mem_iff_getElem?.mp h
  dsimp only
  exact ⟨z,by rw [List.getElem?_map,hz]; rfl,by rw [List.getElem?_map,hz]; rfl⟩

end Lachesis.SparseAttention.Box
