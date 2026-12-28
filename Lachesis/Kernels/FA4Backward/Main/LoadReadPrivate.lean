import Kernels.FA4Backward.Main.LoadRead

/-! # Copy units never use a module-scope byte -/

namespace Lachesis.Backward.Main.Load
open Front Setup

variable {S : Launches} {D : Setup S} {t : S.Thread} {m p r i k : Nat}
    {q : Record} {st : List (Lachesis.Access Place Nat .unit)}
    {u : Lachesis.Access Place Nat .unit} {x : Buffer} {a : Tile}
    {name : String} {z : Option Nat}

private theorem outside {ls ld lm lf : List Place} {n : Nat} {v w : Val}
    (hs : st ∈ (tileRec ls ld lm lf n v w).unit) (hu : u ∈ st)
    (src : (z,Loc.byte name none k) ∉ ls) (dst : (z,Loc.byte name none k) ∉ ld)
    (mb : (z,Loc.byte name none k) ∉ lm) (fill : (z,Loc.byte name none k) ∉ lf) :
    (z,Loc.byte name none k) ∉ u.fp := by
  obtain rfl := List.mem_singleton.mp hs
  rcases List.mem_append.mp hu with hu|hu
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl
    · exact src
    · exact dst
    exact mb
  split at hu
  · simp at hu
  obtain rfl := List.mem_singleton.mp hu
  exact fill

private theorem shared {c n : Nat} : (z,Loc.byte name none k) ∉ sharedBytes c p n := by
  intro mem
  obtain ⟨_,_,eq⟩ := mem_sharedBytes.mp mem
  simp [FA4Causal.sm_eq] at eq

theorem tile_byte (form : shape t (.tile D t a p r) m q) (hs : st ∈ q.unit) (hu : u ∈ st) :
    (z,Loc.byte name none k) ∉ u.fp := by
  obtain ⟨⟨_,rfl⟩,_⟩ := form
  unfold Tile.record at hs
  refine outside hs hu ?_ (fun d => shared (Tile.footprint.mp (.inl d)))
    shared (fun f => shared (Tile.footprint.mp (.inr f)))
  intro mem
  obtain ⟨j,_,eq⟩ := List.mem_map.mp mem
  rw [Tile.host,FA4Causal.hostAt] at eq
  cases loc : D.A.ℓ.allocLoc 1 (a.address D.c j) with
  | none => simp [loc,FA4Causal.sm_eq] at eq
  | some l =>
    obtain ⟨_,_,_,_,_,address⟩ := allocLoc_byte loc
    rw [loc,Option.getD_some,address] at eq
    cases eq

theorem bulk_byte_private (form : shape t (bulk D t x i p r) m q)
    (hs : st ∈ q.unit) (hu : u ∈ st) : (z,Loc.byte name none k) ∉ u.fp := by
  obtain ⟨⟨_,rfl⟩,_⟩ := form
  unfold record at hs
  refine outside hs hu ?_ shared shared (by simp)
  intro mem
  obtain ⟨l,hl,eq⟩ := List.mem_map.mp mem
  cases hb : bytesAt D.A.ℓ (source D t x i) 512 with
  | none => simp [hb] at hl
  | some ls =>
    rw [hb,Option.getD_some] at hl
    obtain ⟨_,_,rfl⟩ := bytesAt.heap hb hl
    cases eq

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.tile_byte
#print axioms Lachesis.Backward.Main.Load.bulk_byte_private
