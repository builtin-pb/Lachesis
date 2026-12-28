import Kernels.FA4Backward.Main.LoadBulk
import Kernels.FA4Backward.Main.TileBytes

/-! # All heap bytes of the load warp's copy records

The two copies have a common unit format. A payload store, zero
fill, or completion signal cannot reach a heap byte. In a tensor
copy the remaining read sees exactly the live coordinates. In a
linear copy it sees 128 consecutive preprocess words, starting at
the absolute query tile. -/

namespace Lachesis.Backward.Main.Load
open Front Setup

set_option maxHeartbeats 800000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {t : S.Thread} {m p r i j k : Nat}
    {q : Record} {st : List (Lachesis.Access Place Nat .unit)}
    {u : Lachesis.Access Place Nat .unit} {z : Option Nat} {x : Buffer} {a : Tile}

private theorem not_shared {c n : Nat} :
    (z,Loc.heap j k) ∉ sharedBytes c p n := by
  intro mem
  obtain ⟨_,_,eq⟩ := mem_sharedBytes.mp mem
  simp [FA4Causal.sm_eq] at eq

private theorem selected {ls ld lm lf : List Place} {n : Nat} {v w : Val}
    (hs : st ∈ (tileRec ls ld lm lf n v w).unit)
    (hu : u ∈ st) (hit : (z,Loc.heap j k) ∈ u.fp)
    (dst : (z,Loc.heap j k) ∉ ld) (mb : (z,Loc.heap j k) ∉ lm)
    (fill : (z,Loc.heap j k) ∉ lf) :
    u = ⟨ls,.read .weak (.feed .src) v⟩ := by
  obtain rfl := List.mem_singleton.mp hs
  rcases List.mem_append.mp hu with hu|hu
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hu
    rcases hu with rfl|rfl|rfl
    · rfl
    · exact (dst hit).elim
    · exact (mb hit).elim
  split at hu
  · simp at hu
  obtain rfl := List.mem_singleton.mp hu
  exact (fill hit).elim

theorem tile_read (_h : Active D t) (v : a.Valid D.c)
    (form : shape t (.tile D t a p r) m q) (hs : st ∈ q.unit)
    (hu : u ∈ st) (hit : (z,Loc.heap j k) ∈ u.fp) :
    z = some 1 ∧ (∃ w, u.op = .read .weak (.feed .src) w) ∧ a.plane.buf.input = true ∧
      ∃ b, D.Access a.plane.buf b 1 ∧ D.A.ℓ.allocLoc 1 b = some (.heap j k) := by
  obtain ⟨⟨y,rfl⟩,_⟩ := form
  unfold Tile.record at hs
  have eq := selected hs hu hit (fun d => not_shared (Tile.footprint.mp (.inl d)))
    not_shared (fun f => not_shared (Tile.footprint.mp (.inr f)))
  subst u
  change (z,Loc.heap j k) ∈ Tile.sources D a at hit
  obtain ⟨b,hb,byte⟩ := List.mem_map.mp hit
  obtain ⟨index,live⟩ := List.mem_filter.mp hb
  rw [Tile.host] at byte
  obtain ⟨tag,heap⟩ := Prod.mk.inj byte
  exact ⟨tag.symm,⟨_,rfl⟩,a.plane.input,_,v.access (D:=D) index live,
    (v.location (D:=D) index live).trans (congrArg some heap)⟩

theorem bulk_byte (h : Active D t)
    (hit : (z,Loc.heap j k) ∈ D.localBytes t (source D t x i) 512) :
    z = some 1 ∧ ∃ d < 512,
      D.A.ℓ.allocLoc 1 (source D t x i + d) = some (.heap j k) := by
  obtain ⟨l,mem,eq⟩ := List.mem_map.mp hit
  obtain ⟨tag,rfl⟩ := Prod.mk.inj eq
  refine ⟨tag.symm.trans (congrArg some h.launch),?_⟩
  cases hb : bytesAt D.A.ℓ (source D t x i) 512 with
  | none => simp [hb] at mem
  | some ls =>
    rw [hb,Option.getD_some] at mem
    obtain ⟨d,hd,loc⟩ := mapM_mem hb _ mem
    exact ⟨d,List.mem_range.mp hd,loc⟩

theorem bulk_read (h : Active D t) (hx : x = .dot ∨ x = .log₂) (hi : i < D.c.tiles)
    (form : shape t (bulk D t x i p r) m q) (hs : st ∈ q.unit)
    (hu : u ∈ st) (hit : (z,Loc.heap j k) ∈ u.fp) :
    z = some 1 ∧ (∃ w, u.op = .read .weak (.feed .src) w) ∧
      ∃ b, D.Access x b 1 ∧ D.A.ℓ.allocLoc 1 b = some (.heap j k) := by
  obtain ⟨⟨y,rfl⟩,_⟩ := form
  unfold record at hs
  have eq := selected hs hu hit not_shared not_shared (by simp)
  subst u
  change (z,Loc.heap j k) ∈ D.localBytes t (source D t x i) 512 at hit
  obtain ⟨tag,d,hd,loc⟩ := bulk_byte h hit
  have up := (inside h hx hi).1
  have lo : D.c.base x ≤ source D t x i := by unfold source origin; omega
  exact ⟨tag,⟨_,rfl⟩,source D t x i+d,⟨by omega,by omega,Nat.mod_one _,Nat.one_pos⟩,loc⟩

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.tile_read
#print axioms Lachesis.Backward.Main.Load.bulk_read
