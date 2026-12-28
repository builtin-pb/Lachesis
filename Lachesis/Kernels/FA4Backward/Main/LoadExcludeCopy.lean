import Kernels.FA4Backward.Main.LoadExcludeAct
import Kernels.FA4Backward.Main.TileBytes
import Kernels.FA4Backward.Main.LoadBulk

/-! # Publication bytes are absent from the copy engine's traffic

Check source, completion and both destination sets. Only the constant
stride separating this area of shared memory from the header is needed
for the payload. Use the union of copy and fill to avoid reducing a
swizzled footprint or reasoning about which rows the mask truncates. -/

namespace Lachesis.Backward.Main.Handle
open Front Setup Script

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {S : Launches} {D : Setup S} {t : S.Thread}
  {x : Buffer} {i p r : Nat} {a : Tile}

theorem heap_outside {s : Option Nat} {i j : Nat} : ¬Protected (s,.heap i j) := by
  rintro ⟨d,hd|hd|hd⟩
  · obtain ⟨k,_,eq⟩ := mem_sharedBytes.mp hd
    simp [FA4Causal.sm_eq] at eq
  · simp [Alloc.hand] at hd
  · simp [gate] at hd

theorem localBytes_outside {addr n : Nat} :
    ∀ l ∈ D.localBytes t addr n, ¬Protected l := by
  intro l hl
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hl
  cases hb : bytesAt D.A.ℓ addr n with
  | none => simp [hb] at hz
  | some ls =>
    rw [hb,Option.getD_some] at hz
    obtain ⟨i,j,rfl⟩ := bytesAt.heap hb hz
    exact heap_outside

theorem sources_outside (v : a.Valid D.c) :
    ∀ l ∈ Tile.sources D a, ¬Protected l := by
  intro l hl
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
  obtain ⟨hj,live⟩ := List.mem_filter.mp hj
  obtain ⟨i,A,_,_,_,eq⟩ := allocLoc_byte (v.location (D:=D) hj live)
  rw [Tile.host,eq]
  exact heap_outside

theorem tile_avoid {ls ld lm lf : List Place} {k : Nat} {v w : Val}
    (src : ∀ l ∈ ls, ¬Protected l) (dst : ∀ l ∈ ld, ¬Protected l)
    (mb : ∀ l ∈ lm, ¬Protected l) (fill : ∀ l ∈ lf, ¬Protected l) :
    Avoid (tileRec ls ld lm lf k v w) := by
  refine ⟨by simp [tileRec,Ev.fp],?_⟩
  intro st hs b hb
  obtain rfl := List.mem_singleton.mp hs
  rcases List.mem_append.mp hb with hb|hb
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl
    · exact src
    · exact dst
    · exact mb
  split at hb
  · simp at hb
  obtain rfl := List.mem_singleton.mp hb
  exact fill

theorem bulk_outside (hp : 292 ≤ p) (hr : r+8 ≤ 288 ∨ 292 ≤ r) :
    Outside t (Load.bulk D t x i p r) := by
  rintro m b ⟨⟨u,rfl⟩,_⟩
  unfold Load.record
  exact tile_avoid localBytes_outside (shared_outside (.inr hp)) (shared_outside hr) (by simp)

theorem tile_outside (v : a.Valid D.c) (hp : 292 ≤ p) (hr : r+8 ≤ 288 ∨ 292 ≤ r) :
    Outside t (.tile D t a p r) := by
  rintro m b ⟨⟨u,rfl⟩,_⟩
  unfold Tile.record
  refine tile_avoid (sources_outside v) ?_ (shared_outside hr) ?_
  · intro l hl
    exact shared_outside (.inr hp) l (Tile.footprint.mp (.inl hl))
  · intro l hl
    exact shared_outside (.inr hp) l (Tile.footprint.mp (.inr hl))

end Lachesis.Backward.Main.Handle
#print axioms Lachesis.Backward.Main.Handle.tile_outside
