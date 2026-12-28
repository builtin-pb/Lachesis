import Kernels.FA4Backward.Main.Port
import Kernels.FA4Backward.Main.LoadExcludeCopy

/-! # Distinguish the signal at the end of a tile copy from
each of the atomic updates in an async reduction group. -/

namespace Lachesis.Backward.Main.Port
open Front Setup Script

set_option maxRecDepth 8192
set_option maxHeartbeats 800000

variable {S : Launches} {D : Setup S} {t : S.Thread}
  {i p c lo m k a : Nat} {ps : Nat → Prop} {u : Told} {tl : Tile}

theorem localBytes {addr n : Nat} :
    ∀ l ∈ D.localBytes t addr n, clear lo l := by
  intro l hl
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hl
  cases hb : bytesAt D.A.ℓ addr n with
  | none => simp [hb] at hz
  | some ls =>
    rw [hb,Option.getD_some] at hz
    obtain ⟨i,j,rfl⟩ := bytesAt.heap hb hz
    trivial

theorem sources (v : tl.Valid D.c) :
    ∀ l ∈ Tile.sources D tl, clear lo l := by
  intro l hl
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
  obtain ⟨hj,live⟩ := List.mem_filter.mp hj
  obtain ⟨i,A,_,_,_,eq⟩ := allocLoc_byte (v.location (D:=D) hj live)
  rw [Tile.host,eq]
  trivial

theorem tile {ls ld lf : List Place} {v w : Val}
    (src : ∀ l ∈ ls, clear lo l) (dst : ∀ l ∈ ld, clear lo l)
    (mb : ps p) (fill : ∀ l ∈ lf, clear lo l) :
    Good ps lo (tileRec ls ld (sharedBytes c p 8) lf k v w) := by
  refine ⟨by simp [tileRec,own,check,Ev.fp],?_⟩
  intro st hs b hb
  obtain rfl := List.mem_singleton.mp hs
  rcases List.mem_append.mp hb with hb|hb
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hb
    rcases hb with rfl|rfl|rfl
    · exact src
    · exact dst
    · exact barrier mb
  split at hb
  · simp at hb
  obtain rfl := List.mem_singleton.mp hb
  exact fill

theorem reduce (hp : lo ≤ p) : Good ps lo (Reduce.bulk D t p a k u) := by
  refine ⟨by simp [Reduce.bulk,Bulk.record,own,check,Ev.fp],?_⟩
  intro st hs b hb
  obtain rfl := List.mem_singleton.mp hs
  rcases List.mem_cons.mp hb with rfl|hb
  · exact shared hp
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hb
  change ∀ l ∈ Bulk.word (D.localBytes t a (4*k)) j, clear lo l
  exact fun l hl => localBytes _ (List.mem_of_mem_drop (List.mem_of_mem_take hl))

theorem peer (hp : ps 344) : Good ps 1024 (Compute.copyRecord t u) := by
  unfold Compute.copyRecord
  have low : 1024 ≤ Compute.landing t := by unfold Compute.landing; omega
  exact tile (shared (by decide)) (shared low) hp (by simp)

end Lachesis.Backward.Main.Port
#print axioms Lachesis.Backward.Main.Port.reduce
