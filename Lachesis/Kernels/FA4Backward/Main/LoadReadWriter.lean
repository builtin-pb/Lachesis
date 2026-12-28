import Kernels.FA4Backward.Main.LoadReadTileGet
import Kernels.FA4Backward.Main.LoadReadBefore
import Kernels.FA4Backward.Main.LoadReadLabel
import Kernels.FA4Backward.Bounded

/-! # One warp-13 tensor store in a particular phase

A fill comprises the two disjoint data parts of one instruction. Its
phase and split number determine the instruction even when several
matrices share a barrier and for the persistent planes. -/

namespace Lachesis.Backward.Main.Load
open Front Setup Exec
open FA4Causal (sm sm_eq)

set_option maxHeartbeats 1100000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {H : History S} {pos : S.Thread → Nat → Nat}
    {u t : S.Thread} {n i j c k : Nat} {f : Tile.Plane} {y : Told}
    {x o r : H.E} {l : Place}

structure Writer (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat)
    (u : S.Thread) (f : Tile.Plane) (i j : Nat) (x : H.E) : Prop where
  active : Active D u
  role : warp u = 13
  chosen : lane u = leader D u
  turn : i < work D u
  split : j < 2
  event : ∃ y o, (H.runs u)[pos u (Feed.tensorAt D u f i j)]? =
      some (Tile.record D u (f.load D u (firstTile D u+i) j) (f.start j) f.barrier y) ∧
    H.X.ev o = .own u (u,pos u (Feed.tensorAt D u f i j)) 0 (.issue .bulkMb) ∧
    H.X.issueOf x = some o
  numeric : H.X.obj x = false
  writes : H.X.Writes x

theorem shared_identity (S : Launches) {ls : List Place}
    (dom : ∀ l ∈ ls, ∃ c p, l = (some 1,sm c p)) :
    ls.map (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).byte = ls := by
  conv => rhs; rw [← List.map_id ls]
  apply List.map_congr_left
  intro l h
  obtain ⟨_,_,rfl⟩ := dom l h
  exact Launches.byte_own (fun _ _ => by simp [sm_eq])

namespace Writer

theorem footprint (a : Writer D H pos u f i j x) (all : S.prog.Executes H.runs H.X)
    (hit : H.X.In x l) :
    l ∈ sharedBytes (block u) (f.start j) (128*f.rows) := by
  obtain ⟨_,_,hr,own,part⟩ := a.event
  obtain ⟨b,ev,_,_,inside⟩ := tile_body all hr own part a.writes a.numeric
  rw [In,fp_unit ev,shared_identity S] at hit
  · exact inside l hit
  intro z hz
  obtain ⟨_,_,eq⟩ := mem_sharedBytes.mp (inside z hz)
  exact ⟨_,_,eq.symm⟩

theorem source (a : Writer D H pos u f i j x) (all : S.prog.Executes H.runs H.X)
    (own : H.X.ev o = .own u (u,pos u (Feed.tensorAt D u f i j)) 0 (.issue .bulkMb)) :
    H.X.issueOf x = some o := by
  obtain ⟨_,_,hr,issue,part⟩ := a.event
  unfold Tile.record at hr
  obtain ⟨_,_,_,_,_,_,_,_,_,_,single,_⟩ := tile_events all hr
  rw [(single _ _ own).trans (single _ _ issue).symm]
  exact part

theorem site (a : Writer D H pos u f i j x) (b : Writer D H pos t f k n r)
    (same : block t = block u)
    (phase : Feed.tileNo f k = Feed.tileNo f i) (split : Feed.splitNo f n = Feed.splitNo f j) :
    t = u ∧ Feed.tensorAt D t f k n = Feed.tensorAt D u f i j := by
  have e : t = u := by
    obtain ⟨v,_,one⟩ := Main.Active.leader_unique a.active
    have hu := one u ⟨⟨rfl,rfl,rfl⟩,a.chosen⟩
    exact (one t ⟨⟨a.active.launch.trans b.active.launch.symm,same.symm,
      a.role.trans b.role.symm⟩,b.chosen⟩).trans hu.symm
  subst t
  exact ⟨rfl,by rw [Feed.tensorAt,Feed.tensorAt,Feed.seat,Feed.seat,phase,split]⟩

end Writer

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.Writer.site
