import Kernels.FA4Backward.Main.LoadReadIssued
import Kernels.FA4Backward.Main.LoadReadHost
import Kernels.FA4Backward.Bounded

/-! # Loader in the paired MMA rank

Elect the actual issuer in warp 13, using the same full mask as the
program. The record names the absolute query tile. CTA rank changes
neither that number nor the query loop length.
-/

namespace Lachesis.Backward.Main.Load
open Front Setup

set_option maxHeartbeats 950000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {H : History S}
    {t u : S.Thread} {h i j : Nat}

theorem sender (h₀ : Active D t) (hh : h < 2) :
    ∃! u, Active D u ∧ block u = block t - block t%2 + h ∧
      warp u = 13 ∧ lane u = leader D u := by
  obtain ⟨v,⟨hv,clu,rank,tidEq⟩,_⟩ := D.rank_thread (t:=t) h₀.launch hh
    (show 416 < 512 by decide)
  rw [D.main t h₀.launch,D.main_rank] at rank
  rw [D.main t h₀.launch,(D.main_even _).1,(D.main_even _).1] at clu
  have cta : block v = block t - block t%2 + h := by omega
  have role : warp v = 13 := by unfold warp; rw [tidEq]
  obtain ⟨u,⟨⟨lu,bu,wu⟩,e⟩,only⟩ := Active.leader_unique (D:=D) (t:=v) ⟨hv⟩
  refine ⟨u,⟨⟨lu.symm.trans hv⟩,bu.symm.trans cta,wu.symm.trans role,e⟩,?_⟩
  rintro x ⟨hx,b,w,y⟩
  exact only x ⟨⟨hv.trans hx.launch.symm,cta.trans b.symm,role.trans w.symm⟩,y⟩

theorem peer_record (all : S.prog.Executes H.runs H.X) (hc : S.prog.Complete H.runs)
    (ht : Active D t) (even : block t%2 = 0) (hh : h < 2)
    (hi : i < work D t) (hj : j < 2) (f : Tile.Plane) :
    ∃ u, Active D u ∧ block u = block t+h ∧ warp u = 13 ∧ lane u = leader D u ∧
      ∃ n : Nat, ∃ y, (H.runs u)[n]? = some
      (Tile.record D u (f.load D u (firstTile D t+i) j) (f.start j) f.barrier y) := by
  obtain ⟨u,⟨hu,cta,role,e⟩,_⟩ := sender ht hh
  rw [even,Nat.sub_zero] at cta
  have first : firstTile D u = firstTile D t := by
    rw [firstTile,firstTile,(peer_indices D even cta hh).2.2.2]
  have iter : i < work D u := by rwa [work,first]
  refine ⟨u,hu,cta,role,e,?_⟩
  rw [← first]
  exact emitted role (Main.complete all hc hu) e iter hj f

theorem same_record (all : S.prog.Executes H.runs H.X) (hc : S.prog.Complete H.runs)
    (ht : Active D t) (hi : i < work D t) :
    ∃ u, Active D u ∧ block u = block t ∧ warp u = 13 ∧ lane u = leader D u ∧
      (∃ n : Nat, ∃ y, (H.runs u)[n]? = some
        (record D u .dot (firstTile D t+i) 214528 48 y)) ∧
      (∃ n : Nat, ∃ y, (H.runs u)[n]? = some
        (record D u .log₂ (firstTile D t+i) 214016 32 y)) := by
  obtain ⟨u,⟨hu,cta,role,e⟩,_⟩ := sender ht (Nat.mod_lt (block t) Nat.two_pos)
  rw [Nat.sub_add_cancel (Nat.mod_le _ _)] at cta
  have first : firstTile D u = firstTile D t := by unfold firstTile pairX; rw [cta]
  have iter : i < work D u := by rwa [work_eq D cta]
  refine ⟨u,hu,cta,role,e,?_⟩
  rw [← first]
  exact statistics role (Main.complete all hc hu) e iter

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.sender
#print axioms Lachesis.Backward.Main.Load.peer_record
#print axioms Lachesis.Backward.Main.Load.same_record
