import Kernels.FA4SplitContext.SoftRule
import Kernels.FA4SplitContext.W15Results

/-! # The two last words of a termination message

The earlier acquire is at a known script position. Its record is
visible whenever the load of the two words is visible. -/
namespace Lachesis.FA4SplitContext.Prepare
open Front Flow Tile
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {H : History c S p f a} {m n j k pc wait : Nat}
  {z : State} {xs : List (Entry Location)}
  {P : Combine.Path H t xs z n} {K : W15.Table}

theorem Rule.packet (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (ht : t.1.val = 1) (live : t.2.1.val < c.tickets c.batch)
    (prior : xs[k]? = some (Tile.observe wait (shared t.2.1.val 2368 8) false)) (lt : k < j) :
    Rule P K m j (twins pc (shared t.2.1.val 2392 4) (shared t.2.1.val 2396 4) c.batch 0) := by
  refine .plain ?_ ?_
  · rintro _ ⟨_,_,rfl⟩; simp
  rintro i r point hr ⟨v,w,rfl⟩ vis
  obtain ⟨before,_,seen,⟨a,d,rfl⟩,_⟩ := point.prior lt prior
  obtain ⟨e,ev⟩ := vis (k:=0) (j:=0) rfl
  obtain ⟨w',ew⟩ := vis (k:=0) (j:=1) rfl
  have shown := H.visible_before ev before seen
  obtain ⟨q,eq⟩ := shown (k:=1) (j:=0) rfl
  have left := W15.message F D G ht live (s:=2) (by decide) ev eq before
  have right := W15.message F D G ht live (s:=3) (by decide) ew eq before
  rw [left,right]
  rfl

end Lachesis.FA4SplitContext.Prepare
