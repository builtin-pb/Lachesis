import Kernels.FA4SplitContext.KVOrder

/-! # The two matrix instructions read different halves of the exchange -/
namespace Lachesis.FA4SplitContext.Tile.KV
open Front Flow Exec Ring2
open Corr.Fix (Block)
open Loader (Runner)
open Matrix (Reader)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {B : Block c}
  {R : Runner H B t} {M : Reader H B u} {s i j k m n d p' : Nat}
  {e w q : H.E} {full : Bool}
variable {z : H.E} {tag : Nat} {b : Nat × Nat} {ws : Bool}
open Matrix

theorem score (hj : j<Soft.size B) (hs : s<2) (hd : d<12)
    (pt : Combine.Point M.path i (Leader.base c p u B.b+Index.q s j d))
    (ev : H.X.ev z=.own u (u,i) 0 (.issue (.mma tag b ws)))
    (edge : H.X.IssueEdge z e) : Use M (2*j) e := by
  obtain ⟨q,got,path⟩ := M.score_before hs hj pt ev
  exact ⟨by omega,⟨q,got,path.trans edge.base⟩,
    fun _ gave => gave.completed pt ev edge (Index.score_give _ hs hd)⟩

theorem value (hj : j<Soft.size B) (hs : s<2) (hd : d<4)
    (pt : Combine.Point M.path i (Leader.base c p u B.b+Index.v (Soft.size B-1) s j d))
    (ev : H.X.ev z=.own u (u,i) 0 (.issue (.mma tag b ws)))
    (edge : H.X.IssueEdge z e) : Use M (2*j+1) e := by
  obtain ⟨q,got,path⟩ := M.value_before hs hj pt ev
  exact ⟨by omega,⟨q,got,path.trans edge.base⟩,
    fun _ gave => gave.completed pt ev edge (Index.value_give hs hd)⟩

end Lachesis.FA4SplitContext.Tile.KV
#print axioms Lachesis.FA4SplitContext.Tile.KV.value
