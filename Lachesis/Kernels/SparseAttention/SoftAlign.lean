import Kernels.SparseAttention.SoftProfile
import Kernels.SparseAttention.SoftTraceVote

/-! # Within-warp agreement through the optional loads

Each lane's meeting clock advances by the same amount as its warp's,
including when a rescale is skipped or the row's final output is zero.
The two warps sharing a head can have different clocks. -/

namespace Lachesis.SparseAttention.Soft
open Front
variable {k : KLaunch} {d : KDecoded} {runs : Thread k → List Rec}
  {s t : Thread k} {w v : Profile} {r I m : Nat}

private theorem vote_eq {xs ys : List Tree.Item} {p q : Nat → Nat}
    {i j a b pc : Nat} {u u' z z' : Bool} {f g : Bool → Tree}
    (met : (k.prog d).Met runs) (cta : s.1 = t.1) (warp : wp s = wp t) (clock : a = b)
    (px : Tree.Positions (runs s) xs p) (py : Tree.Positions (runs t) ys q)
    (left : Site xs i a (Tree.vote s pc u f) (fun x => z = (voteOf .any x.told.ins != 0)))
    (right : Site ys j b (Tree.vote t pc u' g) (fun x => z' = (voteOf .any x.told.ins != 0))) :
    z = z' := by
  obtain ⟨_,ins,h,answer⟩ := left.offer (runs := runs) px.here
  obtain ⟨_,other,h',answer'⟩ := right.offer (runs := runs) py.here
  rw [cta,warp,clock] at h
  have eq : ins = other := funext fun l => Option.ext fun o =>
    (met _ _ _ _ _ _ _ h l o).trans (met _ _ _ _ _ _ _ h' l o).symm
  rw [answer,answer',eq]

namespace Profile.Valid

theorem sync (W : w.Valid s (runs s) r I m) (V : v.Valid t (runs t) r I m)
    (met : (k.prog d).Met runs) (cta : s.1 = t.1) (warp : wp s = wp t) :
    (∀ j < tiles k r, (w.stage j).m = (v.stage j).m ∧
      (w.stage j).tile.moves = (v.stage j).tile.moves) ∧
    (w.terminal k r).m = (v.terminal k r).m ∧ w.last.live = v.last.live ∧
    w.after s r = v.after t r := by
  have each : ∀ j < tiles k r, (w.stage j).m = (v.stage j).m ∧
      (w.stage j).tile.moves = (v.stage j).tile.moves := by
    intro j
    induction j with
    | zero =>
      intro hj
      have x := W.steps 0 hj
      have y := V.steps 0 hj
      have eq : (w.stage 0).m = (v.stage 0).m :=
        (show (w.stage 0).m = m from x.count).trans y.count.symm
      exact ⟨eq,vote_eq met cta warp (congrArg (·+6) eq) x.body y.body x.sites.vote y.sites.vote⟩
    | succ j ih =>
      intro hj
      obtain ⟨hm,hmoves⟩ := ih (by omega)
      have x := W.steps _ hj
      have y := V.steps _ hj
      have eq : (w.stage (j+1)).m = (v.stage (j+1)).m := by
        rw [x.count,y.count]
        change (w.stage j).m + 7 + scaleMeets j (w.stage j).tile.moves =
          (v.stage j).m + 7 + scaleMeets j (v.stage j).tile.moves
        rw [hm,hmoves]
      exact ⟨eq,vote_eq met cta warp (congrArg (·+6) eq) x.body y.body x.sites.vote y.sites.vote⟩
  have same : (w.terminal k r).m = (v.terminal k r).m := by
    obtain ⟨hm,hmove⟩ := each (tiles k r-1) (by have := two_le_tiles k r; omega)
    simp only [terminal,finalStage,Stage.after,hm,hmove]
  have yes := vote_eq met cta warp (congrArg (·+1) same) W.stats V.stats W.endSites.vote V.endSites.vote
  refine ⟨each,same,yes,?_⟩
  unfold after Output.meets
  rw [same,yes,warp]

end Profile.Valid
end Lachesis.SparseAttention.Soft
#print axioms Lachesis.SparseAttention.Soft.Profile.Valid.sync
