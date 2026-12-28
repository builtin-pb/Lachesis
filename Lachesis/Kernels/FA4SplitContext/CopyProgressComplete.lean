import Kernels.FA4SplitContext.CopyProgressEnd
import Kernels.FA4SplitContext.CopyProgressQuery
import Kernels.FA4SplitContext.MatrixProgressHandoff
import Kernels.FA4SplitContext.SoftNeed

/-! # Closing the loader warp after the correction warp
The end consumes the scheduler mailbox, the correction handoff and
the last Q stage in both directions. -/
namespace Lachesis.FA4SplitContext.Tile.Loader.Progress
open Front Flow Prepare Exec
open Corr.Fix (Block)
open Matrix (Reader)
open Soft.Link (Lane)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {σ : Stall c S p f a} {t v l w : S.Thread} {B : Block c} {R : Runner σ.H B t}
  {M : Reader σ.H B l}

theorem final_ready (A : Matrix.Progress.Bank σ w B) (U : σ.H.Units) (ready : Ready σ R M)
    (returned : ∀ k<2*Soft.size B, ∃ e, M.Gave k e)
    (arrived : ∀ ⦃u⦄, Soft.Link.Lane w.2.1.val 2 u → σ.Finished u) : Final σ t.2.1.val := by
  intro v ht same _ o i b where_ wait test
  rcases where_ with rfl|rfl|rfl|rfl
  · obtain ⟨_,_,ev,raw⟩ := test
    exact W15.full_answer R.lane.inputs R.lane.setup ht (A.round.blocked _ ht _ wait) wait.1 ev raw
      (Soft.published R.lane.inputs R.lane.setup A.mailbox A.round ht
        (Soft.live_of_owner σ.H (R.owner.trans same.symm)))
  · exact A.handoff arrived ht (same.trans (R.owner.symm.trans A.owner)) wait test
  · have pos := (Soft.extent B σ.H.contract).1
    exact back A.round U R M (returned (2*Soft.size B-1) (by omega)) ht same
      (u:=1) (by decide) wait test
  exact q_answer A.round U ready ht same (u:=1) (by decide) wait test

theorem complete (A : Matrix.Progress.Bank σ w B) (U : σ.H.Units) (ready : Ready σ R M)
    (returned : ∀ k<2*Soft.size B, ∃ e, M.Gave k e)
    (arrived : ∀ ⦃u⦄, Soft.Link.Lane w.2.1.val 2 u → σ.Finished u)
    (ht : v.1.val=1) (owner : c.owner B.b (256*B.m) B.h B.s=v.2.1.val)
    (hw : v.2.2.val/32=14) : σ.Finished v :=
  finished A.round U ready returned (final_ready A U ready returned arrived)
    ⟨ht,owner.symm.trans R.owner,hw⟩

end Lachesis.FA4SplitContext.Tile.Loader.Progress
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Progress.complete
