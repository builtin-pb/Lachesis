import Kernels.FA4SplitContext.CombineReady
import Kernels.FA4SplitContext.StreamSupply
import Kernels.FA4SplitContext.FVisitLane
import Kernels.FA4SplitContext.FProtectedGraph
import Kernels.FA4SplitContext.CorrVerified
import Kernels.FA4SplitContext.SoftCertified
import Kernels.FA4SplitContext.MatrixCellRelease

/-! # Recovering forward prefixes and completion from the third launch -/
namespace Lachesis.FA4SplitContext
open Front Flow
variable {c : Call} {S : Launches} {p f a : Launched} {H : History c S p f a}

theorem History.forward_traces (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t) (U : H.Units)
    (A : Prepare.Replies H) (L : Tile.Matrix.Tensor.LoadsMet H ∨ ∀ t, H.Present t) :
    Soft.Certified H ∧ Corr.Fix.Certified H := by
  have N := Numeric.numeric F (Tile.Matrix.Tensor.cells_numeric F L)
  exact ⟨Soft.verified F D G R N U A,Corr.Fix.verified F D G R N U A⟩

theorem History.forward_exits (U : H.Units) (all : ∀ t, H.Present t)
    (supply : Combine.Supply H) (done : S.prog.Complete H.runs) :
    ∀ t : S.Thread, t.1.val=1 → ∃ q k e, H.X.ev e=.own t q k .exit := by
  have hb := H.contract.selection.1
  have hi : 0<c.nq 0 := Nat.sub_pos_of_lt (H.contract.lengths.2.2 0 hb).1
  obtain ⟨t,active,_⟩ := Combine.at_row H hb hi (h:=0) (j:=0) (by decide) (by decide)
  have ht := active.third
  obtain ⟨_,run,ex⟩ := done.run (done.not_cancels H.no_cancel) t
  obtain ⟨_,_,R⟩ := Combine.route H ht
  obtain ⟨A⟩ := R.complete (Frame.whole all) supply U (all t) run ex
  obtain ⟨i,hx⟩ := List.mem_iff_getElem?.mp R.exit
  obtain ⟨_,hr,rfl,_⟩ := A.visit hx
  obtain ⟨e,ev⟩ := all t (i:=A.pos i) (k:=0) (j:=0) (x:=.exit) (by rw [ownAt,hr]; rfl)
  obtain ⟨_,entry,_⟩ := H.started (by omega) ev (by intro h; cases h)
  exact fun _ hu => Corr.Fix.correction_exit ht entry hu

end Lachesis.FA4SplitContext
#print axioms Lachesis.FA4SplitContext.History.forward_traces
#print axioms Lachesis.FA4SplitContext.History.forward_exits
