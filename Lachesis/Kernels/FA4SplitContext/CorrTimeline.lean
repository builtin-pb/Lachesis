import Kernels.FA4SplitContext.CorrHandoffCells
import Kernels.FA4SplitContext.CorrFinalOrder
import Kernels.FA4SplitContext.SoftFeedReady

/-! # Tensor Memory order for every correction transfer
The exact recorded path determines the half, column, operation and sweep.
A rescale needs the next score and returns its credit before the next
matrix update. A terminal load sees all updates of its own half. -/
namespace Lachesis.FA4SplitContext.Corr.Fix
open Front Flow Prepare Tile Exec Block
open Soft.Feed (Commit Received)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread}
  {i : Nat} {e z : H.E} {x : Ev Dispatch.Location} {b : Access Dispatch.Location H.E .unit}

theorem Certified.timeline (C : Certified H) (F : Frame H) (U : H.Units)
    (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t) (K : Soft.Certified H)
    (ht : t.1.val=1) (hw : t.2.2.val/128=2)
    (ev : H.X.ev z=.own t (t,i) 0 x) (unit : H.X.ev e=.unit z b) :
    ∃ B : Block c, c.owner B.b (256*B.m) B.h B.s=t.2.1.val ∧
    ∃ u < 2, ∃ d < 128, b.fp=[cell t u d] ∧
      ((∃ j < turns c B.b B.s,
          (factors H B t (turns c B.b B.s-(j+1)) u).mask u ≠ 0 ∧
          ((x=.issue .tcLd ∧ ∃ v, b.op=.read .weak (.feed .tmem) v) ∨
           (x=.issue .tcSt ∧ b.op=.write .weak (Block.written H B t j u d))) ∧
          (∃ q, Commit H t.2.1.val u (j+1) q ∧ H.X.BasePath q e) ∧
          ∀ ⦃k q⦄, j<k → Received H t.2.1.val u .lower k q → H.X.BaseCause e q) ∨
       (x=.issue .tcLd ∧ (∃ v, b.op=.read .weak (.feed .tmem) v) ∧
          FinishedProducts H t.2.1.val u e)) := by
  obtain ⟨B,owner,_,P,ok,loc⟩ := C.locate U ht hw ev unit
  refine ⟨B,owner,?_⟩
  cases loc with
  | @load j u d hj hu hd run pos v =>
    refine ⟨u,hu,d,hd,rfl,.inl ⟨j,hj,run,.inl ⟨rfl,v,rfl⟩,?_⟩⟩
    exact between F K C ok owner ht hw hj hu (Soft.Feed.protocol F D G R K C hu)
      run ev (.inl rfl) unit rfl pos (by unfold sliceAt; omega) (by unfold sliceAt; omega)
  | @store j u d hj hu hd run pos =>
    refine ⟨u,hu,d,hd,rfl,.inl ⟨j,hj,run,.inr ⟨rfl,rfl⟩,?_⟩⟩
    exact between F K C ok owner ht hw hj hu (Soft.Feed.protocol F D G R K C hu)
      run ev (.inr rfl) unit rfl pos (by unfold sliceAt; omega) (by unfold sliceAt; omega)
  | @final u d hu hd pos v =>
    exact ⟨u,hu,d,hd,rfl,.inr ⟨rfl,⟨v,rfl⟩,final_order F D G R owner hu ev unit rfl pos⟩⟩

end Lachesis.FA4SplitContext.Corr.Fix
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Certified.timeline
