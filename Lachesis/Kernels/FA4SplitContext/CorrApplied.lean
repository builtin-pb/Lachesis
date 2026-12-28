import Kernels.FA4SplitContext.CorrTransfer
import Kernels.FA4SplitContext.CorrRescale

/-! # Matrix input after each conditional rescale

Here the remaining equality belongs to the inter-warp argument. When
a warp executed the sweep, the cell it read must be the preceding MMA's
output. A bypassed sweep needs no such read. -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile
open FA4Causal (Rescaled)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {t : S.Thread}
  {j u e o : Nat}

noncomputable def adjusted (H : History c S p f a) (B : Block c) (t : S.Thread) (j u e o : Nat) :=
  if (factors H B t (turns c B.b B.s-(j+1)) u).mask u = 0 then o
  else written H B t j u e

theorem rescale (Q : Along 0 (itinerary H B t) (H.runs t))
    (warp : t.2.2.val/128=2) (hj : j < turns c B.b B.s) (hu : u<2) (he : e<128)
    (input : let F := factors H B t (turns c B.b B.s-(j+1)) u
             F.mask u ≠ 0 → F.previous (e/16) (e%16) = o) :
    Rescaled ((factors H B t (turns c B.b B.s-(j+1)) u).factor (S.prog.env t).lane)
      o (adjusted H B t j u e o) := by
  unfold adjusted
  split
  · exact Factors.omitted _ ‹_› _ _
  rename_i run
  have hg : e/16 < 8 := by omega
  let F := factors H B t (turns c B.b B.s-(j+1)) u
  obtain ⟨_,store⟩ := slice_get H B t hj hu hg run
  obtain ⟨s,hs,shape,_⟩ := Q.visit store
  have name := Q.record (fun _ h => trace_active warp h) store hs
  have mul := performed shape (by simp [rowCells]) (d:=e%16) (by omega)
    (F.small _ (S.prog.env t).lane.isLt) (F.fit _ hg _ (by omega))
  left
  rw [written,name,← input run]
  exact mul

end Lachesis.FA4SplitContext.Corr.Fix.Block
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.rescale
