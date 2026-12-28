import Kernels.FA4SplitContext.CopyProgressComplete
import Kernels.FA4SplitContext.KVReady

/-! # Progress of the copy and matrix warps at a stall -/
namespace Lachesis.FA4SplitContext.Tile.Loader.Progress
open Front Flow Prepare Exec
open Corr.Fix (Block)
open Matrix (Reader)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {σ : Stall c S p f a} {t v l w : S.Thread} {B : Block c}

private theorem ready (rnd : σ.Round 1) (U : σ.H.Units) (M : Reader σ.H B l) :
    ∃ t : S.Thread, ∃ R : Runner σ.H B t, Ready σ R M := by
  obtain ⟨t,_,⟨R⟩⟩ := runner M.frame M.domains M.setup M.receipt M.lane.1 M.owner
  exact ⟨t,R,KV.loader_ready rnd U R M⟩

theorem supply (rnd : σ.Round 1) (U : σ.H.Units) : Matrix.Progress.Supply σ := by
  constructor
  · intro t l B M ht same warp u i b hu wait test
    obtain ⟨_,_,run⟩ := ready rnd U M
    exact query rnd U run ht same warp hu wait test
  intro t l B M ht same _ k i b hk returned no wait test
  obtain ⟨_,_,run⟩ := ready rnd U M
  exact KV.matrix_ready rnd U (paid rnd U run hk returned) no ht same wait test

theorem finish (A : Matrix.Progress.Bank σ w B) (U : σ.H.Units) (M : Reader σ.H B l)
    (returned : ∀ k<2*Soft.size B, ∃ e, M.Gave k e)
    (arrived : ∀ ⦃u⦄, Soft.Link.Lane w.2.1.val 2 u → σ.Finished u)
    (ht : v.1.val=1) (owner : c.owner B.b (256*B.m) B.h B.s=v.2.1.val)
    (hw : v.2.2.val/32=14) : σ.Finished v := by
  obtain ⟨_,_,run⟩ := ready A.round U M
  exact complete A U run returned arrived ht owner hw

end Lachesis.FA4SplitContext.Tile.Loader.Progress
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Progress.supply
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Progress.finish
