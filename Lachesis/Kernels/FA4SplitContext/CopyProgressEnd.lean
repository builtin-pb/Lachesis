import Kernels.FA4SplitContext.CopyProgressStart

/-! # Once all K,V stages have returned, the last probes drain the ring -/
namespace Lachesis.FA4SplitContext.Tile.Loader.Progress
open Front Flow Prepare Exec
open Corr.Fix (Block)
open Matrix (Reader)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {σ : Stall c S p f a} {t v l : S.Thread} {B : Block c} {R : Runner σ.H B t}
  {M : Reader σ.H B l}

theorem finished (rnd : σ.Round 1) (U : σ.H.Units) (ready : Ready σ R M)
    (returned : ∀ k<2*Soft.size B, ∃ e, M.Gave k e)
    (final : Final σ t.2.1.val) (h : InWarp R v) : σ.Finished v := by
  rcases (team R rnd).lanes h with ⟨fin,_⟩|⟨j,pending⟩
  · exact fin
  obtain ⟨d,_,stall⟩ := descend rnd h pending
  have lower : base B+endAt (Soft.size B) ≤ d := by
    by_contra! small
    exact advance rnd U ready (initial rnd U M) le_rfl
      (fun k hk _ _ => returned _ (by omega)) d small stall
  obtain ⟨_,w,i,b,fp,odd,hw,test,wait,read⟩ := stall
  exfalso
  cases test with
  | @enter k hk sel =>
    have := room hk
    omega
  | query hu sel =>
    have := (Soft.extent B σ.H.contract).1
    unfold endAt ask at lower
    omega
  | @drain k le lt =>
    refine ready lt (fun n _ hn => paid rnd U ready hn (fun _ => returned _ (by omega)))
      (fun _ => returned _ (by omega)) ?_ hw.launch hw.cta hw.warp (sel:=false)
      (by intro no;cases no) wait read
    rintro ⟨_,post⟩
    exact le.not_gt post.bound
  | finish where_ _ => exact final hw.launch hw.cta hw.warp where_ wait read

end Lachesis.FA4SplitContext.Tile.Loader.Progress
#print axioms Lachesis.FA4SplitContext.Tile.Loader.Progress.finished
