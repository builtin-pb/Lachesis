import Kernels.FA4SplitContext.FBarriers
import Kernels.FA4SplitContext.PrepareRegular
import Proofs.Kit.Warp.Protect

/-! # The full CTA barrier

An actor supplies the environment at this CTA. Barrier zero is
the ordinary all-thread barrier shared with the scheduler proof. -/
namespace Lachesis.FA4SplitContext.Tile.Input.Named
open Front Flow Exec
open Dispatch (Location)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {done : Prop}

theorem zero (F : Frame H) (ht : t.1.val=1) :
    H.X.Protected ((S.prog.env t).bar 0) done := by
  have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Location S.host).Lone ((S.prog.env t).bar 0) :=
    by rw [History.bar]; infer_instance
  have word := H.barWord t (barriers F) ht
  refine .resource ?_ ?_ (fun _ _ hi hj hl hk => word.atomic hl hk hi hj)
    (fun ni hit => (Prepare.barrier_proper H (t:=t) (barriers F) ht hit ni).defined)
    (fun _ _ wr ni hit _ => (Prepare.barrier_proper H (t:=t) (barriers F) ht hit ni).free wr)
  · rw [History.bar,ht]
    simp only [H.graph.space,Launches.prog,Option.bind_some,H.launches]
    rfl
  intro e _ ni hit
  obtain ⟨_,_,_,_,⟨_,ev⟩|⟨_,_,ev⟩⟩ := H.bar_events t (barriers F) ht hit ni <;>
    exact ⟨by rw [Exec.Reads,acc?,ev];rfl,by rw [obj,acc?,ev];rfl⟩

end Lachesis.FA4SplitContext.Tile.Input.Named
#print axioms Lachesis.FA4SplitContext.Tile.Input.Named.zero
