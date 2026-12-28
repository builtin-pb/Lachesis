import Kernels.FA4SplitContext.SoftDescent
import Kernels.FA4SplitContext.SoftNeed

/-! # Progress of warps zero through seven

Given a pending event, choose a lane that is held outside the warp.
Its prefix contains at most as many warp instructions as that of
the original lane. -/
namespace Lachesis.FA4SplitContext.Soft
open Front Flow Prepare Exec Tile
open Dispatch (Location Record)
open Corr.Fix (Block)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {σ : Stall c S p f a} {b : σ.E} {B : Block c}
  (C : Certified σ.H) (R : Corr.Fix.Certified σ.H)
  (rnd : σ.Round 1) (ht : t.1.val=1) (hw : t.2.2.val<256)

include C R rnd ht hw

theorem idle_progress (ended : c.tickets c.batch ≤ t.2.1.val) (wait : σ.Waiting t b) :
    ¬ (Matrix.Gate.phases σ.H).Filled t.2.1.val 0 := by
  obtain ⟨_,_,u,hu,hx,uw,_,_,stuck,_⟩ := descend (rows:=standby c p f)
    rnd (x:=t.2.1.val) (w:=t.2.2.val/32)
    (fun u hu ux uw => C.idle_span hu uw (by omega) (by rw [ux]; exact ended))
    ht rfl rfl wait
  rw [← hx]
  exact idle_needs C R rnd hu (by omega) stuck

theorem progress (D : W15.Domains σ.H) (G : W15.Setup σ.H) (returns : W15.Returns σ.H)
    (owner : c.owner B.b (256*B.m) B.h B.s = t.2.1.val) (wait : σ.Waiting t b) :
    ∃ i, Prefix σ.H t (trace p f t B (actual σ.H t B)) i ∧
      ∃ u : S.Thread, u.1.val=1 ∧ u.2.1.val=t.2.1.val ∧ u.2.2.val/32=t.2.2.val/32 ∧
      ∃ j, Prefix σ.H u (trace p f u B (actual σ.H u B)) j ∧ Need σ u B j ∧
        meetings ((trace p f u B (actual σ.H u B)).take j) ≤
          meetings ((trace p f t B (actual σ.H t B)).take i) := by
  obtain ⟨i,pre,u,hu,hx,uw,j,earlier,stuck,le⟩ :=
    descend (rows:=fun v => trace p f v B (actual σ.H v B)) rnd
      (x:=t.2.1.val) (w:=t.2.2.val/32)
      (fun u hu ux uw => C.active_span hu uw (by omega) B (owner.trans ux.symm))
      ht rfl rfl wait
  exact ⟨i,pre,u,hu,hx,uw,j,earlier,active_needs C R D G returns rnd hu (by omega)
    (owner.trans hx.symm) stuck,le⟩

end Lachesis.FA4SplitContext.Soft
#print axioms Lachesis.FA4SplitContext.Soft.progress
