import Kernels.FA4SplitContext.StreamStop
import Kernels.FA4SplitContext.SoftRegion
import Kernels.FA4SplitContext.SoftActivity
import Kernels.FA4SplitContext.CorrActive

/-! # Termination of the two softmax groups and the correction group -/

namespace Lachesis.FA4SplitContext
open Front Flow Prepare
open Dispatch (Location)
variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {σ : Stall c S p f a} {z : State}
open Corr.Fix (Block)
set_option maxRecDepth 32768

namespace Soft
open Tile

/- Use the setup, loop and pickup from the decoded path with the end
state supplied by the stalled run. -/
set_option maxHeartbeats 1300000 in
private theorem simulate (H : History c S p f a) (ht : t.1.val = 1)
    (hw : t.2.2.val < 256) (B : Block c)
    (owner : c.owner B.b (256*B.m) B.h B.s = t.2.1.val) (D : Transcript) :
    Sim (S.prog.env t) (fun _ _ => True) (Prepare.script (S.prog.env t)) (fuel B)
      (S.prog.env t).start (trace p f t B D) := by
  have code := Tile.text H ht
  have ticket := H.contract.decode_owner B.hb B.hm B.hh B.hs
  dsimp only at ticket
  rw [owner] at ticket
  obtain ⟨lo,hi,_,_,s⟩ := ticket
  simp only [trace,priorBlock,List.append_assoc,List.cons_append]
  refine start_path H ht hw ?_
  refine select code H.contract (Tile.layout H ht) B.hb lo hi ?_
  refine divide code H.contract hw B.hb lo hi ?_
  rw [s]
  refine configure H ht hw ?_
  refine bounds H ht ?_
  refine process (n:=15) H ht hw ?_
  exact receive (n:=0) H ht hw

end Soft

namespace Stall

private theorem stop_of_fits {es : List (Entry Location)} {n : Nat}
    (pres : σ.H.Present t)
    (run : Run (S.prog.env t) (S.prog.env t).start (σ.runs t) z)
    (stuck : ∀ r y, ¬Valid (S.prog.env t) z r y)
    (cert : Corr.Fix.FitsRun σ.H t es n)
    (sim : Sim (S.prog.env t) (fun _ _ => True) (script (S.prog.env t)) n (S.prog.env t).start es)
    (active : ∀ x ∈ es, x.Active) (last_ : Tile.leave ∈ es) : σ.Finished t := by
  obtain ⟨P⟩ := segment sim run.issues
  exact stop_of_path pres stuck (cert.exact_path pres active P) last_

theorem stop_soft (C : Soft.Certified σ.H) (ht : t.1.val=1) (hw : t.2.2.val<256)
    (pres : σ.H.Present t)
    (run : Run (S.prog.env t) (S.prog.env t).start (σ.runs t) z)
    (stuck : ∀ r y, ¬Valid (S.prog.env t) z r y) : σ.Finished t := by
  rcases lt_or_ge t.2.1.val (c.tickets c.batch) with live|idle
  · obtain ⟨B,owner⟩ := Soft.live_block σ.H live
    refine stop_of_fits pres run stuck (C.active ht hw B owner)
      (Soft.simulate σ.H ht hw B owner _) Soft.trace_active ?_
    simp [Soft.trace,Soft.pickup,Soft.closing]
  refine stop_of_fits pres run stuck (C.idle ht hw idle)
    (Soft.start_path σ.H ht hw (Soft.idle (n:=0) σ.H ht hw idle)) Soft.standby_active ?_
  simp [Soft.standby,Soft.closing]

theorem stop_correction (K : Corr.Fix.Certified σ.H)
    (ht : t.1.val=1) (hw : t.2.2.val/128=2)
    (pres : σ.H.Present t)
    (run : Run (S.prog.env t) (S.prog.env t).start (σ.runs t) z)
    (stuck : ∀ r y, ¬Valid (S.prog.env t) z r y) : σ.Finished t := by
  rcases lt_or_ge t.2.1.val (c.tickets c.batch) with live|idle
  · obtain ⟨B,owner⟩ := Soft.live_block σ.H live
    refine stop_of_fits pres run stuck (K.active ht hw B owner)
      (Corr.Fix.enter σ.H ht hw (B.walk σ.H ht (n:=0) owner
        (B.factors σ.H t) (B.finals σ.H t) (B.packed σ.H t)))
      (fun _ hx => Block.trace_active hw hx) ?_
    simp [Block.itinerary,Block.trace,Block.script,Block.ending,
      Corr.Fix.handoff,Corr.Fix.pickup,Corr.Fix.closing]
  refine stop_of_fits pres run stuck (K.idle ht hw idle)
    (Corr.Fix.enter σ.H ht hw (Corr.Fix.unused (n:=0) σ.H ht idle))
    (fun _ hx => Corr.Fix.standby_active hw hx) ?_
  simp [Corr.Fix.standby,Corr.Fix.closing]

end Stall
end Lachesis.FA4SplitContext

#print axioms Lachesis.FA4SplitContext.Stall.stop_soft
#print axioms Lachesis.FA4SplitContext.Stall.stop_correction
