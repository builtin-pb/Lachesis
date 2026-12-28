import Kernels.FA4SplitContext.StreamStop
import Kernels.FA4SplitContext.MatrixReadback
import Kernels.FA4SplitContext.RelayReceipt
import Kernels.FA4SplitContext.CopyPlan
import Kernels.FA4SplitContext.W15LoaderPath

/-! # Termination of the matrix, relay and loader warps

Each decoded script contains an exit after the last synchronization.
The choice made by the loader election cannot remove that exit. -/

namespace Lachesis.FA4SplitContext
open Front Flow Prepare
open Dispatch (Location)
variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {σ : Stall c S p f a} {z : State}
open Tile
set_option maxRecDepth 16384

namespace Stall
variable (D : W15.Domains σ.H) (G : W15.Setup σ.H)
  (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt σ.H t)
  (ht : t.1.val=1)

include D G ht
include R in
theorem stop_matrix (hw : t.2.2.val/32=12) (pres : σ.H.Present t)
    (run : Run (S.prog.env t) (S.prog.env t).start (σ.runs t) z)
    (stuck : ∀ r y, ¬Valid (S.prog.env t) z r y) : σ.Finished t := by
  have zero := Matrix.handles σ.frame t.2.1.val
  rcases lt_or_ge t.2.1.val (c.tickets c.batch) with live|idle
  · obtain ⟨b,⟨hb,lo,hi⟩,_⟩ := Call.request_of_ticket live
    obtain ⟨P⟩ := segment (Matrix.issued_live σ.H ht hw hb lo hi) run.issues
    apply stop_of_path pres stuck (Matrix.exact_live σ.frame D G R ht hw zero hb lo hi P)
    simp [Matrix.working,Matrix.close]
  obtain ⟨P⟩ := segment (Matrix.issued_idle σ.H ht hw idle) run.issues
  apply stop_of_path pres stuck (Matrix.exact_idle σ.frame D ht hw zero idle P)
  simp [Matrix.resting,Matrix.close]

theorem stop_relay (hw : t.2.2.val/32=13) (pres : σ.H.Present t)
    (run : Run (S.prog.env t) (S.prog.env t).start (σ.runs t) z)
    (stuck : ∀ r y, ¬Valid (S.prog.env t) z r y) : σ.Finished t := by
  rcases lt_or_ge t.2.1.val (c.tickets c.batch) with live|idle
  · obtain ⟨b,⟨hb,lo,hi⟩,_⟩ := Call.request_of_ticket live
    obtain ⟨P⟩ := segment (Relay.active_warp σ.H ht hw hb lo hi) run.issues
    have exact_ : W15.Exact (H:=σ.H) P := W15.Relay.live σ.frame D G ht hw hb lo hi P
    apply stop_of_path pres stuck exact_
    simp [Relay.active,Relay.stop]
  obtain ⟨P⟩ := segment (Relay.idle_warp σ.H ht hw idle) run.issues
  have exact_ : W15.Exact (H:=σ.H) P := W15.Relay.resting σ.frame D ht hw idle P
  exact stop_of_path pres stuck exact_ (List.mem_append_right _ (.head _))

omit D G ht in
private theorem leaves {e : Env Reg Location} {B : Nat → Nat → List Location}
    {leader : Fin 32} {j q : Nat} : Tile.leave ∈ Loader.drain e B leader j q := by
  unfold Loader.drain Loader.rearm
  split <;> simp

include R in
theorem stop_loader (hw : t.2.2.val/32=14) (pres : σ.H.Present t)
    (run : Run (S.prog.env t) (S.prog.env t).start (σ.runs t) z)
    (stuck : ∀ r y, ¬Valid (S.prog.env t) z r y) : σ.Finished t := by
  rcases lt_or_ge t.2.1.val (c.tickets c.batch) with live|idle
  · obtain ⟨b,⟨hb,lo,hi⟩,_⟩ := Call.request_of_ticket live
    obtain ⟨P⟩ := segment (Loader.active_loader σ.H ht hw hb lo hi) run.issues
    have exact_ : W15.Exact (H:=σ.H) P := Loader.checked σ.frame D G R ht hw hb lo hi P
    apply stop_of_path pres stuck exact_
    simp only [Loader.active,Loader.loadTile,Loader.segment,Loader.finish]
    exact List.mem_append_right _ (.tail _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_append_right _ (.tail _ (.tail _ (.tail _ (.tail _
        (List.mem_append_right _ leaves)))))))))
  obtain ⟨P⟩ := segment (Loader.idle_loader σ.H ht hw idle) run.issues
  have exact_ : W15.Exact (H:=σ.H) P := W15.Loader.resting σ.frame D ht hw idle P
  apply stop_of_path pres stuck exact_
  unfold Loader.resting
  exact List.mem_append_right _ (.tail _ (.tail _ leaves))

end Stall
end Lachesis.FA4SplitContext

#print axioms Lachesis.FA4SplitContext.Stall.stop_loader
#print axioms Lachesis.FA4SplitContext.Stall.stop_relay
#print axioms Lachesis.FA4SplitContext.Stall.stop_matrix
