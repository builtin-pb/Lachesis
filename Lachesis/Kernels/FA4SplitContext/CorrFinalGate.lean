import Kernels.FA4SplitContext.CorrOverlayComplete
import Kernels.FA4SplitContext.CorrIngress

/-! # The terminal loads see the commit of their own half
The word is recovered even for an interrupted run. Any matrix
instruction before that commit has completed by the load. -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile Exec Overlay
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  {H : History c S p f a} {B : Block c} {t : S.Thread} {st : State}
  {i g u n : Nat} {z r : H.E} {b : Access Dispatch.Location H.E .unit}
  {P : Combine.Path H t (itinerary H B t) st n}

theorem final_gate (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t)
    (owner : c.owner B.b (256*B.m) B.h B.s=t.2.1.val) (hu : u<2)
    (issue : H.X.ev z=.own t (t,i) 0 (.issue .tcLd))
    (unit : H.X.ev r=.unit z b) (plain : b.op.obj=false)
    (pt : Combine.Point P i (finalAt H B t u g)) :
    ∃ j, Posted H t.2.1.val u j ∧
      ∀ ⦃e a op⦄, H.X.Issued e a op → H.X.obj e=false → op.committed=true →
        H.X.po a j → H.X.BaseCause e r := by
  classical
  obtain ⟨q,_,_,st,tail⟩ := final_entry hu issue unit plain pt
  have live := (H.contract.decode_owner B.hb B.hm B.hh B.hs).2.1.trans_le (c.tickets_mono B.hb)
  rw [owner] at live
  have read : H.X.Reads q := by rw [Exec.Reads,acc?,st.event];rfl
  obtain ⟨A,y,last⟩ := occupied F D G R live hu
    ⟨q,W15.shared_fp st.event,read,by rw [obj,acc?,st.event]; rfl⟩
  obtain ⟨fp,e,he,j,raw,post,sig⟩ := last.witness st.event
  have strong := last.1.strong e he q read fp (not_init_own st.event)
  have seen := (commit_phase H.ok last.1 last.2.2.1 st.event fp).2 e he
  have writes := (last.1.arr e he).2.1
  have sync := LemSync.handoff_sync writes (by rw [rel,acc?,sig];rfl) st.event
    (by rw [acq,acc?,st.event];rfl) seen strong
  have path := (sync.base (LemSync.not_restrictedFence_of_writes writes)
    (not_restrictedFence_acc st.event)).trans tail
  refine ⟨j,post,?_⟩
  obtain ⟨_,_,_,_,_,_,commit,_⟩ := post
  intro w a op sent nw tc po
  exact (commit_reports sent nw tc po (by rw [asyncOp,commit]) sig).reach.path path

end Lachesis.FA4SplitContext.Corr.Fix.Block
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.final_gate
