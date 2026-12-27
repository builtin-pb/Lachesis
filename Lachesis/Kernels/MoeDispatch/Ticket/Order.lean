import Kernels.MoeDispatch.Ticket.Origin
import Kernels.MoeDispatch.Done.Handoff
import Kernels.MoeDispatch.Finish.Gpu

/-! # Every reservation precedes the winning warp's count read

The argument starts at the count load. Its lane has passed the GPU
acquire of the winning block. A winning nonempty block implies that
every block's release has occurred. In each such block even the first
CTA barrier separates the ticket reservation from that release.
-/

namespace Lachesis.Dispatch.History.Sends.Counter
open Front Exec Send Finish

variable {S : Launches} {C : Calls} {H : History S C} {D : H.Sends} {t : S.Thread}
    {e a : H.E} {j r q : Nat} (B : D.Counter) (hj : j < C.count) (hr : r < 8) (hq : q < 8)

private theorem gate_before {u : S.Thread} {hu : u.1.val/8%6 = 1}
    (live : C.rows (u.1.val/48) (u.1.val%8) ≠ 0) :
    (D.plan u hu).gate < (D.plan u hu).triggerAt+9 := by
  rw [Plan.triggerAt,Batch.triggerAt,ite_eq_right live]
  exact ((D.plan u hu).gate_lt live).trans_le (Nat.le_add_right _ 10)

include B hj hr hq in
theorem count_order {hk : t.1.val/8%6 = 1} (idx : t.1.val = Dispatch.launch j 1 r)
    (lane : t.2.2.val = q) (chosen : (D.plan t hk).last.bid.chosen)
    (ev : H.X.ev e = .own t (t,countAt (D.plan t hk).triggerAt (C.rows j r) q+19) 0
      (.acc ⟨heapBytes t.1.val r (At.sent q) 4,
        .read .weak .ret ((D.plan t hk).last.count.value.told.own 0)⟩))
    (inc : Increment H j r (At.sent q) .relaxed a) : H.X.Cause a e := by
  have shift := congrArg (passAt (D.plan t hk).triggerAt (C.rows j r)) lane
  obtain ⟨win,w,hw,gpu,where_,hg,ge⟩ := D.acquire_before (hk:=hk) hr idx (by omega)
    chosen ev (by unfold countAt; omega)
  obtain ⟨u,hu,iu,live,small,won,_,_,ha⟩ := D.reservation hr inc
  have nonempty := live
  rw [show u.1.val/48 = j by unfold Dispatch.launch at iu; omega,
    show u.1.val%8 = r by unfold Dispatch.launch at iu; omega] at nonempty
  rw [Winner,ite_eq_right nonempty] at win
  obtain ⟨v,idv,block,zero⟩ := H.send_lane (t:=u) hu (u:=0) (by decide)
  have hv : v.1.val/8%6 = 1 := by rw [idv]; exact hu
  have iv : v.1.val = Dispatch.launch j 1 r := by rw [idv]; exact iu
  obtain ⟨b,step,bg⟩ := B.last hr hj nonempty win where_ hg (hk:=hv) iv zero
  have hb := (arrival (D:=D) (hk:=hv) hr iv zero nonempty step).2.1
  have lt := (D.plan u hu).add_map won
  have gate := (D.plan u hu).map_gate small
  have initial := (D.plan u hu).initial_phase live
    (show (D.plan u hu).addStep < (D.plan u hu).gate by omega) ((D.aligned u hu).seen ha)
  have n : C.rows (v.1.val/48) (v.1.val%8) ≠ 0 := by rw [idv]; exact live
  have later := (D.plan v hv).past_gate n (gate_before (D:=D) (hu:=hv) n)
    ((D.aligned v hv).seen hb)
  have plain : H.X.tcgen05 a = false := by
    obtain ⟨_,_,_,_,_,aa⟩ := inc
    simp [tcgen05,aa]
  have ab := H.bar_path ha hb idv.symm block.symm (initial.1.trans_lt later) initial.2 plain
  refine H.ok.base_cause (ab.trans (bg.trans ge)) inc.localOp.generic (proxy_own ev) ?_
  obtain ⟨v,_,_,iv,_,aa⟩ := inc
  simp only [address,aa,ev,Ev.fp,idx,iv]

end Lachesis.Dispatch.History.Sends.Counter
#print axioms Lachesis.Dispatch.History.Sends.Counter.count_order
