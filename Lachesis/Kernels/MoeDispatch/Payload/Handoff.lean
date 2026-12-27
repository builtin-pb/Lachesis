import Kernels.MoeDispatch.Send.Publish
import Kernels.MoeDispatch.Send.TableAccess
import Kernels.MoeDispatch.Send.Bar
import Kernels.MoeDispatch.Done.Handoff
import Kernels.MoeDispatch.Finish.Gpu
import Kernels.MoeDispatch.Finish.Signals
import Kernels.MoeDispatch.Send.Times

/-! # From a store between the barriers to the sender's release

Follow the second CTA barrier into the block's release increment,
the last block's acquire and the warp barrier to the announcing lane.
The winning block can still be unknown when the store issues. -/

namespace Lachesis.Dispatch.History.Sends
open Front Exec Send Finish Exchange
variable {S : Launches} {C : Calls} {H : History S C} {D : H.Sends}
    {t : S.Thread} {ht : t.1.val/8%6 = 1} {e : H.E} {i k q : Nat}

theorem copying (live : Row (S:=S) C t)
    (after : (D.plan t ht).gate < i) (before : i < (D.plan t ht).sent)
    (seen : i < (D.path t).cut) : H.barIndex t i < 2 ∧ ¬H.barAt t i := by
  let p := D.plan t ht
  refine ⟨?_,fun h => after.ne' (p.only live before seen h)⟩
  by_contra! le
  obtain ⟨l,lt,atL,eq⟩ := H.barIndex_before t (show 1 < H.barIndex t i from le)
  rw [p.only live (lt.trans before) (lt.trans seen) atL,p.first live (after.trans seen).le] at eq
  contradiction

theorem Counter.published (B : D.Counter) {F : Exchange.Flags H}
    (sent : ∀ j s r, F.sent (2*j) s r = D.Sent j s r)
    (live : Row (S:=S) C t) (after : (D.plan t ht).gate < i) (before : i < (D.plan t ht).sent)
    {fp val} (ha : H.X.ev e = .own t (t,i) k (.acc ⟨fp,.write .weak val⟩)) :
    Exchange.Published F (t.1.val/48) (t.1.val%8) q e := by
  intro x hx
  rw [sent] at hx
  obtain ⟨hr,hq,u,hu,idx,rfl,yes,_,ev⟩ := hx
  let p := D.plan u hu
  let n := C.rows (t.1.val/48) (t.1.val%8)
  have eq : C.rows (u.1.val/48) (u.1.val%8) = n := by
    unfold Dispatch.launch at idx
    unfold n
    congr 1 <;> omega
  obtain ⟨f,hf,po⟩ := previous (D.aligned u hu) ev
    (i:=postAt p.triggerAt n u.2.2.val+4) (k:=0)
    (x:=.fence (.thread .release .sys)) (by unfold p n; omega)
    (by rw [← eq,Plan.triggerAt,release_at p.post.path (by omega) yes]; rfl)
  refine ⟨f,⟨u,_,_,hf,po⟩,?_⟩
  obtain ⟨win,w,hw,gpu,where_,hg,ge⟩ := D.acquire_before (hk:=hu) hr idx (by omega)
    yes hf (by unfold postAt flagAt countAt p n; split <;> omega)
  rw [Winner,ite_eq_right live] at win
  obtain ⟨v,idv,block,zero⟩ := H.send_lane (t:=t) ht (u:=0) (by decide)
  have hv : v.1.val/8%6=1 := by rw [idv]; exact ht
  have iv : v.1.val = Dispatch.launch (t.1.val/48) 1 (t.1.val%8) := by
    rw [idv]; unfold Dispatch.launch; omega
  obtain ⟨b,step,bg⟩ := B.last hr (H.contract.bound t.1) live win where_ hg (hk:=hv) iv zero
  have hb := (arrival (D:=D) (hk:=hv) hr iv zero live step).2.1
  have full : C.rows (v.1.val/48) (v.1.val%8) ≠ 0 := by rw [idv]; exact live
  have lt : (D.plan v hv).sent < (D.plan v hv).triggerAt+9 := by
    rw [Plan.triggerAt,Batch.triggerAt,ite_eq_right full,Plan.sent]
    omega
  have end_ := (D.plan v hv).after_sent full lt ((D.aligned v hv).seen hb)
  have mid := copying live after before ((D.aligned t ht).seen ha)
  have ab := H.bar_path ha hb idv.symm block.symm (mid.1.trans_le end_) mid.2 (by simp [tcgen05,ha])
  exact BasePath.reach (ab.trans (bg.trans ge))

end Lachesis.Dispatch.History.Sends
#print axioms Lachesis.Dispatch.History.Sends.Counter.published
