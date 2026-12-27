import Kernels.MoeDispatch.Ticket.Base

/-! # Recovering the lane behind a reservation

A relaxed atomic add to a rank-local send count can only be issued
at the allocation site. There the program has already seen every
ballot, so the lane is the first one for the destination.
-/

namespace Lachesis.Dispatch.History.Sends
open Front Exec Send
variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {j r q : Nat} {e : H.E} (D : H.Sends)

theorem reservation (hr : r < 8) (h : Increment H j r (At.sent q) .relaxed e) :
    ∃ t : S.Thread, ∃ hk, t.1.val = Dispatch.launch j 1 r ∧
      C.rows (t.1.val/48) (t.1.val%8) ≠ 0 ∧ t.2.2.val < 8 ∧
      (D.plan t hk).elected ∧ rank ((D.plan t hk).a.lane.expert t.2.2.val) = q ∧
      ∃ x, H.X.ev e = .own t (t,(D.plan t hk).addStep) 0 x := by
  obtain ⟨t,i,v,idx,past,ev⟩ := h
  have hk : t.1.val/8%6 = 1 := by unfold Dispatch.launch at idx; omega
  have op {fp} {z : Op Empty .thread} (he : H.X.ev e = .own t (t,i) 0 (.acc ⟨fp,z⟩)) :
      z = .rmw (.strong (.relaxed,.relaxed) .gpu) (.atom (.alu (.add 32)) [1] 4) (some .ret) v :=
    congrArg (fun a => a.op) (Ev.acc.inj (Event.own.inj (he.symm.trans ev)).2.2.2)
  cases D.access hk (H.on_heap ev) with
  | add live lane won pos _ he =>
    have eq := congrArg (fun x => x.fp[0]?) (Ev.acc.inj
      (Event.own.inj (ev.symm.trans he)).2.2.2)
    simp [AllReduce.heapBytes,At.sent] at eq
    subst i
    exact ⟨t,hk,idx,live,lane,won,by omega,_,ev⟩
  | finish ep =>
    cases ep <;> rename_i he <;> cases op he
  | _ => rename_i he; cases op he

theorem selected (ids : H.IDReads) (hr : r < 8)
    (h : Increment H j r (At.sent q) .relaxed e) :
    ∃ t : S.Thread, ∃ hk, t.1.val = Dispatch.launch j 1 r ∧
      C.rows (t.1.val/48) (t.1.val%8) ≠ 0 ∧ t.2.2.val < 8 ∧
      (D.plan t hk).elected ∧ (H.X.ctaOf e).2 = t.2.1.val ∧
      Dispatch.first C j r t.2.1.val t.2.2.val ∧ owner C j r t.2.1.val t.2.2.val = some q ∧
      ∃ x, H.X.ev e = .own t (t,(D.plan t hk).addStep) 0 x := by
  obtain ⟨t,hk,idx,live,lane,won,eq,x,ev⟩ := D.reservation hr h
  obtain ⟨lead,own⟩ := D.elected ids hk live lane ev (D.plan t hk).offer_add
  have a := lead.mp won
  have b := own won
  rw [eq] at b
  have call : t.1.val/48 = j := by unfold Dispatch.launch at idx; omega
  have rank : t.1.val%8 = r := by unfold Dispatch.launch at idx; omega
  rw [call,rank] at a b
  exact ⟨t,hk,idx,live,lane,won,H.own_block ev,a,b,x,ev⟩

include D in
theorem token (ids : H.IDReads) (hr : r < 8)
    (h : Increment H j r (At.sent q) .relaxed e) :
    (H.X.ctaOf e).2 < C.rows j r ∧ visits C j r (H.X.ctaOf e).2 q := by
  obtain ⟨t,hk,idx,live,lane,_,block,_,own,_⟩ := D.selected ids hr h
  have dim := (H.kernel_dims t hk).1
  rw [show t.1.val/48 = j by unfold Dispatch.launch at idx; omega,
      show t.1.val%8 = r by unfold Dispatch.launch at idx; omega] at dim live
  rw [block]
  exact ⟨by omega,_,lane,own⟩

end Lachesis.Dispatch.History.Sends
#print axioms Lachesis.Dispatch.History.Sends.selected
