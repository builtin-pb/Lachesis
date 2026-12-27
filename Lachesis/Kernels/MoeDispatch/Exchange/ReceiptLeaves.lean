import Kernels.MoeDispatch.Exchange.Versions
import Kernels.MoeDispatch.Launch.Writer

/-! # End of call on both banks

The last write through j to the current bank is the count itself.
On the other bank it is the prepare clear. A chronological bound
and the low bit of the bank suffice to distinguish them. -/

namespace Lachesis.Dispatch.Exchange
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {D : H.Sends}
    {F : Flags H} {a x j s r v : Nat} {w : H.E}

private theorem Version.stamp (h : Version D s r x w a) (hr : r < 8) (hs : s < 8) :
    H.X.launchAt w/48 = a/2 ∧ (C.before+a/2+(1-a%2))%2 = x%2 := by
  cases h with
  | clear _ h =>
    obtain ⟨t,idx,_,ev,_⟩ := h
    rw [H.own_launch ev,idx,launch]
    omega
  | copy _ h =>
    obtain ⟨t,_,idx,_,_,_,ev⟩ := h
    rw [H.own_launch ev,idx,launch]
    omega

namespace Receipts
variable (R : Receipts D F)
include R

private theorem last (hr : r < 8) (hs : s < 8)
    (h : Version D s r x w a) (eq : a/2 = j) (ni : ¬H.X.IsInit w)
    (put : ∀ b < 4, puts H.X w r (At.received x s+b) (bits v (8*b) 8)) :
    leaves H.X j r (At.received x s) v := by
  obtain ⟨time,bank⟩ := h.stamp hr hs
  intro b hb
  obtain ⟨wr,i,ith,_⟩ := put b hb
  have hit : H.X.In w (byte r (At.received x s+b)) := List.mem_of_getElem? ith
  refine ⟨w,put b hb,.inr (by omega),?_⟩
  intro f hf bound co
  have wf := (H.ok.wf.co_wf _ _ co).2.1
  by_cases init : H.X.IsInit f
  · exact H.ok.co_cycle co (H.ok.wf.co_init _ _ init wr ⟨_,hf,hit⟩ (fun h => ni (h ▸ init)))
  obtain ⟨c,g⟩ := R.version hr hs hb wf init hf
  obtain ⟨round,par⟩ := g.stamp hr hs
  have prev := bound.resolve_left init
  have le : c ≤ a := by omega
  rcases le.eq_or_lt with same|lt
  · exact H.ok.wf.co_irrefl _ ((g.once R hr hs h same) ▸ co)
  obtain ⟨ne,cause⟩ := g.earlier R hr hs h lt
  exact H.ok.co_cycle co (H.ok.co_of_cause wf wr ⟨_,hf,hit⟩ ne cause)

theorem word (finished : ∀ t : S.Thread, ∃ q k e, H.X.ev e = .own t q k .exit)
    (hj : j < C.count) (hr : r < 8) (hs : s < 8) (value : CountValue D j s r v) :
    Dispatch.word H.X (launch j 1 s) r (At.received (C.before+j) s) v := by
  obtain ⟨w,post⟩ := R.forwarded hj hr hs fun t _ => finished t
  obtain ⟨t,_,_,idx,ev,num⟩ := post.store R.clock hs hr
  rw [num v value] at ev
  have ni := not_init_own ev
  have put := fun b (hb : b < 4) => History.put_word hr hb ev
  exact ⟨R.last hr hs (.copy rfl post) (by unfold launch; omega) ni put,
    fun b hb => ⟨w,ni,(H.own_launch ev).trans idx,put _ hb⟩⟩

theorem clear (finished : ∀ t : S.Thread, ∃ q k e, H.X.ev e = .own t q k .exit)
    (aligned : ∀ t : S.Thread, t.1.val/8%6 = 0 → ∃ P : H.Prefix t (fun _ => True), P.Aligned)
    (hj : j < C.count) (hr : r < 8) (hs : s < 8) :
    leaves H.X j r (At.received (C.before+j+1) s) (2^32-1) := by
  obtain ⟨w,h⟩ := R.cleared finished aligned hj hr hs
  have stamp : Version D s r (C.before+j+1) w (2*j) := .clear rfl h
  obtain ⟨_,_,_,ev,_⟩ := h
  exact R.last hr hs stamp (by omega) (not_init_own ev) fun _ hb => History.put_word hr hb ev

end Receipts
end Lachesis.Dispatch.Exchange
#print axioms Lachesis.Dispatch.Exchange.Receipts.word
#print axioms Lachesis.Dispatch.Exchange.Receipts.clear
