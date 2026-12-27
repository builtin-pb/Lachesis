import Kernels.AllReduce.Buffers
import Kernels.AllReduce.Meet.Offers
import Kernels.AllReduce.Slot.Failure
import Kernels.AllReduce.Static.Record

/-! # Neither text issues a failure

Faults at the communication slots are excluded only once the turn reads have been justified. A shuffle with no source operand could fail only after returning from its wait, at which point every source is present. -/

namespace Lachesis.AllReduce.History
open Front

variable {S : Launches} {C : Calls} {H : History S C}

private theorem bar_ok {t : S.Thread} {k m : Nat} {y : Told}
    (bad : Record.Has (Norm.barrier (S:=S) t m y) k .fail) : False := by
  obtain ⟨st,hs,h⟩ := bad.mem
  simp only [Norm.barrier,Norm.rendezvous,barEvs,List.mem_append,List.mem_cons,
    List.not_mem_nil,or_false] at hs
  rcases hs with (rfl|rfl)|rfl|hs <;> try simp at h
  split at hs
  · cases List.mem_singleton.mp hs; simp at h
  · contradiction

theorem clean (P : ∀ t, H.Prefix t) (aligned : ∀ t, (P t).Aligned)
    (K : PushPlans P) (N : NormPlans P) : ¬H.X.Failed := by
  rintro ⟨e,t,q,k,ev⟩
  let B := buffers P aligned K N
  rcases lt_or_ge (t.1.val%16) 8 with hp|hn
  · exact B.no_push_failure hp ev
  obtain ⟨i,_,rfl,_⟩ := H.own ev
  let Q := P t
  let n := N t hn
  have hi := Q.seen (aligned t) ev
  have bad : Record.Has (Q.recd i) k .fail := Q.own (aligned t) ev
  cases Meet.classify n rfl (hi.trans_le (Q.upper (n.front.join n.back))) with
  | plain h => exact Meet.other_success h bad
  | poll h => exact B.no_norm_poll_failure hn ev h
  | count _ eq | sync _ eq => rw [eq] at bad; exact bar_ok bad
  | store _ _ eq => rw [eq] at bad; exact Norm.subtotal_ok bad
  | fetch _ _ eq => rw [eq] at bad; exact Norm.fetched_ok bad
  | slide h => exact slide_ok P aligned K N ev h

#print axioms clean

end Lachesis.AllReduce.History
