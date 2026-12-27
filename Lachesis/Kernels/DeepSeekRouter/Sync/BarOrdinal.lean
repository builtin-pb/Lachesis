import Kernels.DeepSeekRouter.Sync.Marks
import Kernels.DeepSeekRouter.Sync.Ordinal

/-! # The four cluster CTA barriers

The optional election contributes a warp meeting but no block barrier.
The first two block barriers are slots 1 and 10. The last two are
offsets 0 and 2 from counterMeet. -/

namespace Lachesis.Router.Cluster
open Front Exec Meet Warp

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}
    {t : S.Thread} {P : Start H t} {i m pc : Nat} {v : Told}

theorem barrier_number (t : S.Thread) (h : action t m = .cta) :
    barriers (action t) m =
      if m = 1 then 0 else if m = 10 then 1 else if m = counterMeet t then 2 else 3 := by
  have c : counterMeet t = 11 ∨ counterMeet t = 12 := by unfold counterMeet; split <;> simp
  rcases (action_cta t m).mp h with rfl|rfl|rfl|rfl <;>
    rcases c with c|c <;> simp [barriers,action,c]

namespace Survey
variable (D : Survey P)

include D in
theorem marked (hi : i ≤ P.cut) (live : ¬Exited (S.prog.env t) (P.state i))
    {l o ins} (meet : MeetR (P.recd i) l o ins) :
    (P.state i).meets < counterMeet t+3 ∧ ∀ n ≤ (P.state i).meets, Mark P n (action t n) := by
  rcases D.dichotomy with full|early
  · obtain ⟨j,rs,z,w⟩ := id full
    have lt := hi.trans (P.upper w)
    have ne : i ≠ endAt t A.ℓ D.d j := by
      intro eq
      rw [eq] at live
      exact live (by rw [Exited,w.here.pc,List.getElem?_eq_none (by omega)])
    have ht := strict (P:=P) meet (fun x _ hx => (w.path.at_step (Nat.zero_le _) hx).1)
      (lt.lt_of_ne ne)
    rw [w.here.mt] at ht
    exact ⟨ht,fun _ h => D.mark (h.trans_lt ht) (fun _ => full)⟩
  have h := early _ hi _ _ _ meet
  have := counter_ge t
  exact ⟨by omega,fun _ le => D.early_mark (le.trans_lt h)⟩

include D in
theorem barOrdinal (seen : i < P.cut)
    (hr : P.recd i = Dispatch.barrier (S:=S) t m pc v) :
    H.barIndex t i =
      (if m = 1 then 0 else if m = 10 then 1 else if m = counterMeet t then 2 else 3) ∧
      (m = 1 ∨ m = 10 ∨ m = counterMeet t ∨ m = counterMeet t + 2) := by
  have hit := meeting_bar hr
  have live := P.running _ seen
  have ready := (D.marked seen.le live hit).2
  obtain ⟨_,eq,_⟩ := AllReduce.Meet.advance (P.next i live) hit
  have num : (P.state i).meets = m := (same_place eq.symm).2.2
  rw [num] at ready
  obtain ⟨j,q,a,u,slot,shape⟩ := ready _ le_rfl
  obtain rfl := same_step slot.valid num seen.le hit slot.prior
  have act := Tail.is_barrier shape hr
  exact ⟨(slot.ordinal seen (fun _ h => ready _ h.le)).trans (barrier_number t act),
    (action_cta _ _).mp act⟩

end Survey
end Lachesis.Router.Cluster
#print axioms Lachesis.Router.Cluster.Survey.barOrdinal
