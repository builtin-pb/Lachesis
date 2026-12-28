import Kernels.MoeDispatch.Finish.Signals

/-! # What completion of a dispatch implies

The unique winning block has polled and acquired every sender.
Before relying on any handshake, derive this from local exit alone. -/

namespace Lachesis.Dispatch
open Front Exec Finish Exchange

namespace Send.Plan

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread} {P : H.Prefix t (Router.PairSupplied (S:=S) t.1)}
    {j r n z u : Nat} (p : Plan P j r n z u)

theorem after_shuffle (hu : u < 32) : shuffleAt p.triggerAt n u+3 < p.endStep := by
  rw [endStep,Data.endStep,Data.last,ite_eq_left hu]
  split
  · have lo := (count_after p.triggerAt n u).trans (post_after _ _ _)
    change shuffleAt p.triggerAt n u+3 < acquireAt (postAt p.triggerAt n u) u+1+1
    unfold acquireAt
    split <;> omega
  · exact Nat.lt_succ_self _

theorem after_poll (hu : u < 8) (yes : p.last.bid.chosen) :
    p.endStep = postAt p.triggerAt n u + 30 := by
  rw [endStep,Data.endStep,Data.last,ite_eq_left (by omega),ite_eq_left yes,acquireAt,ite_eq_left hu]
  rfl

end Send.Plan

namespace History.Sends
variable {S : Launches} {C : Calls} {H : History S C} {D : H.Sends}
    {e : H.E} {j s r : Nat}

theorem receive (he : D.Polled j s r e)
    (finish : ∀ t : S.Thread, t.1.val = grid (2*j+0) r → ∃ q k a, H.X.ev a = .own t q k .exit) :
    ∃ g, Acquired H e g := by
  obtain ⟨hs,hr,t,hk,idx,rfl,yes,y,ev⟩ := he
  obtain rfl : t.1.val/48 = j := by unfold Dispatch.launch at idx; omega
  obtain rfl : t.1.val%8 = r := by unfold Dispatch.launch at idx; omega
  obtain ⟨q,k,a,ha⟩ := finish t (by rwa [Nat.add_zero,dispatch])
  obtain ⟨i,rfl,_⟩ := H.exit_pos ha
  let p := D.plan t hk
  let n := C.rows (t.1.val/48) (t.1.val%8)
  let b := postAt p.triggerAt n t.2.2.val
  have last : b+30 ≤ i+1 := (p.after_poll hs yes).symm.trans_le (D.after_exit ha)
  have acquire : (D.path t).recd (b+28) = ⟨[[.fence (.thread .acquire .sys)]],[]⟩ := by
    have eq := acquire_at p.post.path (by omega) yes
    rw [acquireAt,ite_eq_left hs] at eq
    exact eq
  obtain ⟨g,eg,_⟩ := previous (D.aligned t hk) ha (i:=b+28)
    (k:=0) (x:=.fence (.thread .acquire .sys)) (by omega) (by rw [acquire]; rfl)
  exact ⟨g,t,_,_,eg,H.po ev eg (.inl (Nat.add_lt_add_left (by decide : 24 < 28) b))⟩

theorem Election.finished (E : D.Election) (hj : j < C.count)
    (hs : s < 8) (hr : r < 8)
    (finish : ∀ t : S.Thread, t.1.val = grid (2*j+0) r → ∃ q k a, H.X.ev a = .own t q k .exit) :
    ∃ e, D.Polled j s r e := by
  simp only [Nat.add_zero,dispatch] at finish
  have arr : ∀ t hk, t.1.val = Dispatch.launch j 1 r → t.2.2.val = 0 →
      C.rows j r ≠ 0 → D.Arrived t hk := by
    intro t hk idx lane live
    obtain ⟨q,k,a,ha⟩ := finish t idx
    obtain ⟨i,rfl,_⟩ := H.exit_pos ha
    have call : t.1.val/48 = j := by unfold Dispatch.launch at idx; omega
    have rank : t.1.val%8 = r := by unfold Dispatch.launch at idx; omega
    exact D.arrived_on_exit lane (by rw [call,rank]; exact live) ha
  obtain ⟨z,won⟩ := E.pick hj hr arr
  obtain ⟨t,idx,rfl,rfl⟩ := won.lane hj hr (show s < 32 by omega)
  obtain rfl : t.1.val/48 = j := by unfold Dispatch.launch at idx; omega
  obtain rfl : t.1.val%8 = r := by unfold Dispatch.launch at idx; omega
  obtain ⟨q,k,a,ha⟩ := finish t idx
  obtain ⟨i,rfl,_⟩ := H.exit_pos ha
  have hk : t.1.val/8%6 = 1 := by unfold Dispatch.launch at idx; omega
  let p := D.plan t hk
  have last : p.endStep ≤ i+1 := D.after_exit ha
  have hw : t.2.2.val < 32 := by omega
  have lt := p.after_shuffle hw
  have yes := (D.won (hk:=hk) hr idx hw ha (by change shuffleAt p.triggerAt _ _ < _; omega)).mpr won
  rw [p.after_poll hs yes] at last
  obtain ⟨e,ev,_⟩ := previous (D.aligned t hk) ha (by omega) (p.poll_word hs yes)
  exact ⟨e,hs,hr,t,hk,idx,rfl,yes,_,ev⟩

def side (D : H.Sends) (E : D.Election)
    (K : Clock H) (cov : Covered H 0 D.Sent) : Exchange.Side H 0 where
  sent := D.Sent
  poll := D.Polled
  posts := posts K
  polls := polls K
  writes := cov
  once := E.sent_once
  finished := E.finished
  receive := receive

end History.Sends
end Lachesis.Dispatch
#print axioms Lachesis.Dispatch.History.Sends.side
