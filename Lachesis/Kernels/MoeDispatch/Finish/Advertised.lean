import Kernels.MoeDispatch.Finish.Earliest
import Kernels.MoeDispatch.Exchange.Progress

/-! # All dispatch flags offered before the earliest spin

Ranks have either exited or reached this final wait. Every nonempty
block has therefore issued its arrival. The elected block on each
rank has passed the shuffle and sent to every destination. -/

namespace Lachesis.Dispatch.Stall.Earliest
open Front Exec Finish Exchange

variable {S : Launches} {C : Calls} {σ : Stall S C} {D : σ.H.Sends}
    {n d j r s : Nat} {t : S.Thread} {hk : t.1.val/8%6 = 1}

theorem selected (a : σ.Earliest D n d) (after : 9 ≤ d)
    (here : t.1.val/8 = n) (hr : r < 8) (idx : t.1.val = launch j 1 r)
    (hw : t.2.2.val < 32) (won : D.Winner j r t.2.1.val) :
    (D.plan t hk).last.bid.chosen := by
  rcases a.peers t here with ⟨q,k,e,he⟩|⟨b,w⟩
  · obtain ⟨i,rfl,_⟩ := σ.H.exit_pos he
    have end_ := D.after_exit (hk:=hk) he
    have lt := (D.plan t hk).after_shuffle hw
    apply (D.won (hk:=hk) hr idx hw he _).mpr won
    have call : t.1.val/48 = j := by unfold launch at idx; omega
    have rank : t.1.val%8 = r := by unfold launch at idx; omega
    rw [← call,← rank]
    omega
  obtain ⟨f,i,k,x,ev,cut,pause,ge⟩ := a.member here w hk
  cases pause <;> first | assumption | omega

variable (a : σ.Earliest D n 10)
include a

theorem test (here : t.1.val/8 = n) (hu : t.2.2.val < 8)
    (yes : (D.plan t hk).last.bid.chosen) :
    ∃ e x, σ.H.X.ev e = .own t (t,postAt (D.plan t hk).triggerAt
      (C.rows (t.1.val/48) (t.1.val%8)) t.2.2.val+23) 0 x := by
  obtain ⟨cut,done⟩ := a.posted here (hk:=hk) (.poll hu yes)
  have recd := (D.path t).agree _ cut
  let p := D.plan t hk
  rw [Send.Plan.triggerAt,spin_at p.post.path hu yes] at recd
  obtain ⟨e,ev⟩ := done (j:=0) (x:=.acc ⟨heapBytes t.1.val (t.1.val%8) (At.dispatch t.2.2.val) 4,
      .read (.strong .relaxed .sys) (.test (.cmp .ne 32 true (p.last.flag.phase.get 0) true))
        (p.last.flag.spin.own 0)⟩) (by rw [ownAt,Send.Plan.triggerAt,recd]; rfl)
  exact ⟨_,_,ev⟩

private theorem all_arrived (here : t.1.val/8 = n) (lane : t.2.2.val = 0)
    (live : C.rows (t.1.val/48) (t.1.val%8) ≠ 0) : D.Arrived t hk := by
  rcases a.peers t here with ⟨q,k,e,he⟩|⟨b,w⟩
  · obtain ⟨i,rfl,_⟩ := σ.H.exit_pos he
    exact D.arrived_on_exit lane live he
  obtain ⟨f,i,k,x,ev,cut,pause,ge⟩ := a.member here w hk
  have yes : (D.plan t hk).last.bid.chosen := by cases pause <;> first | assumption | omega
  obtain ⟨e,y,he⟩ := a.test here (by omega) yes
  have := post_lower (D.plan t hk).triggerAt (C.rows (t.1.val/48) (t.1.val%8)) t.2.2.val
  exact History.Sends.arrived_before lane live he (by omega)

theorem advertised (E : D.Election) (hn : 6*j+1 = n) (hj : j < C.count)
    (hs : s < 8) (hr : r < 8) : ∃ w, D.Sent j s r w := by
  have arr : ∀ t hk, t.1.val = launch j 1 s → t.2.2.val = 0 → C.rows j s ≠ 0 → D.Arrived t hk := by
    intro t hk idx lane live
    have call : t.1.val/48 = j := by unfold launch at idx; omega
    have rank : t.1.val%8 = s := by unfold launch at idx; omega
    exact a.all_arrived (by unfold launch at idx; omega) lane (by rw [call,rank]; exact live)
  obtain ⟨z,won⟩ := E.pick hj hs arr
  obtain ⟨t,idx,rfl,rfl⟩ := won.lane hj hs (show r < 32 by omega)
  obtain rfl : t.1.val/48 = j := by unfold launch at idx; omega
  obtain rfl : t.1.val%8 = s := by unfold launch at idx; omega
  have hk : t.1.val/8%6 = 1 := by unfold launch at idx; omega
  have here : t.1.val/8 = n := by omega
  have yes := a.selected (hk:=hk) (by decide) here hs idx (by omega) won
  obtain ⟨e,x,ev⟩ := a.test here hr yes
  obtain ⟨w,hw,_⟩ := previous (D.aligned t hk) ev (by omega) ((D.plan t hk).signal_word hr yes)
  exact ⟨w,hs,hr,t,hk,idx,rfl,yes,_,hw⟩

end Lachesis.Dispatch.Stall.Earliest
#print axioms Lachesis.Dispatch.Stall.Earliest.advertised
