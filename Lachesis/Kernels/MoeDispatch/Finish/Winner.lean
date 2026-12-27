import Kernels.MoeDispatch.Finish.Choice

/-! # Uniform winner decision and selection

Exiting and publishing lanes have necessarily passed the shuffle.
To find the winner on a completed rank we need only the lane-zero
arrival in each block, a condition that can hold before any poll. -/

namespace Lachesis.Dispatch.History.Sends
open Front Exec Finish Exchange

variable {S : Launches} {C : Calls} {H : History S C} {D : H.Sends}
    {t : S.Thread} {e : H.E} {i k j r z : Nat} {x : Ev Location}

private theorem selected {b : Bid} {a : AllReduce.VectorRead} {n : Nat}
    (src : b.offers.ins 0 = some ⟨Site.lastWarp,vote n 0 a⟩) :
    b.chosen ↔ n = 0 ∨ (a.get 0+1)%2^32 = n := by
  unfold Bid.chosen Bid.value
  rw [src]
  change vote n 0 a % 2^32 ≠ 0 ↔ _
  rw [Nat.mod_eq_of_lt (vote_small _ _ _)]
  by_cases hn : n = 0 <;> simp [Finish.vote,Finish.word,hn]

theorem won (D : H.Sends) {hk : t.1.val/8%6 = 1}
    (hr : r < 8) (idx : t.1.val = Dispatch.launch j 1 r) (hw : t.2.2.val < 32)
    (he : H.X.ev e = .own t (t,i) k x)
    (after : shuffleAt (D.plan t hk).triggerAt (C.rows j r) t.2.2.val < i) :
    (D.plan t hk).last.bid.chosen ↔ D.Winner j r t.2.1.val := by
  have call : t.1.val/48 = j := by unfold Dispatch.launch at idx; omega
  have rank : t.1.val%8 = r := by unfold Dispatch.launch at idx; omega
  have dim : C.rows (t.1.val/48) (t.1.val%8) = C.rows j r := by rw [call,rank]
  rw [← dim] at after
  obtain ⟨u,h,eq,cta,lane,arg,present⟩ := D.source (hk:=hk) hw he (Or.inl after)
  have val := congrArg (fun b => Offer.mk Site.lastWarp (Finish.vote b 0 (D.plan u h).last.bid.done)) dim
  rw [selected (arg.trans (congrArg some val)),Winner]
  split
  next zero =>
    have small := (H.kernel_dims t hk).1
    rw [call,rank,zero] at small
    exact iff_of_true (.inl zero) (by omega)
  next live =>
    refine ⟨fun ok => ⟨u,h,eq.trans idx,cta,lane,present (dim.symm ▸ live),ok.resolve_left live⟩,?_⟩
    rintro ⟨v,h',idv,block,first,_,last⟩
    have : u = v := AllReduce.thread_ext ((eq.trans idx).trans idv.symm)
      (cta.trans block.symm) (lane.trans first.symm)
    subst v
    exact .inr last

theorem after_exit (D : H.Sends) {hk : t.1.val/8%6 = 1}
    (he : H.X.ev e = .own t (t,i) k .exit) :
    (D.plan t hk).endStep ≤ i+1 :=
  Prefix.exit_lower (D.aligned t hk) he (D.plan t hk).walk

theorem arrived_on_exit (D : H.Sends) {hk : t.1.val/8%6 = 1}
    (lane : t.2.2.val = 0) (live : C.rows (t.1.val/48) (t.1.val%8) ≠ 0)
    (he : H.X.ev e = .own t (t,i) k .exit) : D.Arrived t hk := by
  have lt := shuffle_lt (D.plan t hk) (by omega)
  rw [shuffleAt,ite_eq_right (by simp [lane,live])] at lt
  have end_ := D.after_exit (hk:=hk) he
  exact arrived_before lane live he (by omega)

theorem Election.pick (E : D.Election) (hj : j < C.count) (hr : r < 8)
    (arr : ∀ t hk, t.1.val = Dispatch.launch j 1 r → t.2.2.val = 0 → C.rows j r ≠ 0 → D.Arrived t hk) :
    ∃ z, D.Winner j r z := by
  by_cases h : C.rows j r = 0
  · exact ⟨0,by rw [Winner,ite_eq_left h]⟩
  obtain ⟨z,l⟩ := E.select hj hr h fun t hk idx lane => arr t hk idx lane h
  exact ⟨z,by rw [Winner,ite_eq_right h]; exact l⟩

theorem Winner.lane (won : D.Winner j r z) (hj : j < C.count) (hr : r < 8)
    {v : Nat} (hv : v < 32) :
    ∃ t : S.Thread, t.1.val = Dispatch.launch j 1 r ∧ t.2.1.val = z ∧ t.2.2.val = v := by
  have h : ∃ t : S.Thread, t.1.val = Dispatch.launch j 1 r ∧ t.2.1.val = z := by
    rw [Winner] at won
    split at won
    · let κ : Fin S.launches.length := ⟨Dispatch.launch j 1 r,by rw [H.contract.length]; unfold Dispatch.launch; omega⟩
      have pos := (H.admits κ).launchable
      exact ⟨⟨κ,⟨0,pos.1⟩,⟨0,pos.2.1⟩⟩,rfl,won.symm⟩
    obtain ⟨t,_,idx,cta,_⟩ := won
    exact ⟨t,idx,cta⟩
  obtain ⟨t,idx,cta⟩ := h
  have hk : t.1.val/8%6 = 1 := by unfold Dispatch.launch at idx; omega
  have sz : S.launches[t.1].ℓ.nthreads = 256 := by
    rw [H.contract.call,hk]
    simp only [Calls.run,KLaunch.nthreads,PTX.vol,Nat.mul_one]
    rfl
  exact ⟨⟨t.1,t.2.1,⟨v,by rw [sz]; omega⟩⟩,idx,cta,rfl⟩

end Lachesis.Dispatch.History.Sends
#print axioms Lachesis.Dispatch.History.Sends.won
#print axioms Lachesis.Dispatch.History.Sends.Winner.lane
