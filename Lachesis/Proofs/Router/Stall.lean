import Proofs.Router.Audit
import Proofs.Router.Classify

/-!
# Excluding a router stall

In a proposed stall each live lane either reaches the next record or
has already issued the arrivals owed at its pending wait. A fault-only
meeting cannot hold it there. Such a record is nonblocking and final,
but it leaves the PC at a real instruction, contradicting the exit
required of a lane whose events are all done.
-/

namespace Lachesis.Router

open Front Flow

private theorem not_exited {e : Env Reg Loc} {s z : State} {r : StepOut Loc}
    (h : Valid e s r z) (hex : Exited e s) : False := by
  unfold Valid at h
  rw [hex] at h
  exact h

/-- Every lane at a proposed stall is accounted for by its last returned
meeting or a particular pending wait. The warp and CTA arrival counts
then rule out a first unanswered wait. -/
theorem no_hang {ℓ : KLaunch} {d : KDecoded} (hd : decodeKernelText text = .ok d)
    (hc : Launch ℓ d) (path : ∀ y : Challenge ℓ d, y.Finished) : ¬(ℓ.prog d).Hangs := by
  rintro ⟨runs, hsched, E, G, D, _, he,hh, hend⟩
  replace hh := hh.whole
  have hr := Prog.Runs.of_post hsched hend
  have a : Audit ℓ d runs runs G D := ⟨hd,hc,hr.1,fun _ => List.prefix_refl _,hr.later,hr.2.1,he,.inr hh⟩
  have hb := checked_barrier hd
  refine no_stall hb hc.block hr he hh ?_
  intro t
  by_contra bad
  obtain ⟨s,hs,hend⟩ := hend t
  obtain ⟨z,hz⟩ := of_run hs
  have finish (hl : Live G D t (runs t).length) : Exited ((ℓ.prog d).env t) (z.st (runs t).length) := by
    rw [hz]
    exact hang_exit hb he hr.1 (Live.all_done he hh hl) hend
  suffices ∃ y : Challenge ℓ d, ¬ y.Finished by
    obtain ⟨y,hy⟩ := this
    exact hy (path y)
  refine ⟨{
    hc := hc
    hd := hd
    t := t
    rs := runs t
    u := wire (ℓ := ℓ) runs t.1 (t.2.val/32)
    tape := z
    active := fun i m => Live G D t i ∧ Reached G D t m
    initial := ⟨fun _ _ _ _ _ h => (Nat.not_lt_zero _ h).elim,by simp [Reached]⟩
    more := ?_
    next := ?_
    param := fun h => a.param z h.1
    privateRead := fun h => a.privateRead h.1
    instanceAt := a.instanceAt
    failed := ?_
    returned := ?_ },?_⟩
  · intro i k h hi _ _ hp
    rcases hi.eq_or_lt with rfl | hi
    · obtain ⟨_,_,hv⟩ := hp
      exact (not_exited hv (finish h.1)).elim
    exact hi
  · intro i m r h hi ho
    exact (Live.next he hh h.1 h.2 hi ho.1).resolve_left bad
  · intro i m r x ins h hi ho _ hf hpc _
    have hnext := ((Live.next he hh h.1 h.2 hi (by simp [ho,meetEv])).resolve_left bad).1
    have hlast : i + 1 = (runs t).length := z.fault_last (List.getElem?_eq_some_iff.mp hi).1 hf
    rw [hlast] at hnext hpc
    have hx := finish hnext
    unfold Exited at hx
    rw [hpc] at hx
    exact (not_exited (z.step hi) hx).elim
  · intro i m r x mt h hi hcnt hm hv _
    have hnext : Live G D t (i+1) ∧ Reached G D t (m+1) := by
      rcases hv with ⟨hn,ho⟩ | ⟨rfl,_,_,ho⟩
      · exact (Live.warp he hh h.1 h.2 hi hc.block hm hn hcnt ho).resolve_left bad
      exact (Live.bar he hh h.1 h.2 hi hc.block hcnt ho).resolve_left bad
    obtain ⟨ho,hw⟩ := a.sync hi hcnt hv
    exact ⟨a.gathered hnext.1 ho hw (a.sent (fun y _ => (path y).1) m fun _ _ _ _ _ _ _ _ h => (Warp.visit h).length),hnext⟩
  · rintro ⟨⟨hl,hreach⟩,_,_,_,hm⟩
    change (z.st (runs t).length).meets = rounds t.2.val at hm
    change Reached G D t (z.st (runs t).length).meets at hreach
    rw [hm] at hreach
    exact bad (.inl ⟨Live.all_done he hh hl,hreach⟩)

#print axioms no_hang

end Lachesis.Router
