import Kernels.MoeDispatch.Send.Scatter
import Kernels.MoeDispatch.Finish.Clean
import Kernels.MoeDispatch.Finish.Valid

/-! # No failed instruction and no premature stop in dispatch

A scatter is legal because the pointer load has already executed. The
last-block shuffle can step even at the boundary. For an issued shuffle,
the source's offer comes from a completed rendezvous. -/

namespace Lachesis.Dispatch.History
open Front Exec Send Finish
variable {S : Launches} {C : Calls} {H : History S C}
    {t : S.Thread} {ht : t.1.val/8%6 = 1} {i k : Nat} {e : H.E}

namespace Sends
variable (D : H.Sends)

theorem clean {rc : Record}
    (v : (D.plan t ht).Visit i rc)
    (seen : i ≤ (D.path t).cut)
    (prior : ∀ ⦃n x⦄, n < i → ownAt H.runs t n 0 0 = some x →
      ∃ e, H.X.ev e = .own t (t,n) 0 x)
    (shfl : t.2.2.val < 32 →
      i = shuffleAt (D.plan t ht).triggerAt (C.rows (t.1.val/48) (t.1.val%8)) t.2.2.val →
      ((D.plan t ht).last.bid.offers.ins 0).isSome) :
    rc.fails = false := by
  cases v with
  | @put d z a hn hd hv ha go =>
    have rd := (D.plan t ht).dest_record hn hd hv ha
    have lt : (D.plan t ht).colStep d z a < (D.plan t ht).colStep d z a+4 := by omega
    have load : ∃ f, D.Loaded t ht d z a f := prior lt (by
      rw [ownAt,(D.path t).agree _ (lt.trans_le seen),rd]; rfl)
    obtain ⟨f,hf⟩ := load
    obtain ⟨w,idx,cta,lane⟩ := H.send_lane ht (u:=a) (by omega)
    obtain ⟨_,_,eq⟩ := D.place hn hd hv ha hf idx cta lane (by rw [idx]; exact ht) go
    rw [eq]; rfl
  | finish mem => exact (D.plan t ht).last.clean mem shfl
  | _ => rfl

include D in
theorem no_fail (ht : t.1.val/8%6=1) (he : H.X.ev e = .own t (t,i) k .fail) : False := by
  obtain ⟨mem,h⟩ := (D.path t).observed (D.aligned t ht) he (D.plan t ht).walk
  have ok := D.clean ((D.plan t ht).find mem) ((D.aligned t ht).seen he).le
    (fun _ _ lt hx => H.earlier he (.inl lt) hx) (D.clean_step he)
  exact Bool.false_ne_true (ok.symm.trans (StepOut.fails_iff.mpr h.mem))

theorem finishes (ht : t.1.val/8%6=1) (all : H.Present t) : (D.path t).Finishes := by
  let p := D.plan t ht
  apply (D.path t).advances p.walk
  · exact ⟨_,p.post_mem (List.mem_append_right _ (.head _))⟩
  intro stop r mem
  refine D.clean (p.find mem) le_rfl (fun _ _ _ h => all h) ?_
  intro hu pos
  obtain ⟨rc,y,valid⟩ := p.broadcast_valid ht rfl rfl rfl hu
  rw [pos] at stop
  exact (stop _ _ valid).elim

end Sends

theorem Ready.send_exit (R : H.Ready) (ht : t.1.val/8%6=1) (all : H.Present t) : H.Exits t := by
  classical
  refine ⟨fun _ => True,fun P => ?_⟩
  let Q := Function.update (fun u => Classical.choice (H.of_issued u (fun _ => True))) t P
  have align (u : S.Thread) (hu : u.1.val/8%6=1) : (Q u).Aligned := by
    apply R.align _ (sites := Send.sites (C.rows (u.1.val/48) (u.1.val%8)))
    intro w eq W
    have hw : w.1.val/8%6=1 := by rw [eq]; exact hu
    obtain ⟨p⟩ := Send.trace W hw
    have s := p.scheduled hw
    rw [eq] at s
    exact s
  let D : H.Sends := ⟨Q,align,fun u hu => Classical.choice (Send.trace (Q u) hu)⟩
  have eq : Q t = P := by simp [Q]
  rw [← eq]
  exact ⟨D.aligned t ht,D.finishes ht all⟩

end Lachesis.Dispatch.History
#print axioms Lachesis.Dispatch.History.Ready.send_exit
#print axioms Lachesis.Dispatch.History.Sends.no_fail
