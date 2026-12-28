import Kernels.GemmFp4.First

/-! # The earliest suspension cannot be the warp rendezvous

All 32 lanes reached the same symbolic meeting, and none could have
waited at this line before recording its arrival. -/
namespace Lachesis.GemmFp4.Stall
open Front Static Warp
set_option maxRecDepth 30000
set_option maxHeartbeats 2200000

theorem find_beat {τ : List Slot} {n : Nat} {p : Spot} (here : (beats τ)[n]? = some p) :
    ∃ i c, τ[i]? = some c ∧ c.meets ∧ c.spot = p ∧ (beats (τ.take i)).length = n := by
  induction τ generalizing n with
  | nil => simp [beats] at here
  | cons a τ ih =>
    cases yes : a.meets with
    | false =>
      simp [beats,yes] at here
      obtain ⟨i,c,h,m,e,len⟩ := ih (n := n) (by simpa [beats] using here)
      exact ⟨i+1,c,h,m,e,by simpa [beats,yes] using len⟩
    | true =>
      cases n with
      | zero =>
        exact ⟨0,a,rfl,yes,by simpa [beats,yes] using here,rfl⟩
      | succ n =>
        simp [beats,yes] at here
        obtain ⟨i,c,h,m,e,len⟩ := ih (n := n) (by simpa [beats] using here)
        exact ⟨i+1,c,h,m,e,by simp [beats,yes] at len ⊢; exact len⟩

variable {ℓ : KLaunch} {t u : Thread ℓ} {c d : Slot} {k m : Nat} {C : Stall ℓ}
  (a : ℓ.Admits text.program) (h : Contract ℓ text.program)
include a h

private theorem arrived (le : m ≤ C.stop u) (hit : (tape u (wins ℓ u))[m]? = some d) (md : d.meets) :
    Warp.Early C.X C.D u (.meet u.1 (u.2.val/32) full (beats ((tape u (wins ℓ u)).take m)).length) := by
  rcases le.eq_or_lt with rfl | lt
  · obtain ⟨_,d',j,w⟩ := (C.at_front a h u).resolve_left (fun e => (List.getElem?_eq_some_iff.mp hit).1.ne e.2)
    obtain rfl := Option.some.inj (hit.symm.trans w.here)
    obtain ⟨b,n,y,wb,eb,blocks,r,s,z,row,at_,clock,v,site,_⟩ := w.wait
    obtain ⟨k,small,sm,x,ar,older⟩ := first_arrival site v md (.inr ⟨_,_,_,at_⟩)
    obtain ⟨e,ev⟩ := C.exec.own_event (t := u) (i := C.stop u) (k := k) (j := 1)
      (x := .acc ⟨[.meet u.1 (u.2.val/32) full s.meets],.rmw sm .rendezvousArrive none x⟩)
      (by rw [ownAt,row]; exact ar)
    have done := wb.2.2 e (C.exec.upTo.order ev eb (.inr ⟨rfl,older _ _ _ at_ blocks⟩))
    rw [clock] at ev
    exact ⟨e,_,k,sm,x,done,small,ev⟩
  obtain ⟨s,z,r,row,v,site,ok,clock,_⟩ := C.returned a h lt hit
  obtain ⟨k,small,sm,x,ar,_⟩ := first_arrival site v md (.inl ok)
  obtain ⟨e,ev⟩ := C.window.done (k := k) (j := 1)
    (x := .acc ⟨[.meet u.1 (u.2.val/32) full s.meets],.rmw sm .rendezvousArrive none x⟩)
    lt (by rw [ownAt,row]; exact ar)
  rw [clock] at ev
  exact ⟨e.1,_,k,sm,x,e.2,small,C.restriction.own_iff.mp ev⟩

theorem First.assembled (first : C.First t c k) (meets : c.meets)
    (cta : u.1 = t.1) (warp : u.2.val/32 = t.2.val/32) :
    Warp.Early C.X C.D u (.meet t.1 (t.2.val/32) full (beats ((tape t (wins ℓ t)).take (C.stop t))).length) := by
  obtain ⟨b,n,y,_,_,blocks,r,s,z,_,at_,_,v,site,_⟩ := first.wait
  obtain ⟨j,_,_,_,_,prior⟩ := first_arrival site v meets (.inr ⟨_,_,_,at_⟩)
  have pos := prior _ _ _ at_ blocks
  have beat := beat_at first.here meets
  have ct := congrArg Fin.val cta
  rw [beats_eq (win' := wins ℓ u) ct.symm warp.symm] at beat
  obtain ⟨m,d,hit,md,eq,count⟩ := find_beat beat
  have le : m ≤ C.stop u := by
    apply first.reached a h hit (j := 0)
    rw [eq]
    apply time_same (.inl ⟨(role_eq ct warp).2.1,(role_eq ct warp).1⟩)
    unfold tick; split_ifs <;> omega
  have ar := arrived a h le hit md
  rwa [cta,warp,count] at ar

theorem First.no_warp (first : C.First t c k) (meets : c.meets)
    {b : C.E} {sm v} (w : C.X.WaitsAt C.D b)
    (ev : C.X.ev b = .own t (t,C.stop t) k (.acc ⟨[.meet t.1 (t.2.val/32) full
      (beats ((tape t (wins ℓ t)).take (C.stop t))).length],.read sm (.wait (.reached 32)) v⟩)) : False := by
  apply (Warp.answer (meet_apart rfl) C.run C.exec C.hang C.restriction C.admitted ev
    (fun u ct wp _ => first.assembled a h meets ct wp) (.inl (Warp.peers (by rw [h.threads]) _).symm)).not_blocked
  exact C.blocked b w

end Lachesis.GemmFp4.Stall
#print axioms Lachesis.GemmFp4.Stall.First.no_warp
