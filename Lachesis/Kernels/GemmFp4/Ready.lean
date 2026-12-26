import Kernels.GemmFp4.GrantSteps

/-! # The grant's last rendezvous has one more arrival from the leader -/
namespace Lachesis.GemmFp4.Stall
open Front Static Warp Exec
open Flow (State Took)
set_option maxRecDepth 30000
set_option maxHeartbeats 2300000

variable {ℓ : KLaunch} {t u : Thread ℓ} {C : Stall ℓ} {c d : Slot} {k m n : Nat}
  (a : ℓ.Admits text.program) (h : Contract ℓ text.program)
include a h

theorem First.started (first : C.First t c k)
    (slot : (tape u (wins ℓ u))[m]? = some d) (op : d.op.isSome) (spot : d.spot = grantAt)
    (early : time u grantAt n < time t c.spot k) :
    ∃ (r : StepOut Loc) (s z : State), (C.runs u)[m]? = some r ∧
      s.meets = (beats ((tape u (wins ℓ u)).take m)).length ∧
      Took ((ℓ.prog text.program).env u) s (callAt u grantAt (data s)) r z ∧
      (r.fails = false ∨ ∃ k j : Nat, ∃ b : Access Loc Empty .thread, (r.own[k]?).bind (·[j]?) = some (.acc b)) ∧
      ∀ i, i ≤ n → ∀ x, r.own[i]? = some [x] → ∃ e, C.H.ev e = .own u (u,m) i x := by
  rw [← spot] at early
  rcases (first.reached a h slot early).eq_or_lt with rfl|lt
  · obtain ⟨_,_,j,w⟩ := (C.at_front a h u).resolve_left fun e => (List.getElem?_eq_some_iff.mp slot).1.ne e.2
    obtain rfl := Option.some.inj (slot.symm.trans w.here)
    obtain ⟨b,i,y,wait,ev,bl,r,s,z,row,hit,clock,v,at_,took,_⟩ := w.wait
    rw [spot] at took
    refine ⟨r,s,z,row,clock,took,.inr ⟨_,_,_,hit⟩,?_⟩
    intro i le x own
    obtain ⟨e,he⟩ := C.exec.own_event (t := u) (i := C.stop u) (k := i) (j := 0)
      (x := x) (by rw [ownAt,row]; simp [own])
    have gt : n < j := by
      by_contra! ge
      apply first.least _ _ _ w
      apply lt_of_le_of_lt _ early
      unfold time
      split <;> rw [time_le] <;> exact .inr ⟨rfl,.inr ⟨rfl,.inr ⟨rfl,tick_mono _ _ ge⟩⟩⟩
    have done := wait.2.2 e (C.exec.upTo.order he ev (.inr ⟨rfl,le.trans_lt gt⟩))
    exact ⟨⟨e,done⟩,C.restriction.own_iff.mpr he⟩
  obtain ⟨s,z,r,row,v,at_,ok,clock,_⟩ := C.returned a h lt slot
  have took := did_call h a (List.mem_of_getElem? slot) op at_ v
  rw [spot] at took
  refine ⟨r,s,z,row,clock,took,.inl ok,fun i _ x own => ?_⟩
  exact C.window.done (j := 0) lt (by rw [ownAt,row]; simp [own])

theorem First.last_arrival (first : C.First t c k) (spot : c.spot = grantAt)
    (zero : kind t = 0) (met : c.meets)
    (stage : t.2.val = 0 → if rank t = 1 then k = 6 else k = 8 ∨ k = 9) (low : 2 ≤ k)
    {b : C.E} {y : Val} (w : C.X.WaitsAt C.D b)
    (ev : C.X.ev b = .own t (t,C.stop t) k (.acc ⟨[.meet t.1 (t.2.val/32) full
      (beats ((tape t (wins ℓ t)).take (C.stop t))).length],.read .weak (.wait (.reached 33)) y⟩)) : False := by
  apply (Warp.answer (meet_apart rfl) C.run C.exec C.hang C.restriction C.admitted ev
    (fun u ct wp _ => first.assembled a h met ct wp) (.inr ⟨by rw [peers (by rw [h.threads])],?_⟩)).not_blocked (C.blocked b w)
  by_cases lane : t.2.val = 0
  · obtain ⟨b',j,y',w',ev',bl,r,s,z,row,hit,clock,v,at_,took,_⟩ := first.wait
    rw [spot] at took
    obtain ⟨i,x,idx,arr⟩ := ((grant_steps h zero took (.inr ⟨_,_,_,hit⟩)).1 lane).1
    have small : 1 < i := by split at idx <;> omega
    have lt : i < k := by
      have maybe := stage lane
      have le : i ≤ k := by split at maybe <;> split at idx <;> omega
      refine le.lt_of_ne fun eq => ?_
      subst i
      rw [arr] at hit
      cases j <;> simp at hit
      subst y'
      cases bl
    obtain ⟨e,he⟩ := C.exec.own_event (t := t) (i := C.stop t) (k := i) (j := 0)
      (x := .acc ⟨[.meet t.1 (t.2.val/32) full s.meets],.rmw .weak .rendezvousArrive none x⟩)
      (by rw [ownAt,row]; simp [arr,env_meet])
    have done := w.2.2 e (C.exec.upTo.order he ev (.inr ⟨rfl,lt⟩))
    rw [clock] at he
    exact ⟨e,_,_,_,_,_,done,small,he⟩
  obtain ⟨u,same,side,lead,uz⟩ := leader h t (rank t) (rank_lt t)
  have ct : u.1 = t.1 := Fin.ext (by unfold pair at same; unfold rank at side; omega)
  have wp : u.2.val/32 = t.2.val/32 := by
    rw [lead]
    unfold kind at zero; split_ifs at zero <;> omega
  have beat := beat_at first.here met
  rw [beats_eq (win' := wins ℓ u) (congrArg Fin.val ct.symm) wp.symm] at beat
  obtain ⟨m,d,slot,_,site,count⟩ := find_beat beat
  obtain ⟨n,d',oper⟩ : ∃ m : Nat, ∃ d : Slot, (tape u (wins ℓ u))[m]? = some d ∧ d.op.isSome ∧ d.spot = grantAt :=
    at_tensor uz (.inl rfl)
  obtain ⟨slot',op,site'⟩ := oper
  have idx := (sorted_index (tape_sorted u _) slot' slot).2.mp (site'.trans (site.trans spot).symm)
  subst n
  obtain rfl := Option.some.inj (slot'.symm.trans slot)
  have early : time u grantAt 8 < time t c.spot k := by
    rw [spot]
    apply time_same (.inl (uz.trans zero.symm))
    have ne := mt (first_lane zero) lane
    simp [tick,lead,ne,low.not_gt]; split_ifs <;> omega
  obtain ⟨r,s,z,_,clock,took,live,done⟩ := first.started a h slot op site' early
  obtain ⟨i,x,idx,arr⟩ := ((grant_steps h uz took live).1 lead).1
  obtain ⟨e,he⟩ := done i (by split at idx <;> omega) _ arr
  rw [env_meet,ct,wp,clock,count] at he
  exact ⟨e.1,_,_,_,_,_,e.2,by split at idx <;> omega,C.restriction.own_iff.mp he⟩

end Lachesis.GemmFp4.Stall
#print axioms Lachesis.GemmFp4.Stall.First.last_arrival
