import Kernels.GemmFp4.NoHand

/-! # The pair's sole allocation sees the initial pool -/
namespace Lachesis.GemmFp4.Stall
open Front Static Warp Exec
open Flow (State Took)
set_option maxRecDepth 30000
set_option maxHeartbeats 2500000

variable {ℓ : KLaunch} {t u : Thread ℓ} {C : Stall ℓ} {c d : Slot} {i j k m n p : Nat}
  {e f q : {x // C.D x}} (a : ℓ.Admits text.program) (h : Contract ℓ text.program)

include a h

theorem First.no_room (first : C.First t c 2) (spot : c.spot = grantAt)
    (zero : kind t = 0) (lead : t.2.val = 0) (side : rank t = 0)
    {b : C.E} {y : Val} {base : Nat} (wait : C.X.WaitsAt C.D b)
    (ev : C.X.ev b = .own t (t,C.stop t) 2 (.acc ⟨[.alloc (2 * pair t) 2],
      .rmw .weak (.alloc base 16) (some (.wait (.room 16))) y⟩)) : False := by
  obtain ⟨z,ini,at_⟩ := initial_word C (.alloc (2 * pair t) 2)
  refine Exec.AnswersLast.not_blocked (one_goes C.admitted C.window.events.finite_noninitial ini at_ ev ?_) (C.blocked b wait)
  intro w wr loc _
  by_cases init : C.H.IsInit w
  · rw [(C.window.pool_state h a C.run C.admitted _).start w init loc]
    exact ⟨rfl,rfl⟩
  exfalso
  obtain ⟨u,m,d,lane,uz,pair',slot,op,site⟩ := C.window.pool_writer h a C.run C.admitted init wr loc
  have same : pair u = pair t := by omega
  rcases site with ⟨head,even,_,_,post,_⟩|⟨pc,_,tail,_,post⟩
  · obtain rfl := same_leader lead lane (side.trans even.symm) same.symm
    obtain rfl := (sorted_index (tape_sorted _ _) first.here slot).2.mp (spot.trans head.symm)
    obtain ⟨_,_,_,_,_,_,r,s,z,row,_,_,_,_,took,_⟩ := first.wait
    rw [spot] at took
    obtain ⟨name,inj,_,named,_⟩ := C.exec.upTo
    obtain ⟨i,j,idx,nm,at_⟩ := Prog.own_name named ev
    obtain ⟨i',j',idx',nm',at'⟩ := Prog.own_name named (C.restriction.own_iff.mp post)
    cases idx; cases idx'
    rw [ownAt,row,Option.bind_some] at at_ at'
    obtain ⟨_,_,_,_,rfl,_⟩ := granted (u := 2 * pair t) h zero took at_ (by simp)
    obtain ⟨_,_,_,_,rfl,_⟩ := granted (u := 2 * pair t) h zero took at' (by simp)
    exact wait.1 (inj (nm'.trans nm.symm) ▸ w.2)
  obtain ⟨n,d',slot',op',site'⟩ := at_tensor (p := grantAt) uz (.inl rfl)
  have lt := (sorted_index (tape_sorted _ _) slot' slot).1.mp (by rw [site',tail]; simp [Spot.lt_def,farewell,grantAt])
  by_cases even : rank u = 0
  · obtain rfl := same_leader lead lane (side.trans even.symm) same.symm
    obtain rfl := (sorted_index (tape_sorted _ _) first.here slot').2.mp (spot.trans site'.symm)
    exact lt.not_ge (C.window.past post)
  have odd : rank u = 1 := by have := rank_lt u; omega
  have past := lt.trans_le (C.window.past post)
  obtain ⟨r,s,z,row,ok,took⟩ := C.window.passed h a C.run C.admitted past (C.limit u) slot' op'
  rw [site'] at took
  obtain ⟨x,read⟩ := ((grant_steps h uz took (.inl ok)).1 lane).2.2 odd
  obtain ⟨q,got⟩ := C.window.done (k := 2) (j := 0)
    (x := .acc ⟨[.hand (2 * pair u)],.read (.strong .relaxed .cluster) (.wait (.cmp .ne 8 false 0 false)) x⟩)
    past (by rw [ownAt,row,Option.bind_some,read]; rfl)
  obtain ⟨s,i,c',e,_,sl,sp,sr,sl',at',set,_⟩ := hand_source a h got
  exact first.toPaused.withheld spot sl' at' (same_leader sl lead (sr.trans side.symm) (sp.trans same)) set (by decide)

theorem First.no_tensor (first : C.First t c k) : c.spot.pc ∉ tensorLines := by
  intro pc
  obtain ⟨zero,spot⟩ := (steps_iff pc).mp first.toPaused.made
  rcases spot with spot|tail|tail
  case inr.inl => exact first.no_leave a h zero tail (.inl rfl)
  case inr.inr => exact first.no_leave a h zero tail (.inr rfl)
  obtain ⟨b,j,y,w,ev,blocks,r,s,z,row,hit,clock,v,site,took,kept⟩ := first.wait
  have met : c.meets = true := by
    have op : c.op ≠ none := by
      intro no
      have body := site.2
      simp only [no] at body
      simp [body.2 _ _ v] at hit
    have made := (tape_call h a (List.mem_of_getElem? first.here)).resolve_left op s
    rw [spot] at made
    exact made_meets made
  rw [spot] at took
  rcases (grant_steps h zero took (.inr ⟨_,_,_,hit⟩)).2 _ _ _ hit blocks with
    ⟨_,_,_,rfl⟩|⟨stage,low,_,rfl⟩|⟨lead,side,rfl,_,_,rfl⟩|⟨lead,_,_,rfl,when_⟩
  · rw [clock] at ev
    exact first.no_warp a h met w ev
  · rw [clock] at ev
    exact first.last_arrival a h spot zero met stage low w ev
  · exact first.no_room a h spot zero lead side w ev
  exact first.no_hand a h spot zero lead w ev when_

end Lachesis.GemmFp4.Stall
#print axioms Lachesis.GemmFp4.Stall.First.no_tensor
