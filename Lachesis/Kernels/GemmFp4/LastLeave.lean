import Kernels.GemmFp4.PoolWrite

/-! # A first wait at the tail has its peer's change in the pool -/
namespace Lachesis.GemmFp4.Stall
open Front Static Warp Exec
open Flow (State Took)
set_option maxRecDepth 30000
set_option maxHeartbeats 2000000

variable {ℓ : KLaunch} {t u : Thread ℓ} {C : Stall ℓ} {c d : Slot} {k m n pc : Nat}
  (a : ℓ.Admits text.program) (h : Contract ℓ text.program)

/-- A blocking wait at a word goes if each last write there lets it. -/
theorem one_goes {E : Type} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E} {D : E → Prop} {H : Exec (ids (Thread ℓ) Nat Nat Loc) {e // D e}} (hH : H.Admitted) (hfin : Set.Finite {e | ¬H.IsInit e}) {z : Loc} {w0 : {e // D e}} (h0 : H.IsInit w0) (hl0 : H.In w0 z)
    {t : Thread ℓ} {r : Thread ℓ × Nat} {j : Nat} {o : Op Empty .thread} {b : E} (hb : G.ev b = .own t r j (.acc ⟨[z], o⟩))
    (hval : ∀ w, H.Writes w → H.In w z → (∀ w', H.Writes w' → H.In w' z → ¬H.co w w') → (H.wv w).obj = true ∧ (o.withVal (H.wv w)).answers = true) : G.AnswersLast H b := by
  classical
  obtain ⟨w, h1, h2, h3⟩ := last_write hH (A := hfin.toFinset.filter fun w => H.Writes w ∧ H.In w z) (l := z) (fun w hw hl => by
    by_cases hi : H.IsInit w
    · exact .inl hi
    · exact .inr (Finset.mem_filter.2 ⟨by simpa using hi, hw, hl⟩)) (fun a ha => (Finset.mem_filter.1 ha).2) h0 hl0
  obtain ⟨h4, h5⟩ := hval w h1 h2 h3
  refine ⟨H.wv w, h4, ⟨w, z, by simp [Exec.In, Exec.fp, hb, Ev.fp], h1, h2, h3⟩, fun w' l' hbl hw1 hw2 hw3 => ?_, ?_⟩
  swap
  · cases o with
    | read _ u => cases u <;> simp [Exec.acc?, hb, Op.mapR, Op.withVal, Op.answers] at h5 ⊢ <;> assumption
    | rmw _ _ u => rcases u with _ | u <;> first | (simp [Exec.acc?, hb, Op.mapR, Op.withVal, Op.answers]; done) | (cases u <;> simp [Exec.acc?, hb, Op.mapR, Op.withVal, Op.answers] at h5 ⊢; assumption)
    | _ => simp [Exec.acc?, hb, Op.mapR, Op.withVal, Op.answers]
  obtain rfl : l' = z := by simpa [Exec.In, Exec.fp, hb, Ev.fp] using hbl
  by_contra hne
  have hne : w' ≠ w := fun e => hne (by rw [e])
  rcases hH.wf.co_total w' w hw1 h1 ⟨l', hw2, h2⟩ hne with h | h
  · exact hw3 w h1 h2 h
  · exact h3 w' hw1 hw2 h

theorem last_or {E : Type} {D : E → Prop} {H : Exec (ids (Thread ℓ) Nat Nat Loc) {e // D e}} (hH : H.Admitted) {e w : {e // D e}} {z : Loc} (he : H.Writes e) (hel : H.In e z) (hw : H.Writes w) (hwl : H.In w z) (hlast : ∀ w', H.Writes w' → H.In w' z → ¬H.co w w') : e = w ∨ H.co e w := by
  by_cases h : e = w
  · exact .inl h
  · exact .inr ((hH.wf.co_total w e hw he ⟨z, hwl, hel⟩ (Ne.symm h)).resolve_left (hlast e he hel))

theorem initial_word (C : Stall ℓ) (l : Loc) : ∃ z, C.H.IsInit z ∧ C.H.In z l := by
  obtain ⟨z,hz⟩ := C.exec.initial l
  let e := (⟨z,C.hang.1 _ ⟨_,_,hz⟩⟩ : {x // C.D x})
  have eq := C.restriction.1 e
  rw [show e.1 = z by rfl,hz] at eq
  cases ev : C.H.ev e <;> rw [ev] at eq <;> cases eq
  exact ⟨e,⟨_,_,ev⟩,by simp [Exec.In,fp,ev]⟩

theorem Paused.made (w : C.Paused t c k) : Made t (wins ℓ t) c.spot := by
  refine ⟨c,List.mem_of_getElem? w.here,?_,rfl⟩
  obtain ⟨b,j,y,_,_,_,r,s,z,row,hit,_,v,site,_⟩ := w.wait
  cases no : c.op
  · have body := site.2
    simp only [no] at body
    simp [body.2 _ _ v] at hit
  rfl

include a h

private theorem leader_edit (zero : kind u = 0) (lane : u.2.val = 0)
    (line : pc = 872 ∨ pc = 881)
    (slot : (tape u (wins ℓ u))[m]? = some d) (op : d.op.isSome) (spot : d.spot = farewell u pc)
    (le : m ≤ C.stop u) (more : m = C.stop u → ∀ j, C.Paused u d j → 2 < j) :
    ∃ e x, C.H.ev e = .own u (u,m) 2 (.acc ⟨[.alloc (2 * pair u) 2],.rmw .weak (leaveOp pc (rank u)) none x⟩) := by
  rcases le.eq_or_lt with rfl|lt
  · obtain ⟨_,_,j,w⟩ := (C.at_front a h u).resolve_left fun e => (List.getElem?_eq_some_iff.mp slot).1.ne e.2
    obtain rfl := Option.some.inj (slot.symm.trans w.here)
    obtain ⟨b,i,y,wait,ev,bl,r,s,z,row,hit,clock,v,at_,took,_⟩ := w.wait
    rw [spot] at took
    obtain ⟨x,ar⟩ := (leave_stage h zero line took (.inr ⟨_,_,_,hit⟩)).1 lane
    obtain ⟨e,he⟩ := C.exec.own_event (t := u) (i := C.stop u) (k := 2) (j := 0)
      (x := .acc ⟨[.alloc (2 * pair u) 2],.rmw .weak (leaveOp pc (rank u)) none x⟩)
      (by rw [ownAt,row]; exact ar)
    have done := wait.2.2 e (C.exec.upTo.order he ev (.inr ⟨rfl,more rfl j w⟩))
    exact ⟨⟨e,done⟩,x,C.restriction.own_iff.mpr he⟩
  obtain ⟨r,s,z,row,ok,took⟩ := C.window.passed h a C.run C.admitted lt (C.limit u) slot op
  rw [spot] at took
  obtain ⟨x,ar⟩ := (leave_stage h zero line took (.inl ok)).1 lane
  obtain ⟨e,he⟩ := C.window.done (k := 2) (j := 0)
    (x := .acc ⟨[.alloc (2 * pair u) 2],.rmw .weak (leaveOp pc (rank u)) none x⟩)
    lt (by rw [ownAt,row]; exact ar)
  exact ⟨e,x,he⟩

private theorem First.peer (first : C.First t c k) (zero : kind t = 0)
    (spot : c.spot = farewell t pc) (line : pc = 872 ∨ pc = 881)
    (stage : k = if t.2.val = 0 then 3 else 2)
    (same : pair u = pair t) (uz : kind u = 0) (lane : u.2.val = 0)
    (slot : (tape u (wins ℓ u))[m]? = some d) (op : d.op.isSome) (site : d.spot = farewell u pc) :
    ∃ e x, C.H.ev e = .own u (u,m) 2 (.acc ⟨[.alloc (2 * pair t) 2],.rmw .weak (leaveOp pc (rank u)) none x⟩) := by
  have lt : ∀ j, j ≤ 2 → time u d.spot j < time t c.spot k := by
    intro j le
    rw [spot,site,show farewell u pc = farewell t pc by simp [farewell,same]]
    apply time_same (.inl (uz.trans zero.symm))
    have lead : t.2.val % 32 = 0 ↔ t.2.val = 0 := ⟨first_lane zero,fun e => by rw [e]⟩
    rcases line with rfl|rfl <;> simp [tick,farewell,lane,lead,stage] <;> split_ifs <;> omega
  rw [← same]
  refine leader_edit a h uz lane line slot op site (first.reached a h slot (lt 0 (by decide))) ?_
  intro _ j w
  exact Nat.lt_of_not_ge fun le => first.least _ _ _ w (lt j le)


theorem First.no_leave (first : C.First t c k) (zero : kind t = 0)
    (spot : c.spot = farewell t pc) (line : pc = 872 ∨ pc = 881) : False := by
  obtain ⟨b,j,y,w,ev,blocks,r,s,z,row,hit,clock,v,site,took,kept⟩ := first.wait
  have met : c.meets = true := by
    have op : c.op ≠ none := by
      intro no
      have body := site.2
      simp only [no] at body
      simp [body.2 _ _ v] at hit
    have made := (tape_call h a (List.mem_of_getElem? first.here)).resolve_left op s
    rw [spot] at made
    rcases line with rfl|rfl <;> exact made_meets made
  rw [spot] at took
  rcases ((leave_stage h zero line took (.inr ⟨_,_,_,hit⟩)).2 _ _ _ hit).2 blocks with ⟨_,_,_,rfl⟩|⟨stage,_,rfl⟩
  · rw [clock] at ev
    exact first.no_warp a h met w ev
  obtain ⟨u,same,ranku,lane,uz⟩ := leader h t (1-rank t) (by omega)
  obtain ⟨m,d,slot,op,du⟩ := at_tensor (p := farewell u pc) uz
    (by rcases line with rfl|rfl; exact .inr (.inl rfl); exact .inr (.inr rfl))
  obtain ⟨f,yf,ef⟩ := first.peer a h zero spot line stage same uz lane slot op du
  obtain ⟨n,q,x,eq,prior⟩ : ∃ n q x, C.H.ev q = .own u (u,n) 2 (.acc
      ⟨[.alloc (2 * pair t) 2],.rmw .weak (.relinquish (rank u)) none x⟩) ∧ (pc = 881 → n < m) := by
    rcases line with rfl|rfl
    · exact ⟨_,_,_,ef,by omega⟩
    obtain ⟨n,qd,qs,qo,qp⟩ := at_tensor (p := farewell u 872) uz (.inr (.inl rfl))
    have earlier := (sorted_index (tape_sorted u _) qs slot).1.mp
      (by rw [qp,du]; simp [Spot.lt_def,farewell])
    have lt := earlier.trans_le (first.reached a h slot (j := 0) (by
      rw [spot,du,show farewell u 881 = farewell t 881 by simp [farewell,same]]
      apply time_same (.inl (uz.trans zero.symm))
      simp [tick,farewell,stage]; split_ifs <;> omega))
    obtain ⟨q,x,e⟩ := leader_edit (C := C) a h uz lane (.inl rfl) qs qo qp lt.le (fun bad => (lt.ne bad).elim)
    rw [same] at e
    exact ⟨n,q,x,e,fun _ => earlier⟩
  obtain ⟨w0,ini,loc⟩ := initial_word C (.alloc (2 * pair t) 2)
  refine Exec.AnswersLast.not_blocked ?_ (C.blocked b w)
  apply one_goes C.admitted C.window.events.finite_noninitial ini loc ev
  intro last wr at_ final
  have qw : C.H.Writes q := by rw [Exec.Writes,acc?,eq]; rfl
  have ql : C.H.In q (.alloc (2 * pair t) 2) := by simp [Exec.In,fp,eq,Ev.fp]
  obtain ⟨obj,quit,free⟩ := (C.window.pool_state h a C.run C.admitted _).dropped C.admitted
    (rank_lt u) qw (by simp [IsInit,eq]) ql (by rw [upd?,acc?,eq]; rfl)
    wr at_ (last_or C.admitted qw ql wr at_ final)
  refine ⟨obj,?_⟩
  rw [← ranku]
  rcases line with rfl|rfl
  · simp [leaveTest,Op.withVal,Op.answers,quit]
  have fw : C.H.Writes f := by rw [Exec.Writes,acc?,ef]; rfl
  have fl : C.H.In f (.alloc (2 * pair t) 2) := by simp [Exec.In,fp,ef,Ev.fp]
  have co := C.admitted.co_of_cause qw fw ⟨_,ql,fl⟩
    (by intro he; subst f; have := prior rfl; rw [ef] at eq; simp at eq; omega)
    (C.admitted.po_acc_cause (C.window.events.order eq ef (.inl (prior rfl))) eq ef
      (by simp [Exec.proxy,eq]) (by simp [Exec.proxy,ef]))
  have freed := free f fw (by simp [IsInit,ef]) fl (by rw [upd?,acc?,ef]; rfl) co
    (last_or C.admitted fw fl wr at_ final)
  simp [leaveTest,Op.withVal,Op.answers,freed]

end Lachesis.GemmFp4.Stall
#print axioms Lachesis.GemmFp4.Stall.First.no_leave
