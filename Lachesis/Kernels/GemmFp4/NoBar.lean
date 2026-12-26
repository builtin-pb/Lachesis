import Kernels.GemmFp4.BarRules

/-! # A first wait cannot be on either of the CTA's barriers -/
namespace Lachesis.GemmFp4.Stall
open Front Static Exec
open Flow (State)
set_option maxHeartbeats 2600000
set_option maxRecDepth 30000

variable {ℓ : KLaunch} {C : Stall ℓ} {t u : Thread ℓ} {c : Slot} {k n : Nat} {one : Bool}

private theorem same_time (st : Sits one t) (su : Sits one u) (eq : t.1 = u.1)
    (n : Nat) {j : Nat} (le : j ≤ 2) : time u (visit one u n) j < time t (visit one t n) 3 := by
  cases one
  · simp only [visit, Bool.false_eq_true, ite_false]
    by_cases m : kind t = 4 <;> by_cases w : kind u = 4 <;> simp [m,w,time,tick,time_lt] <;> omega
  · rw [(visit_same (show pair u = pair t by simp [pair,eq]) (.inl rfl) n).1]
    apply time_same (.inr ⟨su,st⟩)
    simp only [visit,ite_true]
    split_ifs <;> simp [tick,farewell] <;> omega

private theorem initial (C : Stall ℓ) (u : Nat) (one : Bool) :
    ∃ z v, C.H.ev z = .init (.bar u (barId one)) v := by
  obtain ⟨z,hz⟩ := C.exec.initial (.bar u (barId one))
  let e := (⟨z,C.hang.1 _ ⟨_,_,hz⟩⟩ : {x // C.D x})
  have eq := C.restriction.1 e
  rw [show e.1 = z by rfl,hz] at eq
  cases ev : C.H.ev e <;> rw [ev] at eq <;> cases eq
  exact ⟨e,_,ev⟩

variable (a : ℓ.Admits text.program) (h : Contract ℓ text.program)
include a h

private theorem filled (first : C.First t c 3) (v : Visit one t n (C.stop t))
    (spot : c.spot = visit one t n) : (bars C.H t.1.val).Filled one n := by
  intro p hp
  change p < quota one at hp
  have small : p < ℓ.nthreads := by rw [h.threads]; cases one <;> simp [quota] at hp <;> omega
  let u : Thread ℓ := (t.1,⟨p,small⟩)
  have sits : Sits one u := (sits_iff h).mpr hp
  have lim : n < uses one u := by
    have := v.lt
    simpa only [uses,pair,u] using this
  obtain ⟨i,seen⟩ := has_visit sits lim
  obtain ⟨d,hit,op,site⟩ := seen.slot
  obtain ⟨x,y,ev⟩ := first.bar_came a h (bar_kind one) hit op
    (by intro s; rw [site]; exact visit_call one n _ sits)
    (by intro j le; rw [spot,site]; exact same_time v.sits sits rfl n le)
  exact ⟨x,u,i,y,rfl,rfl,seen,ev⟩

theorem First.no_bar (first : C.First t c k) : c.spot.pc ∉ barLines := by
  intro pc
  have op : c.op.isSome := by
    obtain ⟨b,j,y,w,ev,blocks,r,s,z,row,hit,clock,v,site,_⟩ := first.wait
    cases no : c.op
    · have body := site.2
      simp only [no] at body
      simp [body.2 _ _ v] at hit
    rfl
  have made : Made t (wins ℓ t) c.spot := ⟨_,List.mem_of_getElem? first.here,op,rfl⟩
  obtain ⟨one,sits,n,lt,spot⟩ := (visit_iff pc).mp made
  have v : Visit one t n (C.stop t) := ⟨sits,lt,c,first.here,op,spot⟩
  rcases first.toPaused.bar a h (bar_kind one) (by intro s; rw [spot]; exact visit_call one n _ sits)
    with ⟨_,met,b,_,_,w,ev⟩|⟨rfl,e,x,b,y,ev,w,wait⟩
  · exact first.no_warp a h met w ev
  have rules := C.window.bar_rules h a C.run C.admitted C.limit t.1 (initial C t.1)
  obtain ⟨z,_,ini⟩ := initial C t.1 one
  have word := C.window.bar_word h a C.run C.admitted ini
  have ar : (bars C.H t.1.val).arr one n t.2.val e := ⟨t,_,_,rfl,rfl,v,ev⟩
  have good : C.X.AnswersLast C.H b := rules.bar_answer C.admitted word rfl
    (fun l => by simp [Exec.In,fp,wait,Ev.fp,ini]) ar ⟨_,_,_,_,_,_,_,wait⟩ (filled a h first v spot)
  exact good.not_blocked (C.blocked b w)

end Lachesis.GemmFp4.Stall
#print axioms Lachesis.GemmFp4.Stall.First.no_bar
