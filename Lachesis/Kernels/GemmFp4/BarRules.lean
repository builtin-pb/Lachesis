import Kernels.GemmFp4.BarRead

/-! # An arrival in a later round requires a completed wait for the preceding round -/
namespace Lachesis.GemmFp4
open Front Static Warp Exec
set_option maxRecDepth 30000
set_option maxHeartbeats 2200000

variable {ℓ : KLaunch} {E : Type} {X : Exec (ids (Thread ℓ) Nat Nat Loc) E}
  {runs : Thread ℓ → List (StepOut Loc)} {stop : Thread ℓ → Nat} {u : Nat} {one : Bool}
  (h : Contract ℓ text.program) (a : ℓ.Admits text.program) (hr : (ℓ.prog text.program).Runs runs)
  (hx : Window ℓ text.program runs X stop) (ad : X.Admitted)

include h a hr hx ad

theorem Window.bar_word {z : E} {v : Val} (ini : X.ev z = .init (.bar u (barId one)) v) :
    (bars X u).Word X one z := by
  have init : X.IsInit z := ⟨_,_,ini⟩
  have at_ : X.In z (.bar u (barId one)) := by simp [Exec.In,fp,ini]
  refine ⟨⟨_,at_⟩,by simp [Exec.Writes,ini],by simp [Exec.Reads,acc?,ini],?_,?_,
    fun _ _ _ _ => .inl init,?_,?_⟩
  · rw [wv,ini,hx.events.initial_value ini]
    cases one <;> rfl
  · rintro e wr ⟨l,mem,hit⟩
    obtain rfl : l = .bar u (barId one) := by simpa [Exec.In,fp,ini] using hit
    by_cases he : X.IsInit e
    · refine .inr (.inl (by
        by_contra ne
        exact ad.co_cycle (ad.wf.co_init e z he (by simp [Exec.Writes,ini]) ⟨_,mem,at_⟩ ne)
          (ad.wf.co_init z e init wr ⟨_,at_,mem⟩ (Ne.symm ne))))
    obtain ⟨b,eq,_,arr⟩ := hx.bar_event h a hr ad he (.inr wr) mem
    obtain rfl : one = b := by cases one <;> cases b <;> first | rfl | contradiction
    exact .inr (.inr (arr wr))
  · rintro e ⟨m,p,t,i,x,_,_,_,ev⟩ l
    simp [Exec.In,fp,ev,Ev.fp,ini]
  · rintro e ⟨m,t,i,n,x,y,b,_,_,_,_,ev⟩ l
    simp [Exec.In,fp,ev,Ev.fp,ini]

theorem Window.bar_rules (lim : ∀ t, stop t ≤ (runs t).length) (u : Nat)
    (initial : ∀ one, ∃ z v, X.ev z = .init (.bar u (barId one)) v) : (bars X u).Rules X := by
  refine ⟨hx.events.finite_noninitial,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rintro (_|_) <;> exact Nat.zero_lt_succ _
  · intro one _
    obtain ⟨z,v,ev⟩ := initial one
    exact ⟨z,hx.bar_word h a hr ad ev⟩
  · rintro one n p x ⟨t,i,v,_,rfl,visit,_⟩
    exact (sits_iff h).mp visit.sits
  · exact fun fst snd => hx.bar_unique h a hr ad fst snd
  · rintro one m p j r x ⟨t,i,v,_,rfl,seen,ev⟩ ⟨t',i',v',_,rfl,seen',ev'⟩
    cases ev.symm.trans ev'
    exact ⟨(seen.same seen').mp rfl,rfl⟩
  · rintro one m p x ⟨t,i,v,_,_,_,ev⟩
    exact ⟨.thread,.release,.cta,none,v,by rw [acc?,ev]; rfl,trivial⟩
  · rintro one m b ⟨t,i,n,v,y,x,ct,rfl,seen,ev,wait⟩
    refine .inr ⟨rfl,n,t.2.val,x,rfl,⟨t,i,v,ct,rfl,seen,ev⟩,?_,?_⟩
    · exact ad.po_acc_cause (hx.events.order ev wait (.inr ⟨rfl,by decide⟩)) ev wait
        (by simp [Exec.proxy,ev]) (by simp [Exec.proxy,wait])
    exact ⟨_,_,_,_,_,_,_,by simpa [Exec.rv,acc?,ev,Op.rv?] using wait⟩
  · rintro one m p x ⟨t,i,v,rfl,rfl,seen,ev⟩ _
    obtain ⟨j,prior⟩ := has_visit seen.sits (Nat.lt_of_succ_lt seen.lt)
    have lt := prior.before seen (Nat.lt_succ_self _)
    obtain ⟨b,q,y,z,ar,wait⟩ := hx.visited h a hr ad (lim t) prior (lt.trans_le (hx.past ev))
    refine ⟨q,⟨t,j,m,y,z,b,rfl,rfl,prior,ar,wait⟩,Relation.TransGen.single (.inl (.inl ⟨.inl ?_,
      hx.events.order wait ev (.inl lt),.inl ?_⟩))⟩
    · simp [Exec.blocks,acc?,wait,Op.blocks]
    simp [Exec.acq,acc?,wait,Op.acq]
  intro one n q _ no
  cases one <;> cases no

end Lachesis.GemmFp4
#print axioms Lachesis.GemmFp4.Window.bar_rules
