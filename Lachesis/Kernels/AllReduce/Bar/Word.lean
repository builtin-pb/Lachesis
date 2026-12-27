import Kernels.AllReduce.Bar.Name

/-! # One phase per CTA word

There is exactly one arrival site and at most one wait site per thread and per word. No order between arrivals of distinct threads is prescribed. All accesses are atomic with each other on the singleton footprint. -/

namespace Lachesis.AllReduce.History
open Front Exec

variable {S : Launches} {C : Calls} {H : History S C} {e : H.E}
    {t u : S.Thread} {o : Option Nat} {c : Nat} {n : Fin 16}
    {ht : 8 ≤ t.1.val%16} {b : CtaBar}

section
variable {P : ∀ t, H.Prefix t} {N : NormPlans P}

theorem BarStage.shape (h : BarStage P N b t ht e) :
    H.X.Reads e ∧ H.X.obj e ∧ H.X.fp e = [(some t.1.val,.bar t.2.1.val (Norm.part b.meeting))] := by
  rcases h with he|⟨_,he⟩
  · simp [Exec.Reads,obj,acc?,fp_own he,he,CtaBar.arrive,bar,Ev.fp,Op.reads,Op.obj,Upd.obj,Launches.byte_own]
  · simp [Exec.Reads,obj,acc?,fp_own he,he,CtaBar.wait,bar,Ev.fp,Op.reads,Op.obj,Cond.obj,Launches.byte_own]

end

variable (P : ∀ t, H.Prefix t) (aligned : ∀ t, (P t).Aligned) (K : PushPlans P) (N : NormPlans P)

include P aligned K N

private theorem at_bar (hl : H.X.In e (o,.bar c n)) (hi : ¬H.X.IsInit e) :
    H.X.Reads e ∧ H.X.obj e ∧ H.X.fp e = [(o,.bar c n)] := by
  obtain ⟨_,_,_,rfl,rfl,rfl,h⟩ := bar_stage P aligned K N hl hi
  exact h.shape

theorem bar_safe (o : Option Nat) (c : Nat) (n : Fin 16) :
    ¬H.X.RaceAt (o,.bar c n) ∧ H.X.FedAt (o,.bar c n) := by
  constructor
  · rintro ⟨a,d,_,_,ha,hd,la,ld,_,ne,_⟩
    obtain ⟨_,oa,fa⟩ := at_bar P aligned K N la ha
    obtain ⟨_,od,fd⟩ := at_bar P aligned K N ld hd
    exact ne (.inr ⟨oa,od,by simp [SameFp,In,fa,fd]⟩)
  · intro a d _ ha no la
    exact (Bool.false_ne_true (no.symm.trans (at_bar P aligned K N la ha).2.1)).elim

theorem bar_reads (hl : H.X.In e (o,.bar c n)) (hi : ¬H.X.IsInit e) : H.X.Reads e :=
  (at_bar P aligned K N hl hi).1

theorem bar_arrival (ht : 8 ≤ t.1.val%16)
    (ha : H.X.Arrives (o,.bar c (Norm.part b.meeting)) b.form 896 1 t e) :
    H.X.ev e = .own t (t,b.pos N t ht) 2 (b.arrive (S:=S) t (b.told N t ht)) := by
  obtain ⟨_,_,hl,hi⟩ := BarWord.arr_ev ha
  obtain ⟨u,hu,d,_,_,eq,h⟩ := bar_stage P aligned K N hl hi
  obtain rfl : b = d := CtaBar.injective eq
  obtain ⟨_,_,_,he⟩ := ha
  rcases h with ev|⟨_,ev⟩
  · obtain rfl : t = u := (Event.own.inj (he.symm.trans ev)).1
    exact ev
  · have := he.symm.trans ev
    simp [CtaBar.wait] at this

open Classical in
theorem bar_word (b : CtaBar) (t : S.Thread) (ht : 8 ≤ t.1.val%16) :
    H.X.BarWord (some t.1.val,.bar t.2.1.val (Norm.part b.meeting))
      (t.1.val,t.2.1.val) b.form 896 (fun _ => 1) (fun _ => 0) where
  init _ := H.bar_initial t
  acc e hl hi := by
    obtain ⟨u,hu,d,hk,hc,eq,h⟩ := bar_stage P aligned K N hl hi
    obtain rfl : b = d := CtaBar.injective eq
    obtain hk := Option.some.inj hk
    refine ⟨u,by rw [H.cta_location,hk,hc],?_⟩
    rcases h with ev|⟨_,ev⟩
    · rw [CtaBar.arrive,bar,← hk,← hc] at ev
      exact .inl ⟨_,_,_,ev⟩
    · rw [CtaBar.wait,bar,← hk,← hc] at ev
      exact .inr ⟨_,_,_,_,ev⟩
  bound := ⟨1,by simp⟩
  one u e f he hf _ := by
    have hu : 8 ≤ u.1.val%16 := by
      obtain ⟨_,_,hl,hi⟩ := BarWord.arr_ev he
      obtain ⟨v,hv,_,_,_,_,h⟩ := bar_stage P aligned K N hl hi
      obtain ⟨_,_,_,ev⟩ := he
      rcases h with h|⟨_,h⟩ <;> exact (Event.own.inj (ev.symm.trans h)).1.symm ▸ hv
    exact (P u).same_arrival (aligned u) (b.record N u hu)
      (bar_arrival P aligned K N hu he) (bar_arrival P aligned K N hu hf)
  prev := by simp
  pos := by simp
  sum := H.bar_weight t ht _ (by simp)

end Lachesis.AllReduce.History
#print axioms Lachesis.AllReduce.History.bar_word
