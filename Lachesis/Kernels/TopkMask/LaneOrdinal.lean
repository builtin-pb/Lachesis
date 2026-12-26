import Kernels.TopkMask.LaneSite
import Kernels.TopkMask.LaneRounds
import Proofs.Kit.Warp.Later

/-! # From warp meetings to barrier phases

A thread counts every rendezvous in its meeting register. The CTA
word counts only arrivals. Earlier than any event in the admitted
prefix, every meeting has a site and every barrier has reached its
arrival. Thus deleting the shuffle sites from the sequence of meetings
gives the barrier ordinal, even in the done part of a stall.
-/

namespace Lachesis.TopkMask.Lane
open Front Exec Classical
variable {S : Launches} {t : S.Thread} {m n pc i j k : Nat} {r : Record}
    {H : History S} {e : H.E} {x : Ev (Option Nat × Loc)} {sites : S.Thread → Nat → Nat}

noncomputable def barriersBefore (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m+1 => barriersBefore f m + if IsBar (f m) then 1 else 0

theorem barriers_mono (f : Nat → Nat) : Monotone (barriersBefore f) :=
  monotone_nat_of_le_succ fun i => by rw [barriersBefore]; omega

structure Aligned (H : History S) (sites : S.Thread → Nat → Nat) : Prop where
  locate : ∀ {e t i k x}, H.X.ev e = .own t (t,i) k x → Special x →
    ∃ m r, (H.runs t)[i]? = some r ∧ Meeting t m (sites t m) r
  clean : ∀ {e t i k}, H.X.ev e = .own t (t,i) k .fail → False
  uniform : ∀ t u : S.Thread, t.1 = u.1 → t.2.1.val = u.2.1.val → sites t = sites u

def exchanges (r : Record) : Prop := ∃ l o y, Warp.MeetR r l o y

noncomputable def count (rs : List Record) (i : Nat) :=
  ((rs.take i).filter (fun r => decide (exchanges r))).length

theorem count_succ {rs : List Record} (hr : rs[i]? = some r) :
    count rs (i+1) = count rs i + if exchanges r then 1 else 0 := by
  simp only [count,List.take_add_one,hr,Option.toList_some,List.filter_append,List.length_append]
  by_cases h : exchanges r <;> simp [h]

private theorem meeting_number {env : Env Reg (Option Nat × Loc)} {s z} {rs : List Record}
    {l o y} (hi : Issues env s rs z) (hr : rs[i]? = some r) (hm : Warp.MeetR r l o y) :
    ∃ μ, l = env.meet μ (s.meets + count rs i) := by
  induction i generalizing rs s with
  | zero =>
    cases rs with
    | nil => cases hr
    | cons a rs =>
      obtain rfl : a = r := Option.some.inj hr
      obtain ⟨b,hb,_⟩ := hi
      obtain ⟨μ,_,hμ⟩ := (Warp.next_meets hb).2 l o y hm
      exact ⟨μ,hμ⟩
  | succ i ih =>
    cases rs with
    | nil => cases hr
    | cons a rs =>
      obtain ⟨b,hb,rest⟩ := hi
      obtain ⟨μ,hμ⟩ := ih rest hr
      have step : b.meets = s.meets + if exchanges a then 1 else 0 :=
        (Warp.next_meets hb).1
      refine ⟨μ,?_⟩
      rw [hμ,step]
      congr 1
      by_cases h : exchanges a <;> simp [count,h]; omega

theorem index_of_meet (hr : (H.runs t)[i]? = some r)
    (h : ∃ o y, Warp.MeetR r ((S.prog.env t).meet full m) o y) :
    count (H.runs t) i = m := by
  obtain ⟨o,y,hm⟩ := h
  obtain ⟨_,hi⟩ := H.issued.1 t
  obtain ⟨μ,eq⟩ := meeting_number hi hr hm
  rw [History.meet,History.meet] at eq
  have he := (Loc.meet.inj (Prod.mk.inj eq).2).2.2.2
  change m = 0 + count (H.runs t) i at he
  exact (Nat.zero_add _).symm.trans he.symm

theorem Meeting.rendezvous (hm : Meeting t m pc r) :
    ∃ o y, Warp.MeetR r ((S.prog.env t).meet full m) o y := by
  cases hm with
  | bar => split <;> exact ⟨_,_,0,0,rfl⟩
  | shuffle _ rep => cases rep <;> exact ⟨_,_,0,0,rfl⟩

namespace Aligned

/-- A failed earlier barrier would already have contributed its failure. -/
private theorem earlier_bar (h : Aligned H sites)
    (he : H.X.ev e = .own t (t,i) k x) (lt : j < i)
    (hr : (H.runs t)[j]? = some r) (hm : Meeting t m pc r) :
    H.barAt t j ↔ IsBar pc := by
  cases hm with
  | bar line y =>
    by_cases ok : Bar.agrees pc y = true
    · rw [ite_eq_left ok] at hr
      exact iff_of_true ⟨pc,m,y,hr⟩ line
    · rw [ite_eq_right ok] at hr
      have fail : ownAt H.runs t j 1 0 = some .fail := by rw [ownAt,hr]; rfl
      obtain ⟨_,hf⟩ := H.earlier he (.inl lt) fail
      exact (h.clean hf).elim
  | shuffle line rep =>
    refine iff_of_false ?_ line
    rintro ⟨p,n,y,hy⟩
    have len := congrArg (fun r : Record => r.own.length) (Option.some.inj (hr.symm.trans hy))
    cases rep <;> simp [Bar.arrival,barEvs,record,StepOut.fail,syncEvs] at len

theorem before (h : Aligned H sites)
    (he : H.X.ev e = .own t (t,i) k x) (hj : j ≤ i) :
    H.barIndex t j = barriersBefore (sites t) (count (H.runs t) j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    obtain ⟨n,a,eq,own⟩ := H.own he
    have hn : n = i := congrArg Prod.snd eq.symm
    subst n
    obtain ⟨_,hi,_⟩ := Option.bind_eq_some_iff.mp own
    have lt : j < i := hj
    have len := (List.getElem?_eq_some_iff.mp hi).1
    have hr := List.getElem?_eq_getElem (lt.trans len)
    rw [History.barIndex,ih lt.le,count_succ hr]
    by_cases yes : exchanges ((H.runs t)[j])
    · rw [ite_eq_left yes,barriersBefore]
      obtain ⟨l,o,y,b,c,hh⟩ := yes
      have visit : ownAt H.runs t j b c = some (.meet l o y) := by
        rw [ownAt,hr]; exact hh
      obtain ⟨_,hv⟩ := H.earlier he (.inl lt) visit
      obtain ⟨n,r,hr',hm⟩ := h.locate hv (.inr ⟨_,_,_,rfl⟩)
      rw [index_of_meet hr' hm.rendezvous]
      simp only [h.earlier_bar he lt hr' hm]
    · have no : ¬H.barAt t j := by
        rintro ⟨pc,m,y,hy⟩
        apply yes
        rw [Option.some.inj (hr.symm.trans hy)]
        exact ⟨_,_,_,0,0,rfl⟩
      simp [yes,no]

theorem index (h : Aligned H sites) (he : H.X.ev e = .own t (t,i) k x)
    {v : Told} (hr : (H.runs t)[i]? = some (Bar.arrival (S.prog.env t) pc m v)) :
    H.barIndex t i = barriersBefore (sites t) m := by
  rw [h.before he le_rfl,index_of_meet (m := m) hr ⟨_,_,0,0,rfl⟩]

end Aligned
end Lachesis.TopkMask.Lane
#print axioms Lachesis.TopkMask.Lane.Aligned.index
