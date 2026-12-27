import Kernels.GatedDelta.ProtocolSend
import Kernels.GatedDelta.ProtocolUnique
import Kernels.GatedDelta.ProtocolReuse

/-! # No two positions compete for the same seat

The word and turn determine an absolute index. The task boundaries
partition the index space, including one more position per task on
the state channels. The seat then determines the issuing thread. -/

namespace Lachesis.GatedDelta.Protocol

open Front

variable {k : KLaunch} {c m p : Nat} {x : MbWord} {s t : Place k c} {lead : Nat → Nat}

def Place.Selected (s : Place k c) (lead : Nat → Nat) : Prop :=
  s.w < 12 ∧ s.elect = decide (s.lane = lead s.w)

theorem Place.assigned (hs : s.op = .arrive x m p) (sel : s.Selected lead) :
    s.tick.u < turns x.channel ∨ x.channel = .state ∧ x.back = false := by
  obtain ⟨_,ht,seat,eq,_⟩ := s.arrived hs
  have sub := (body_assigned sel.1 s.lt s.elect _ _ ht _ seat).1
  have lt : s.tick.u < 2 := by
    rcases s.turn hs with h | h <;> omega
  subst x
  simp only [Channel.word]
  rcases sub with e | h | h | h | h
  · cases h : s.tick.channel <;> simp [turns,e]
  · exact .inr h
  all_goals left; rw [h]; exact lt

private theorem nonstate {y : Channel} {n n' u u' i l : Nat}
    (ne : y ≠ .state) (h : u < turns y) (h' : u' < turns y)
    (stage : n % y.depth = n' % y.depth)
    (turn : y.turn i n u = y.turn l n' u') :
    n = n' ∧ u = u' := by
  cases y <;> simp [Channel.depth,Channel.turn,turns] at ne h h' stage turn <;> omega

theorem Place.arrIndex (hs : s.op = .arrive x m p) (sel : s.Selected lead)
    (ht : t.op = .arrive x m p) (sel' : t.Selected lead) :
    s.i = t.i ∧ s.tick.j = t.tick.j ∧ s.tick.u = t.tick.u := by
  obtain ⟨_,sb,sp,se,sm⟩ := s.arrived hs
  obtain ⟨_,tb,tp,te,tm⟩ := t.arrived ht
  have sy : s.tick.channel = x.channel := congrArg MbWord.channel se
  have ty : t.tick.channel = x.channel := congrArg MbWord.channel te
  have ss := s.assigned hs sel
  have ts := t.assigned ht sel'
  have sj := s.turn hs
  have tj := t.turn ht
  rw [sy] at sm
  rw [ty] at tm
  by_cases eq : x.channel = .state
  · rw [eq,Channel.turn] at sm tm
    have sk := (body_linked _ _ _ _ _ sb (by simp [sp])).2.1 (sy.trans eq)
    have tk := (body_linked _ _ _ _ _ tb (by simp [tp])).2.1 (ty.trans eq)
    have so : s.tick.u = 0 → s.tick.j = 0 ∨ x.back = true := by
      intro u
      cases b : x.back
      · exact .inl (sk ((congrArg MbWord.back se).trans b) u).2.2
      · exact .inr rfl
    have to' : t.tick.u = 0 → t.tick.j = 0 ∨ x.back = true := by
      intro u
      cases b : x.back
      · exact .inl (tk ((congrArg MbWord.back te).trans b) u).2.2
      · exact .inr rfl
    have sk' : s.tick.u = 0 ∨ s.tick.u = 1 ∧ x.back = false := by
      have hu : s.tick.u < 2 := by rcases sj with h | h <;> omega
      by_cases zero : s.tick.u = 0
      · exact .inl zero
      refine .inr ⟨by omega,?_⟩
      rcases ss with lt | h
      · rw [eq] at lt
        change s.tick.u < 1 at lt
        omega
      exact h.2
    have tk' : t.tick.u = 0 ∨ t.tick.u = 1 ∧ x.back = false := by
      have hu : t.tick.u < 2 := by rcases tj with h | h <;> omega
      by_cases zero : t.tick.u = 0
      · exact .inl zero
      refine .inr ⟨by omega,?_⟩
      rcases ts with lt | h
      · rw [eq] at lt
        change t.tick.u < 1 at lt
        omega
      exact h.2
    obtain ⟨same,sum⟩ := locate_unique (x := .state) (k := k) (c := c)
      (i := s.i) (l := t.i) (j := s.tick.j+s.tick.u) (r := t.tick.j+t.tick.u)
      (by simp only [extra]; omega) (by simp only [extra]; omega)
      (by simp only [offset,extra,Nat.mul_one]; omega)
    refine ⟨same,?_⟩
    cases h : x.back <;> simp [h] at so to' sk' tk' <;> omega
  · have stage := congrArg MbWord.stage (se.trans te.symm)
    simp only [Channel.word,sy,ty] at stage
    obtain ⟨ord,u⟩ := nonstate eq (ss.resolve_right (fun h => eq h.1))
      (ts.resolve_right (fun h => eq h.1)) stage (sm.trans tm.symm)
    obtain ⟨si,_⟩ := sj.resolve_right (fun h => eq h.1)
    obtain ⟨ti,_⟩ := tj.resolve_right (fun h => eq h.1)
    obtain ⟨same,chunk⟩ := locate_unique (x := .rounded) (k := k) (c := c)
      (i := s.i) (l := t.i) (j := s.tick.j) (r := t.tick.j) si ti
      (by simpa [offset,extra] using ord)
    exact ⟨same,chunk,u⟩

private theorem label_eq {s t : Tick} (hj : s.j = t.j) (hy : s.channel = t.channel)
    (hb : s.back = t.back) (hu : s.u = t.u) (hp : s.seat = t.seat) :
    s.label = t.label := by simp [Tick.label,hj,hy,hb,hu,hp]

theorem sameArrival (hs : s.op = .arrive x m p) (sel : s.Selected lead)
    (ht : t.op = .arrive x m p) (sel' : t.Selected lead) : s = t := by
  obtain ⟨i,j,u⟩ := s.arrIndex hs sel ht sel'
  obtain ⟨_,sb,sp,se,_⟩ := s.arrived hs
  obtain ⟨_,tb,tp,te,_⟩ := t.arrived ht
  have sy : s.tick.channel = t.tick.channel := congrArg MbWord.channel (se.trans te.symm)
  have b : s.tick.back = t.tick.back := congrArg MbWord.back (se.trans te.symm)
  have a := (body_assigned sel.1 s.lt s.elect _ _ sb _ sp).2
  have a' := (body_assigned sel'.1 t.lt t.elect _ _ tb _ tp).2
  rw [sy,b,u] at a
  obtain ⟨w,l,e⟩ := owner_unique a a' s.lt t.lt sel.2 sel'.2
  rw [w,l,e,i] at sb
  have z := body_unique _ _ _ _ sb tb (label_eq j sy b u (sp.trans tp.symm))
  cases s; cases t
  simp only [Place.mk.injEq]
  exact ⟨w,l,e,i,z⟩

end Lachesis.GatedDelta.Protocol
