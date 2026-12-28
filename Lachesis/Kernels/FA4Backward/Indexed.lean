import Kernels.FA4Backward.Closed

/-! # A single instruction index for every observed action of a thread

Even in the done part of a stall the same map must account for every
observed store. Only a disputed control action can fall just beyond
the log. Earlier actions have both their shape and their position. -/

namespace Lachesis.Backward
open Front Setup Script

variable {S : Launches} {H : History S} {u : S.Thread} {κ : Nat} {A : Type}
    {form : S.Thread → Nat → Record → Prop}

theorem Slots.Uniform.logged (D : Setup S) {p : S.Thread → Script A} {f n}
    (U : Slots.Uniform p form H κ)
    (sim : Lachesis.Flow.Sim (S.prog.env u) (fun _ _ => True) ((p u).plan u)
      n (S.prog.env u).start (f,[]))
    (hu : u.1.val = κ) :
    ∃ pos : Nat → Nat, ∀ {i : Nat} {q}, (H.runs u)[i]? = some q → H.Present u i →
    Quiet u q ∨ ∃ a m, (p u).shape a m q ∧ ((p u).reply a m q →
      ∃ rs more : List Record, ∃ acts rest : List A, ∃ log j,
        H.runs u = rs ++ more ∧ f = acts ++ rest ∧
        (p u).Positions u 0 rs acts log pos ∧ acts[j]? = some a ∧ pos j = i) := by
  obtain ⟨_,run⟩ := H.issued.1 u
  obtain ⟨pre,post,_,_,_,eq,_,reads,last⟩ := follow sim run
  obtain ⟨acts,log,pos,seq,_,_,path⟩ := reads.positions
  refine ⟨pos,?_⟩
  intro i q hr pe
  rcases lt_trichotomy i pre.length with lt | e | gt
  · rw [eq,List.getElem?_append_left lt] at hr
    rcases path.cover _ _ hr with ⟨h,_⟩ | ⟨j,hj,rfl⟩
    · exact .inl h
    obtain ⟨_,_,hr',shape,_⟩ := path.seen j _ (List.getElem?_eq_getElem hj)
    obtain rfl := Option.some.inj (hr'.symm.trans hr)
    exact .inr ⟨_,_,shape,fun _ => ⟨_,_,_,_,_,j,eq,seq,path,List.getElem?_eq_getElem hj,rfl⟩⟩
  · rw [eq,e,List.getElem?_append_right le_rfl,Nat.sub_self] at hr
    cases last with
    | more | exited => cases hr
    | field h _ => cases hr; exact .inl (.inr h)
    | wrong h no => cases hr; exact .inr ⟨_,_,h,fun yes => (no yes).elim⟩
  have hc := pe.before gt
  have atEnd : (H.runs u)[pre.length]? = post[0]? := by
    rw [eq,List.getElem?_append_right le_rfl,Nat.sub_self]
  cases last with
  | more | exited =>
    rw [eq,List.append_nil,List.getElem?_eq_none (by omega)] at hr; cases hr
  | field _ hn => exact (hn (Fields.heard H D atEnd (fun h => hc h))).elim
  | wrong hs hn => exact (hn (U.reply D hu atEnd hc hs)).elim

end Lachesis.Backward
#print axioms Lachesis.Backward.Slots.Uniform.logged
