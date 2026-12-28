import Kernels.FA4SplitContext.CombineExpected

/-! # Active and padding blocks in the third launch -/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare
open Dispatch (Location Record)
variable {S : Launches} {c : Call} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i k b off n : Nat} {z : State}
  {es : List (Entry Location)} {P : Path H t es z n}
  {r : Record}

inductive Route (H : History c S p f a) (t : S.Thread) : Nat → List (Entry Location) → Prop where
  | active {b : Nat} (A : Active c t b) : Route H t 790 (trace t c p a b (expected H t b))
  | pad (ht : t.1.val = 2) (ended : 2*c.queries ≤ t.2.1.val) :
      Route H t 86 (CScan.back t c p a)

theorem route (H : History c S p f a) (ht : t.1.val = 2) :
    ∃ n es, Route H t n es := by
  rcases lt_or_ge t.2.1.val (2*c.queries) with hx|ended
  · obtain ⟨b,⟨hb,lo,hi⟩,_⟩ := request H.contract hx
    exact ⟨_,_,.active ⟨ht,hb,lo,hi⟩⟩
  exact ⟨_,_,.pad ht ended⟩

theorem Route.sim (R : Route H t n es) :
    Sim (S.prog.env t) (fun _ _ => True) (script (S.prog.env t)) n
      (S.prog.env t).start es := by
  cases R with
  | active A => exact live H A.third A.request A.lo A.hi _
  | pad ht ended => exact CScan.idle H ht ended

theorem Route.path (R : Route H t n es) : ∃ z, Nonempty (Path H t es z n) := by
  obtain ⟨z,iss⟩ := H.issued.1 t
  exact ⟨z,segment R.sim iss⟩

theorem Route.third (R : Route H t n es) : t.1.val = 2 := by
  cases R with
  | active A => exact A.third
  | pad ht _ => exact ht

theorem Route.size (R : Route H t n es) : n ≤ 790 := by cases R <;> decide

theorem Route.perm (R : Route H t n es) :
    ∀ x ∈ es, Permitted (fun xs _ => FromPiece c p.ℓ xs) x := by
  cases R with
  | active A => exact permitted H A.third A.request A.lo A.hi _
  | pad _ _ => exact CScan.back_perm

theorem Checked.clear (h : Checked P es.length) (present : H.Present t) : P.post = [] := by
  by_contra bad
  obtain ⟨_,_,hx,hr,_⟩ := P.cut bad
  exact (h hr (History.Present.visible H present hr)).not_gt (List.getElem?_eq_some_iff.mp hx).1

theorem Checked.seen (h : Checked P es.length) {e : H.E} {x}
    (ev : H.X.ev e = .own t (t,i) k x) : i ≤ P.pre.length := by
  by_contra! gt
  obtain ⟨_,_,eq,raw⟩ := H.own ev
  cases eq
  obtain ⟨_,hr,_⟩ := Option.bind_eq_some_iff.mp raw
  have post : P.post ≠ [] := by
    intro no
    rw [P.steps_eq,no,List.append_nil,List.getElem?_eq_none gt.le] at hr
    contradiction
  obtain ⟨_,_,hx,_⟩ := P.cut post
  exact (h.later ev gt).not_gt (List.getElem?_eq_some_iff.mp hx).1

theorem Checked.issued (h : Checked P es.length) (present : H.Present t) :
    (H.runs t).length ≤ n ∧ Run (S.prog.env t) (S.prog.env t).start (H.runs t) z ∧
    ((∃ r y, Valid (S.prog.env t) z r y) ∨ P.todo = [] ∧ Exited (S.prog.env t) z) := by
  have done := h.clear present
  simp only [P.steps_eq,done,List.append_nil]
  refine ⟨P.limit,?_⟩
  rcases P.last with ⟨_,hr,yes⟩ | ⟨_,_,_,_,_,_,eq,_⟩
  · exact ⟨hr,yes⟩
  rw [done] at eq
  contradiction

theorem Checked.complete (h : Checked P es.length) (present : H.Present t)
    (exit : Exited (S.prog.env t) z) : Nonempty (Along 0 es (H.runs t)) := by
  rcases (h.issued present).2.2 with ⟨r,y,v⟩|⟨done,_⟩
  · exact (Exited.stuck exit r y v).elim
  simp only [P.script_eq,done,List.append_nil,P.steps_eq,h.clear present,List.append_nil]
  exact ⟨P.along⟩

end Lachesis.FA4SplitContext.Combine
