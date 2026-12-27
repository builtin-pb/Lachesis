import Proofs.Kit.Facts

/-! # The order used for induction on a rank's counter

The early start orders the next call by causality alone. For the counter we can still induct on calls and, within each call, on reads-from and the poll before the reset. Once a chain of reads-from has reached this word it stays there, since only an event which also writes can continue the chain. -/

namespace Lachesis.AllReduce

open Exec

namespace CountTime
variable {I : Ids} {E : Type} {G : Exec I E} {p : E → E → Prop}

/-- For the induction only. The added steps start and end on this one word. -/
def time (G : Exec I E) (p : E → E → Prop) : E → E → Prop :=
  Relation.TransGen fun x y => (∃ l, G.rf x l y) ∨ p x y

/-- An alleged cycle either uses just reads-from or visits the word. -/
private theorem pivot {x y : E} (h : time G p x y) :
    G.Before x y ∨ ∃ a b, p a b ∧ (x = a ∨ time G p x a) ∧ time G p a y := by
  induction h with
  | single e =>
    rcases e with r | s
    · exact .inl (.single (.inr (.inr r)))
    · exact .inr ⟨_,_,s,.inl rfl,.single (.inr s)⟩
  | tail path e ih =>
    rcases ih with h | ⟨a,b,s,u,v⟩
    · rcases e with r | s
      · exact .inl (h.tail (.inr (.inr r)))
      · exact .inr ⟨_,_,s,.inr path,.single (.inr s)⟩
    · exact .inr ⟨a,b,s,u,v.tail e⟩

theorem irrefl (ok : G.Admitted) (tag : Nat → E → Prop)
    (starts : ∀ {x y}, p x y → ∃ i, tag i x)
    (ends : ∀ {x y}, p x y → ∃ j, tag j y)
    (stays : ∀ {i x y l}, tag i x → G.rf x l y → G.Writes y → ∃ j, tag j y)
    (step : ∀ {i j x y}, tag i x → tag j y → (∃ l, G.rf x l y) ∨ p x y →
      i ≤ j ∧ (i = j → G.Before x y)) (x : E) : ¬time G p x x := by
  intro cycle
  obtain h | ⟨a,b,s,u,v⟩ := pivot cycle
  · exact ok.noThinAir _ h
  obtain ⟨i,hi⟩ := starts s
  have path {y} (way : time G p a y) :
      (∀ j, tag j y → i ≤ j ∧ (i = j → G.Before a y)) ∧ (G.Writes y → ∃ j, tag j y) := by
    have stays' {k x y} (tx : tag k x) (e : (∃ l, G.rf x l y) ∨ p x y) :
        G.Writes y → ∃ j, tag j y := by
      rcases e with ⟨l,rf⟩ | pr
      · exact stays tx rf
      · exact fun _ => ends pr
    induction way with
    | single e => exact ⟨fun _ ty => step hi ty e,stays' hi e⟩
    | @tail x y _ e ih =>
      have mid : ∃ k, tag k x := e.elim
        (fun ⟨_,rf⟩ => ih.2 (ok.wf.rf_wf _ _ _ rf).1) starts
      obtain ⟨k,tk⟩ := mid
      refine ⟨fun j tj => ?_,stays' tk e⟩
      obtain ⟨left,l⟩ := ih.1 k tk
      obtain ⟨right,r⟩ := step tk tj e
      exact ⟨left.trans right, fun eq => (l (by omega)).trans (r (by omega))⟩
  have self : time G p a a := u.elim (fun e => e ▸ v) v.trans
  exact ok.noThinAir a (((path self).1 i hi).2 rfl)

end CountTime
end Lachesis.AllReduce
