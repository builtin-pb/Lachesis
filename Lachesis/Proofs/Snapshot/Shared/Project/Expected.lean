import Proofs.Snapshot.Shared.Project.Offer

/-! # Checking the offers of a finite sequence of meetings

The word fixes the order. The second function gives an operand, by the meeting's
place and line, only for the instructions for which the model compares it across lanes.
-/
namespace Lachesis.Project.Trace
open Flow Warp

def expects (word : List Nat) (arg : Nat → Nat → Option Nat) (k : Nat) (o : Offer) : Prop :=
  word[k]? = some o.site ∧ ∀ x, arg k o.site = some x → o.arg = x

variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)} {x : Trace e rs}
  {a : Nat} {w : List Nat}

def Expected (e : Env Nat L) (s : State) (v : Option Nat) :=
  ∃ o, e.code[s.pc]? = some (none,o) ∧ simpleMeeting o ∧ Ready e s ∧
    if checkedI o then argOf e s o = v ∧ v.isSome else v = none

/-- It suffices to know each meeting's operand from its place and line. -/
theorem Timed.of_expected [DecidableEq L] {arg : Nat → Nat → Option Nat}
    (check : ∀ ⦃i n⦄, a ≤ i → i < rs.length → (x.st i).fault = false → x.Ticks a i →
      (x.st i).meets = (x.st a).meets + n → w[n]? = some (x.st i).pc → Expected e (x.st i) (arg n (x.st i).pc)) :
    x.Timed a w (expects w arg) := by
  intro i n lo live clean past clock site
  obtain ⟨o,line,mask,ready,test⟩ := check lo live clean past clock site
  refine responds live rfl line mask ready (fun v val => ⟨site,fun u h => ?_⟩) fun msg ok => ?_
  · change arg n (x.st i).pc = some u at h
    split at test
    · rename_i checked
      exact Option.some.inj ((val checked).symm.trans (test.1.trans h))
    cases test.symm.trans h
  have same := Option.some.inj (ok.1.symm.trans site)
  refine ⟨same,fun checked => ?_⟩
  rw [ite_eq_left checked] at test
  obtain ⟨v,h⟩ := Option.isSome_iff_exists.mp test.2
  rw [ok.2 v (by rw [same]; exact h)]
  exact test.1.trans h

end Lachesis.Project.Trace
