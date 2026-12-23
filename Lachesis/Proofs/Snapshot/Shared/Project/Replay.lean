import Proofs.Snapshot.Shared.Project.Block

/-!
# Reading the record of a block

Every response used by the path can be selected from the witness to the
run. Even a record issued past a stuck point has such a witness. The value
selected for an unexecuted read is irrelevant to the prefix already taken.
-/

namespace Lachesis.Project.Trace
open Flow

variable {L : Type} {e : Env Nat L} {rs : List (StepOut L)} (x : Trace e rs)
  {j b : Nat} {T : State → Prop} {w : List (Law L)} {a : Law L}

/-- The laws hold wherever this witness reaches. At the frontier we
still know the precondition, which can include enabledness. -/
def Replay (b : Nat) (w : List (Law L)) : Prop :=
  ∀ ⦃i : Nat⦄ ⦃a : Law L⦄, w[i]? = some a → b+i ≤ rs.length →
    a.before (x.st (b+i)) ∧ ∀ r, rs[b+i]? = some r →
      a.afterStep (x.st (b+i)) r (x.st (b+i+1)) ∧
      a.accepts (x.st (b+i)) r (x.st (b+i+1))

def Compatible (b : Nat) (w : List (Law L)) : Prop :=
  ∀ ⦃i : Nat⦄ ⦃a : Law L⦄, w[i]? = some a → ∀ r,
    a.afterStep (x.st (b+i)) r (x.st (b+i+1)) → a.accepts (x.st (b+i)) r (x.st (b+i+1))

theorem replay (h : chain e w T (x.st b)) (answers : x.Compatible b w) :
    x.Replay b w ∧ (b+w.length ≤ rs.length → T (x.st (b+w.length))) := by
  have hp (j : Nat) : x.Through b w j := by
    induction j with
    | zero => intro i _ _ hi; omega
    | succ j ih =>
      intro i a r hi ha hr
      by_cases lt : i < j
      · exact ih lt ha hr
      have : i = j := by omega
      subst i
      exact answers ha r (x.after h ih ha hr)
  refine ⟨?_,x.finish h (hp _)⟩
  intro i a hi bound
  exact ⟨(x.at_row h (hp _) bound hi).1,
    fun r hr => ⟨x.after h (hp _) hi hr, hp (i+1) (Nat.lt_succ_self _) hi hr⟩⟩

def answer (i d : Nat) : Nat := ((x.st (i+1)).regs d).getD 0

def pick (i : Nat) : Request Nat → Prop
  | .load _ _ _ d _ v => v = x.answer i d
  | _ => True

def Chosen (b : Nat) : Script → Prop
  | .done _ => True
  | .call n a w => x.pick (b+n) a ∧ Chosen (b+n+1) w

theorem compatible {w : Script} (h : x.Chosen b w) : x.Compatible b (laws e w) := by
  induction w generalizing b with
  | done n =>
    intro i a hi
    simp [laws,Word.expand,List.getElem?_replicate] at hi
    obtain ⟨_,rfl⟩ := hi
    exact fun _ _ => trivial
  | call n a w ih =>
    intro i t hi
    rcases h with ⟨first,later⟩
    rw [laws,Word.expand] at hi
    by_cases lt : i < n
    · rw [List.getElem?_append_left (by simpa)] at hi
      simp [lt] at hi
      subst t
      exact fun _ _ => trivial
    rw [List.getElem?_append_right (by simpa using le_of_not_gt lt),List.length_replicate] at hi
    cases he : i-n with
    | zero =>
      rw [he] at hi
      cases hi
      have eq : i = n := by omega
      subst i
      cases a <;> try exact fun _ _ => trivial
      rename_i o w k d y v
      rintro r ⟨l,c,j,_,_,_,hj⟩
      change v = _ at first
      simp [answer,hj] at first
      subst v
      exact hj
    | succ j =>
      rw [he,List.getElem?_cons_succ] at hi
      simpa only [show b+n+1+j = b+i by omega] using ih later hi

theorem read {w : Script} (h : chain e (laws e w) T (x.st b)) (p : x.Chosen b w) :
    x.Replay b (laws e w) ∧ (b+(laws e w).length ≤ rs.length → T (x.st (b+(laws e w).length))) :=
  x.replay h (x.compatible p)

end Lachesis.Project.Trace
