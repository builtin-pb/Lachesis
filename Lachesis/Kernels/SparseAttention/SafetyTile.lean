import Kernels.SparseAttention.SafetyExchange
import Kernels.SparseAttention.SoftLoop

/-! # Probability publication, rescaling, and end-of-row statistics -/

namespace Lachesis.SparseAttention.Safety.Checks
open Front

variable {k : KLaunch} {t : Thread k} {q : Tree}
    {r i j x y z a n : Nat} {f : Nat → Nat}

private theorem publishP (more : Checks k q) :
    Checks k (Tree.publishP t f q) := by
  exact fence (batch (fun _ _ _ => store) more)

private theorem rescale (more : Checks k q) : Checks k (Tree.rescale t a q) := by
  refine fence (batch ?_ (fence more))
  intro _ _ _ rest
  exact tcRead Clean.cells fun _ _ => tcWait (remember fun _ =>
    tcStore Clean.cells (tcWait rest))

private theorem handoff {moves : Bool} (more : Checks k q) :
    Checks k (Tree.handoff t i j a moves f q) := by
  have out : Checks k (Tree.fence (.proxy (.sp .shared)) (Tree.arrive t.1 229552 i t.2 0 q)) :=
    fence (arrive more)
  have cont : Checks k (Tree.continuePV t j a moves
      (Tree.fence (.proxy (.sp .shared)) (Tree.arrive t.1 229552 i t.2 0 q))) := by
    unfold Tree.continuePV
    split
    · exact rescale out
    · exact out
  unfold Tree.handoff Tree.previousPV
  split
  · exact publishP cont
  · exact wait (publishP cont)

theorem softTiles {last : Nat → Nat → Nat → Tree}
    (more : ∀ x y z, Checks k (last x y z)) :
    Checks k (Tree.softTiles t r last i j n x y z) := by
  induction n generalizing i j x y z with
  | zero => exact more _ _ _
  | succ n ih =>
    rw [Tree.softTiles]
    exact exchange fun _ => peak fun _ => center fun _ _ _ _ =>
      remember fun _ => handoff ih

private theorem stats (more : Checks k q) : Checks k (Tree.softStats t r x z q) := by
  simp only [Tree.softStats]
  exact remember fun _ => param (store
    (param (store more)))

private theorem reciprocal {next : Bool → Nat → Tree}
    (more : ∀ l a, Checks k (next l a)) : Checks k (Tree.softReciprocal t x y next) :=
  param (remember fun _ => vote fun _ => more _ _)

theorem finish {next : Bool → Nat → Tree}
    (more : ∀ l a, Checks k (next l a)) : Checks k (Tree.softFinish t r i x y z next) := by
  refine wait (store (bar
    (read4 fun _ _ => remember fun _ => param ?_)))
  by_cases h : t.2.val < 64
  · rw [ite_eq_left h]
    exact remember fun _ => stats (reciprocal more)
  · rw [ite_eq_right h]
    exact reciprocal more

end Lachesis.SparseAttention.Safety.Checks
#print axioms Lachesis.SparseAttention.Safety.Checks.softTiles
