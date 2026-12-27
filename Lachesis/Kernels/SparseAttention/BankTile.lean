import Kernels.SparseAttention.BankExchange
import Kernels.SparseAttention.SoftLoop

/-! # Probability publication, rescaling, and end-of-row statistics -/

namespace Lachesis.SparseAttention.Bank.Checks
open Front

variable {boot : Prop} {k : KLaunch} {runs : Thread k → List Rec} {t : Thread k} {q : Tree}
    {r i j x y z a n : Nat} {f : Nat → Nat}

private theorem publishP (hw : wp t < 4) (more : Checks boot runs t q) :
    Checks boot runs t (Tree.publishP t f q) := by
  refine fence (batch ?_ more)
  intro b hb _ rest
  refine store ?_ rest
  intro fp h
  obtain ⟨u,hu,rfl⟩ := List.mem_map.mp h
  rw [List.mem_range] at hu
  apply Clean.shared
  intro v hv
  exact Safe.shared (by unfold Soft.prob Layout.p; omega)

private theorem rescale (more : Checks boot runs t q) : Checks boot runs t (Tree.rescale t a q) := by
  refine fence (batch ?_ (fence more))
  intro _ _ _ rest
  exact tcRead Clean.cells fun _ _ => tcWait (remember fun _ =>
    tcStore Clean.cells (tcWait rest))

private theorem handoff {moves : Bool} (hw : wp t < 4) (more : Checks boot runs t q) :
    Checks boot runs t (Tree.handoff t i j a moves f q) := by
  have out : Checks boot runs t (Tree.fence (.proxy (.sp .shared)) (Tree.arrive t.1 229552 i t.2 0 q)) :=
    fence (plain (by unfold Word; decide) rfl more)
  have cont : Checks boot runs t (Tree.continuePV t j a moves
      (Tree.fence (.proxy (.sp .shared)) (Tree.arrive t.1 229552 i t.2 0 q))) := by
    unfold Tree.continuePV
    split
    · exact rescale out
    · exact out
  unfold Tree.handoff Tree.previousPV
  split
  · exact publishP hw cont
  · exact wait (by unfold Word; omega) (publishP hw cont)

theorem softTiles {last : Nat → Nat → Nat → Tree} (hw : wp t < 4)
    (more : ∀ x y z, Checks boot runs t (last x y z)) :
    Checks boot runs t (Tree.softTiles t r last i j n x y z) := by
  induction n generalizing i j x y z with
  | zero => exact more _ _ _
  | succ n ih =>
    rw [Tree.softTiles]
    exact exchange hw fun _ => peak hw fun _ => center hw fun _ _ _ _ =>
      remember fun _ => handoff hw ih

private theorem stats (more : Checks boot runs t q) : Checks boot runs t (Tree.softStats t r x z q) := by
  unfold Tree.softStats
  exact remember fun _ => param (store (fun _ h => Clean.words h)
    (param (store (fun _ h => Clean.words h) more)))

private theorem reciprocal {next : Bool → Nat → Tree}
    (more : ∀ l a, Checks boot runs t (next l a)) : Checks boot runs t (Tree.softReciprocal t x y next) :=
  param (remember fun _ => vote fun _ => more _ _)

theorem finish {next : Bool → Nat → Tree} (hw : wp t < 4)
    (more : ∀ l a, Checks boot runs t (next l a)) : Checks boot runs t (Tree.softFinish t r i x y z next) := by
  have := Walk.other_ok hw
  refine wait (by unfold Word; decide) (scalar hw (.inr rfl) (bar
    (read4 hw (by omega) fun _ _ => remember fun _ => param ?_)))
  by_cases h : t.2.val < 64
  · rw [ite_eq_left h]
    exact remember fun _ => stats (reciprocal more)
  · rw [ite_eq_right h]
    exact reciprocal more

end Lachesis.SparseAttention.Bank.Checks
#print axioms Lachesis.SparseAttention.Bank.Checks.softTiles
