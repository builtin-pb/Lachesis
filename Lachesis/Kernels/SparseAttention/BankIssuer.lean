import Kernels.SparseAttention.BankMatrix
import Kernels.SparseAttention.Mma

/-! # The issuing warp's query, score and product loops -/

namespace Lachesis.SparseAttention.Bank.Checks
open Front

variable {boot : Prop} {k : KLaunch} {runs : Thread k → List Rec} {t : Thread k} {q : Tree}
    {p c r s i j u e o n : Nat} {xs : List Nat}

private theorem queryCopy (hs : s < 3) (more : Checks boot runs t q) :
    Checks boot runs t (Tree.queryCopy t.1 s p q) := by
  refine arrive (by unfold Word; decide) rfl (fun _ => rfl)
    (wait (by unfold Word; decide) (fence (fence (cp hs (by decide) (cp hs (by decide)
      (commit (by unfold Word; decide) (by decide) ?_))))))
  refine arrive (by unfold Word; decide) rfl (fun _ => rfl)
    (wait (by unfold Word; decide) (fence (fence ?_)))
  exact batch (fun _ _ _ rest => cp hs (by omega) rest)
    (commit (by unfold Word; decide) (by decide) more)

private theorem query (hs : s < 3) (more : Checks boot runs t q) :
    Checks boot runs t (Tree.queryStage k t.1 r s p q) := by
  exact load hs (by decide) (load hs (by decide)
    (batch (fun _ hi _ rest => load hs hi rest) (queryCopy hs more)))

private theorem keyBlock (hs : s < 3) (hu : u < 2) (more : Checks boot runs t q) :
    Checks boot runs t (Tree.keyBlock t.1 s e u q) := by
  dsimp only [Tree.keyBlock]
  exact arrive (by unfold Word; omega) (by unfold pledge; split_ifs <;> omega) (fun _ => rfl)
    (wait (by unfold Word; omega) (fence (batch (fun _ _ _ rest => qk hs (by omega) rest) more)))

private theorem scores (more : Checks boot runs t q) : Checks boot runs t (Tree.scores t.1 p i j q) := by
  have keys : Checks boot runs t (Tree.keys t.1 (i%3) (i/3) q) :=
    keyBlock (by omega) (by decide) (keyBlock (by omega) (by decide)
      (commit (by unfold Word; omega) (by omega) more))
  unfold Tree.scores
  refine wait (by unfold Word; decide) (fence (wait (by unfold Word; decide) ?_))
  refine fence (fence (fence (qk (by decide) (by decide) (qk (by decide) (by decide)
    (commit (by unfold Word; decide) (by decide) ?_)))))
  split
  · exact wait (by unfold Word; decide) keys
  · exact keys

private theorem products (more : Checks boot runs t q) :
    Checks boot runs t (Tree.products t.1 i j q) := by
  unfold Tree.products
  split
  · exact more
  unfold Tree.valuesTile
  exact wait (by unfold Word; decide) (fence (fence (batch
    (fun _ hl _ rest => pv (by omega) (by decide) hl (pv (by omega) (by decide) hl rest))
    (commit (by unfold Word; omega) (by omega) more))))

private theorem turns (more : Checks boot runs t q) :
    Checks boot runs t (Tree.turns t.1 p q i j n) := by
  induction n generalizing i j with
  | zero => exact products more
  | succ n ih =>
    rw [Tree.turns]
    exact scores (products (ih (i := i+1) (j := j+1)))

theorem issuer : Checks boot runs t (Tree.issuer t xs) := by
  refine elect ?_
  split
  swap
  · exact exit
  refine param (param ?_)
  suffices ∀ r p I, Checks boot runs t (Tree.issueRows k t.1 r p I xs) from this _ _ _
  induction xs with
  | nil => exact fun _ _ _ => exit
  | cons x xs ih =>
    intro r p I
    rw [Tree.issueRows,Tree.issueRow]
    exact nc (query (by omega) (turns (response (ih _ _ _))))

end Lachesis.SparseAttention.Bank.Checks
#print axioms Lachesis.SparseAttention.Bank.Checks.issuer
