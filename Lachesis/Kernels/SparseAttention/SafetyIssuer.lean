import Kernels.SparseAttention.SafetyMatrix
import Kernels.SparseAttention.SafetyBoxes
import Kernels.SparseAttention.Mma

/-! # The issuing warp's query, score and product loops -/

namespace Lachesis.SparseAttention.Safety.Checks
open Front

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {q : Tree}
    {p c r s i j u e o n : Nat} {xs : List Nat}

private theorem queryCopy (more : Checks k q) :
    Checks k (Tree.queryCopy c s p q) := by
  refine arrive
    (wait (fence (fence (cp (cp
      (commit ?_))))))
  refine arrive
    (wait (fence (fence ?_)))
  exact batch (fun _ _ _ rest => cp rest)
    (commit more)

private theorem query (hr : r < rows k) (more : Checks k q) :
    Checks k (Tree.queryStage k c r s p q) := by
  exact load hr (by decide) (load hr (by decide)
    (batch (fun _ hi _ rest => load hr hi rest) (queryCopy more)))

private theorem keyBlock (more : Checks k q) :
    Checks k (Tree.keyBlock c s e u q) := by
  dsimp only [Tree.keyBlock]
  exact arrive
    (wait (fence (batch (fun _ _ _ rest => qk rest) more)))

private theorem scores (more : Checks k q) : Checks k (Tree.scores c p i j q) := by
  have keys : Checks k (Tree.keys c (i%3) (i/3) q) :=
    keyBlock (keyBlock
      (commit more))
  unfold Tree.scores
  refine wait (fence (wait ?_))
  refine fence (fence (fence (qk (qk
    (commit ?_)))))
  split
  · exact wait keys
  · exact keys

private theorem products (more : Checks k q) :
    Checks k (Tree.products c i j q) := by
  unfold Tree.products
  split
  · exact more
  unfold Tree.valuesTile
  exact wait (fence (fence (batch
    (fun _ hl _ rest => pv (pv rest))
    (commit more))))

private theorem turns (more : Checks k q) :
    Checks k (Tree.turns c p q i j n) := by
  induction n generalizing i j with
  | zero => exact products more
  | succ n ih =>
    rw [Tree.turns]
    exact scores (products (ih (i := i+1) (j := j+1)))

theorem issuer (h : Setup k d) (jobs : Jobs k t.1 xs) : Checks k (Tree.issuer t xs) := by
  refine elect ?_
  split
  swap
  · exact exit
  refine param (param ?_)
  suffices ∀ r xs p I, Jobs k r xs → r < rows k →
      Checks k (Tree.issueRows k t.1 r p I xs) from this _ _ _ _ jobs (h.cta t)
  intro r xs p I js
  induction js generalizing p I with
  | stop =>
    intro hr
    rw [Tree.issueRows,Tree.issueRow]
    exact count hr (query hr (turns (response exit)))
  | next _ ans valid _ ih =>
    intro hr
    rw [Tree.issueRows,Tree.issueRow,ans]
    exact count hr (query hr (turns (response (ih _ _ valid))))

end Lachesis.SparseAttention.Safety.Checks
#print axioms Lachesis.SparseAttention.Safety.Checks.issuer
