import Kernels.SparseAttention.BankFenceRule

namespace Lachesis.SparseAttention.Memory.Fences.Checks
open Front

variable {k : KLaunch} {t : Thread k} {q : Tree} {p c r s i j u e n : Nat} {xs : List Nat}

private theorem queryCopy (more : Checks q) : Checks (Tree.queryCopy c s p q) := by
  unfold Tree.queryCopy
  refine plain rfl (.step (by intro h; cases h) (fun _ _ => .fence .nil) fun _ _ => ?_)
  iterate 6 refine plain rfl ?_
  refine .step (by intro h; cases h) (fun _ _ => .fence .nil) fun _ _ => ?_
  refine plain rfl (plain rfl ?_)
  exact batch (fun _ _ _ h => plain rfl h) (plain rfl more)

private theorem query (more : Checks q) : Checks (Tree.queryStage k c r s p q) := by
  exact plain rfl (plain rfl (batch (fun _ _ _ h => plain rfl h) (queryCopy more)))

private theorem keyBlock (hs : s < 3) (hu : u < 2) (more : Checks q) :
    Checks (Tree.keyBlock c s e u q) := by
  dsimp only [Tree.keyBlock]
  refine plain ?_ (plain ?_ (plain rfl (batch (fun _ _ _ h => plain rfl h) more)))
  · simp [Tree.arrive,Tree.record,need,report];omega
  simp only [Tree.wait,need,report]
  split_ifs <;> first | rfl | omega

private theorem scores (more : Checks q) : Checks (Tree.scores c p i j q) := by
  have keys : Checks (Tree.keys c (i%3) (i/3) q) :=
    keyBlock (by omega) (by decide) (keyBlock (by omega) (by decide) (plain (by simp [Tree.commit,need,report];omega) more))
  unfold Tree.scores
  refine plain rfl (plain rfl (.step (by intro h; cases h) (fun _ _ => .fence (.fence (.fence .nil))) fun _ _ => ?_))
  iterate 6 refine plain rfl ?_
  split
  · exact plain rfl keys
  · exact keys


private theorem products (more : Checks q) : Checks (Tree.products c i j q) := by
  unfold Tree.products
  split
  · exact more
  unfold Tree.valuesTile
  exact .step (by intro h; cases h) (fun _ _ => .fence .nil) fun _ _ =>
    plain rfl (plain rfl (batch (fun _ _ _ h => plain rfl (plain rfl h)) (plain (by simp [Tree.commit,need,report];omega) more)))

private theorem turns (more : Checks q) : Checks (Tree.turns c p q i j n) := by
  induction n generalizing i j with
  | zero => exact products more
  | succ n ih =>
    rw [Tree.turns]
    exact scores (products (ih (i := i+1) (j := j+1)))

theorem issuer : Checks (Tree.issuer t xs) := by
  refine plain rfl ?_
  split
  swap
  · exact exit
  refine plain rfl (plain rfl ?_)
  suffices ∀ r p i, Checks (Tree.issueRows k t.1 r p i xs) from this _ _ _
  induction xs with
  | nil => exact fun _ _ _ => exit
  | cons x xs ih =>
    intro r p i
    rw [Tree.issueRows,Tree.issueRow]
    exact plain rfl (query (turns (response (ih _ _ _))))

end Lachesis.SparseAttention.Memory.Fences.Checks

