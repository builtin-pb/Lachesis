import Kernels.SparseAttention.GuideProducer
import Kernels.SparseAttention.GuideInput

/-! # The issuing warp

Only the election requires a meeting. Every matrix or copy instruction
issues one asynchronous operation with no operand check in the thread. -/

namespace Lachesis.SparseAttention.History.Ready
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {m p c r s i j u e o n : Nat} {q : Tree} {rot acc : Bool}

private theorem cp (more : H.Ready t m p [] q) : H.Ready t m p [] (Tree.cp c s i q) := by
  refine issued rfl ?_ (fun _ _ => trivial) more
  intro x y b eq
  rw [eq]
  exact ⟨_,rfl⟩

private theorem qk (more : H.Ready t m p [] q) : H.Ready t m p [] (Tree.qk c s i q) := by
  refine issued rfl ?_ (fun _ _ => trivial) more
  intro x y b eq
  rw [eq]
  exact ⟨_,rfl⟩

private theorem pv (more : H.Ready t m p [] q) : H.Ready t m p [] (Tree.pv c s u i acc q) := by
  refine issued rfl ?_ (fun _ _ => trivial) more
  intro x y b eq
  rw [eq]
  exact ⟨_,rfl⟩

private theorem commit (more : H.Ready t m p [] q) :
    H.Ready t m p [] (Tree.commit c o e q) := by
  refine issued rfl ?_ (fun _ _ => trivial) more
  intro x y b eq
  rw [eq]
  exact ⟨_,rfl⟩

private theorem queryCopy (more : H.Ready t m p [] q) :
    H.Ready t m p [] (Tree.queryCopy c s p q) := by
  unfold Tree.queryCopy
  refine arrive (wait (fence (fence (cp (cp (commit ?_))))))
  refine arrive (wait (fence (fence ?_)))
  exact batch (fun _ _ _ rest => cp rest) (commit more)

private theorem load (more : H.Ready t m p [] q) :
    H.Ready t m p [] (Tree.qLoad k c r s rot i p q) :=
  record (fun _ => ⟨by simp [tileRec],rfl,rfl⟩) more

private theorem query (more : H.Ready t m p [] q) :
    H.Ready t m p [] (Tree.queryStage k c r s p q) := by
  unfold Tree.queryStage
  exact load (load (batch (fun _ _ _ rest => load rest) (queryCopy more)))

private theorem keyBlock (more : H.Ready t m p [] q) :
    H.Ready t m p [] (Tree.keyBlock c s e u q) := by
  dsimp only [Tree.keyBlock]
  exact arrive (wait (fence (batch (fun _ _ _ rest => qk rest) more)))

private theorem scores (more : H.Ready t m p [] q) :
    H.Ready t m p [] (Tree.scores c p i j q) := by
  unfold Tree.scores Tree.keys
  refine wait (fence (wait (fence (fence (fence (qk (qk (commit ?_))))))))
  split
  · exact wait (keyBlock (keyBlock (commit more)))
  · exact keyBlock (keyBlock (commit more))

private theorem products (more : H.Ready t m p [] q) :
    H.Ready t m p [] (Tree.products c i j q) := by
  unfold Tree.products
  split
  · exact more
  unfold Tree.valuesTile
  exact wait (fence (fence (batch (fun _ _ _ rest => pv (pv rest)) (commit more))))

private theorem turns (more : H.Ready t m p [] q) :
    H.Ready t m p [] (Tree.turns c p q i j n) := by
  induction n generalizing i j with
  | zero => exact products more
  | succ n ih =>
    rw [Tree.turns]
    exact scores (products (ih (i := i+1) (j := j+1)))

theorem issuer :
    H.Ready t m 0 [.fixed 2430 0] (Tree.issuer t (tasks k H.runs t.1)) := by
  unfold Tree.issuer
  refine elect ?_
  split
  swap
  · exact exit
  refine param (param ?_)
  refine route (Tree.issueRows k t.1) (fun _ => []) 0 rfl (fun _ _ _ => rfl) ?_
  intro r p I raw xs m hr task cont
  rw [Tree.issueRows,Tree.issueRow]
  exact length H.started hr (query (turns (reply H.started task cont)))

end Lachesis.SparseAttention.History.Ready
