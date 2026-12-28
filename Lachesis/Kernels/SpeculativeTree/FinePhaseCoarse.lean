import Kernels.SpeculativeTree.FinePhaseFront

/-! # Replies in the copy and first two barriers -/

namespace Lachesis.SpeculativeTree.CoarseStage
open Front
open FinalShared (dynName planeName read)

variable {S : Launches}

def copiedValue (x : Batch) (b : Nat) (name : String) (o : Nat) : Option Nat :=
  if name = planeName 0 then some (plane x b 0 (o/4))
  else if name = planeName 1 then some (plane x b 1 (o/4))
  else if name = planeName 2 then some (plane x b 2 (o/4))
  else none

def source (x : Batch) (b : Nat) (a : Tensor) (i : Nat) :=
  match a with
  | .metadata =>
    if i%3 = 0 then Chunk.row x b * x.vocab
    else if i%3 = 1 then (Chunk.path x b).accepted.length
    else Chunk.row x b
  | .sums => chunkSum (Chunk.weights x b) (i%x.chunks)
  | .valid => chunkMax (Chunk.weights x b) (i%x.chunks)
  | .finalCoin => x.coin b x.nodes
  | _ => 0

def allow (x : Batch) (t : S.Thread) (r : Record) :=
  match r.own with
  | [[.acc ⟨(_, .heap m o) :: _, .read .weak .ret v⟩]] =>
    ∀ a i, i < x.length a → arrayLoc S.launches[t.1].ℓ x a (a.width*i) = Loc.heap m o →
      v = Val.num (source x t.2.1.val a i)
  | _ => Fine.scalarAllow (copiedValue x t.2.1.val) r

end Lachesis.SpeculativeTree.CoarseStage
