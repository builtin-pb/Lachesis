import Kernels.SpeculativeTree.ChunkAddress

/-! # Global transfers feeding one chunk grid -/
namespace Lachesis.SpeculativeTree.Chunk
open Front

variable {S : Launches} {n : Nat} {calls : Nat → Batch}

structure Transfers (H : History S programs n calls) : Prop where
  metadata : ∀ {t : S.Thread}, t.1.val%3 = 1 →
    let x := calls (t.1.val/3)
    let b := batch x t
    ∀ {e : H.E} {q k i v}, H.X.ev e = .own t q k (.acc ⟨arrayBytes (S:=S)
      S.launches[t.1].ℓ x t .metadata (8*(3*b+i)) 4,.read .weak .ret v⟩) → i < 2 →
      v = .num (if i = 0 then row x b*x.vocab else (path x b).accepted.length)
  token : ∀ {t : S.Thread}, t.1.val%3 = 1 →
    let x := calls (t.1.val/3)
    let b := batch x t
    ∀ {e : H.E} {q k z v a}, H.X.ev e = .own t q k (.acc ⟨arrayBytes (S:=S)
      S.launches[t.1].ℓ x t a (4*(row x b*x.vocab+z)) 4,.read .weak .ret v⟩) →
      z < x.vocab → (a = .target ∨ a = .draft) → v = .num (Chunk.token x b a z)

end Lachesis.SpeculativeTree.Chunk
