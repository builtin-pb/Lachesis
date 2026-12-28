import Kernels.SpeculativeTree.FinePhaseCoarse

/-! # Global words supplying a thread of the final grid -/

namespace Lachesis.SpeculativeTree.Fine
open Front
open CoarseStage (source slot)
variable {S : Launches} {n : Nat} {calls : Nat → Batch}

structure Transfers (H : History S programs n calls) : Prop where
  metadata : ∀ {t : S.Thread}, t.1.val%3 = 2 →
    let x := calls (t.1.val/3)
    let b := t.2.1.val
    ∀ {e : H.E} {q k i v}, H.X.ev e = .own t q k (.acc ⟨arrayBytes (S:=S)
      S.launches[t.1].ℓ x t .metadata (8*(3*b+i)) (if i = 1 then 4 else 8),.read .weak .ret v⟩) →
      i < 3 → v = .num (source x b .metadata (3*b+i))
  coin : ∀ {t : S.Thread}, t.1.val%3 = 2 →
    let x := calls (t.1.val/3)
    let b := t.2.1.val
    ∀ {e : H.E} {q k v}, H.X.ev e = .own t q k (.acc ⟨arrayBytes (S:=S)
      S.launches[t.1].ℓ x t .finalCoin (4*b) 4,.read .weak .ret v⟩) →
      v = .num (x.coin b x.nodes)
  plane : ∀ {t : S.Thread}, t.1.val%3 = 2 →
    let x := calls (t.1.val/3)
    let b := t.2.1.val
    let u := t.2.2.val
    ∀ {e : H.E} {q k s v}, H.X.ev e = .own t q k (.acc ⟨arrayBytes (S:=S)
      S.launches[t.1].ℓ x t (if s < 2 then .sums else .valid) (4*(slot x b s u)) 4,
      .read .weak .ret v⟩) → u < x.chunks → s < 3 → v = .num (CoarseStage.plane x b s u)
  token : ∀ {t : S.Thread}, t.1.val%3 = 2 →
    let x := calls (t.1.val/3)
    let b := t.2.1.val
    ∀ {e : H.E} {q k z v a}, H.X.ev e = .own t q k (.acc ⟨arrayBytes (S:=S)
      S.launches[t.1].ℓ x t a (4*(Chunk.row x b*x.vocab+z)) 4,.read .weak .ret v⟩) →
      z < x.vocab → (a = .target ∨ a = .draft) → v = .num (Chunk.token x b a z)

end Lachesis.SpeculativeTree.Fine
