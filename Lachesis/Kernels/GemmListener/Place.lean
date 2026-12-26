import Kernels.GemmListener.Laws
import Proofs.Kit.ByLocation

/-! # What is to be shown of a place in memory

As the library's `Exec.Protected`, but for two things that are shown for all places at once: the accesses that one unit makes (`no_self`), and that no block is reached after its end (`lifetime`).
-/

namespace Lachesis.GemmListener
open Front

structure Held {I : Ids} [I.One] {E : Type} (G : Exec I E) (l : I.Loc) (done : Prop) : Prop where
  order : ∀ {a b}, a ≠ b → G.Writes a → G.IsMemOp b → ¬G.IsInit a → ¬G.IsInit b → G.In a l → G.In b l → ¬G.SameUnit a b → G.AtomicWith a b ∨ G.Cause a b ∨ G.Cause b a ∨ G.SameWrite a b
  feed : G.FedAt l
  defined : G.Fed → ∀ {e}, ¬G.IsInit e → G.IsMemOp e → G.In e l → ∀ op ∈ G.acc? e, op.2.defined
  overwrite : ∀ {a b}, G.co a b → (∀ x, G.co a x → ¬G.co x b) → (G.wv a).obj → G.WriteOnly b → ¬G.IsInit b → G.In a l → G.In b l → False
  nonlocal : G.Fed → ∀ {e}, ¬G.IsInit e → G.IsMemOp e → G.In e l → G.strong e → G.space l ≠ .local
  owed : G.Fed → done → ∀ {a}, G.Writes a → ¬G.IsInit a → G.In a l → (∀ b, ¬G.co a b) → (G.wv a).owed = false

end Lachesis.GemmListener
