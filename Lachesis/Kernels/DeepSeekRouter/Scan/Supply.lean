import Kernels.DeepSeekRouter.Observe
import Kernels.DeepSeekRouter.Respond
import Kernels.DeepSeekRouter.Cluster.FinalScan

/-! # Inputs needed from the memory proof

Each observed ordinary read of a histogram word has the final count.
For the other arrays it suffices to locate the store that supplied
the read. Its occurrence witnesses all preceding scan steps. -/

namespace Lachesis.Router.Cluster
open Front Exec

variable {g : Gate} {S : Launches} {A B : Launched} {H : History g S A B}

def HistogramReads (H : History g S A B) (V : Values A.ℓ) : Prop :=
  ∀ ⦃t : S.Thread⦄ ⦃i e r p v⦄, t.1.val = 1 →
    H.X.ev e = .own t (t,i) 0 (.acc ⟨Region.hist.word r p,.read .weak .ret v⟩) →
    v = .num (V.hist r p)

structure FromStores (D : Watch H) : Prop where
  vector : ∀ {t : S.Thread} {i c w : Nat} {a : H.E} {v : Val}, t.1.val = 1 →
    H.X.ev a = .own t (t,i) 0 (.acc ⟨Region.scan.word c w,.read .weak .ret v⟩) →
    ∃ u : S.Thread, ∃ hu : u.1.val = 1, rank u = c ∧ warp u = w ∧ lastLane u ∧
      v = .num ((D.view u hu).s.scanned A.ℓ % 2^32) ∧
      ∃ b, H.X.ev b = .own u (u,totalAt u A.ℓ (D.view u hu).d+6) 0
        (.acc ⟨Region.scan.word (rank u) (warp u),.write .weak ((D.view u hu).s.scanned A.ℓ % 2^32)⟩)
  lookup : ∀ {t : S.Thread} {i c p : Nat} {a : H.E} {v : Val}, t.1.val = 1 →
    H.X.ev a = .own t (t,i) 0 (.acc ⟨Region.offsets.word c p,.read .weak .ret v⟩) →
    ∃ u : S.Thread, ∃ hu : u.1.val = 1, rank u = c ∧ tid u = p ∧
      v = .num ((D.view u hu).s.offset u A.ℓ % 2^32) ∧
      ∃ b, H.X.ev b = .own u (u,(D.view u hu).finish.j+7) 0
        (.acc ⟨Region.offsets.word (rank u) (tid u),.write .weak ((D.view u hu).s.offset u A.ℓ % 2^32)⟩)

end Lachesis.Router.Cluster
