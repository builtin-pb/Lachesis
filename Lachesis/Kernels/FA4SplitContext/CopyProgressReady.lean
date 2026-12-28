import Kernels.FA4SplitContext.CopyPayment
import Kernels.FA4SplitContext.MatrixProgressSupply

/-! # When the producer can enter the next ring slot
The final four probes drain empty slots and have no following payment. -/
namespace Lachesis.FA4SplitContext.Tile.Loader.Progress
open Front Flow Exec
open Corr.Fix (Block)
open Matrix (Reader)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {B : Block c}

def Paid (R : Runner H B t) (j : Nat) :=
  ∀ d≤Index.parts j, ∃ e, R.Payment j d e

def Ready (σ : Stall c S p f a) (R : Runner σ.H B t) (M : Reader σ.H B u) :=
  ∀ ⦃k⦄, k<2*Soft.size B+4 → (∀ j<k, j<2*Soft.size B → Paid R j) →
    (4≤k → ∃ e, M.Gave (k-4) e) → (¬∃ e, R.Payment k 0 e) →
    ∀ ⦃v : S.Thread⦄, v.1.val=1 → v.2.1.val=t.2.1.val → v.2.2.val/32=14 →
    ∀ ⦃sel : Bool⦄ ⦃i b⦄, (sel=true → k<2*Soft.size B) → σ.Waiting v b →
      Soft.Testing σ v b i (shared v.2.1.val (if sel then fullOff k else emptyOff k) 8)
        (Phase.odd .parity (producer k)) → False

end Lachesis.FA4SplitContext.Tile.Loader.Progress
