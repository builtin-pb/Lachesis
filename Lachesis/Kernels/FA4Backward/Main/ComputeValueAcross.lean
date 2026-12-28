import Kernels.FA4Backward.Main.ExchangePublication
import Kernels.FA4Backward.Main.LoadReadHeld

/-! # The dS data providers needed at each derivative read -/

namespace Lachesis.Backward.Main.Exchange
open Front Setup

variable {S : Launches}

structure Transfers (D : Setup S) (H : History S) (pos : S.Thread → Nat → Nat) : Prop where
  move : ∀ ⦃t i q n j e⦄, Load.DerivativeRead D H pos t i q n j e → j ≠ q →
    ∃ a t' o rd w, Move D H pos t' i o rd w a ∧
      block t' = block t+q ∧ Issuer.other t' = block t+j
  publish : ∀ ⦃t i q n j e⦄, Load.DerivativeRead D H pos t i q n j e →
    ∀ u, Active D u → 4 ≤ warp u ∧ warp u < 12 → block u = block t+q →
      ∃ o, Published D H pos u i o

end Lachesis.Backward.Main.Exchange
