import Kernels.SpeculativeTree.FinalShared

/-! # Shared writes reachable before another CTA barrier, even on arbitrary replies -/

namespace Lachesis.SpeculativeTree.History
open FinalShared

def Possible (pc u : Nat) (name : String) (o : Nat) : Prop :=
  (pc = 145 ∧ ((name = dynName ∧ 2048 ≤ o ∧ o < 2056) ∨
    (∃ s < 3, name = scalarName s ∧ o < 4))) ∨
  (pc = 291 ∧ name = dynName ∧ 32 ≤ o ∧ o < 160) ∨
  (pc = 389 ∧ name = dynName ∧ 2060 ≤ o ∧ o < 2064) ∨
  (pc = 434 ∧ name = dynName ∧ o < 160) ∨
  (pc = 495 ∧ name = dynName ∧ 4*u ≤ o ∧ o < 4*u+4) ∨
  (pc = 549 ∧ name = dynName ∧ 1024 ≤ o ∧ o < 2048) ∨
  (pc = 581 ∧ name = dynName ∧ 2048 ≤ o ∧ o < 2052) ∨
  (pc = 594 ∧ name = dynName ∧ 32 ≤ o ∧ o < 160) ∨
  (pc = 615 ∧ name = dynName ∧ 2052 ≤ o ∧ o < 2056)

end Lachesis.SpeculativeTree.History
