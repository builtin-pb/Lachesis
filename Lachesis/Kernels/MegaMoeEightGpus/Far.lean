import Kernels.MegaMoeEightGpus.Host

/-! # No buffer lies just below the generic window of shared memory: the contract's clause `clear`, for a kernel -/

namespace Lachesis.MegaMoeEightGpus

def Far (C : Calls) : Prop := ∀ r < 8, ∀ q < 8, C.buffer r q + 2 ^ 33 ≤ 2 ^ 40 ∨ 2 ^ 40 ≤ C.buffer r q

theorem Setup.far {k : Job} {C : Calls} (h : Setup k C) : Far C := let ⟨_, hC, _⟩ := h.all; hC.clear

end Lachesis.MegaMoeEightGpus
