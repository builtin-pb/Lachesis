import Proofs.Snapshot.Fp8Gemm.Scheduler.Operands
import Proofs.Snapshot.Shared.Slice.Fragment

/-! # Inputs common to both sides of the transfer -/
namespace Lachesis.Gemm.Iterations
open Front Project Flow Scheduler

def limits : Valuation := fun d => if d = 0 then 4 else 2^64

/-- Variables 0 and 1 are fixed by the launch. Register zero is never
live in the loops below, so variable 2 is available for the election. -/
def bindInputs (r t : Nat) (pick : Bool) (reg : Valuation) : Valuation
  | 0 => r
  | 1 => t
  | 2 => pick.toNat
  | d+3 => reg (d+1)

variable {ℓ : KLaunch} {a b c : Nat} {t : Fin ℓ.nctas × Fin ℓ.nthreads}
  (h : Host ℓ program a b c)
local notation "R" => ℓ.clusters.rank (Fin.val (Prod.fst t))
local notation "Eₜ" => Prog.env (ℓ.prog program) t

include h

theorem config : Slice.Layout Eₜ limits := by
  constructor
  · have := h.rank_lt t.1
    change R * PTX.ctaSharedWindow < 2^56
    unfold PTX.ctaSharedWindow
    omega
  · change mapaOf (PTX.vol ℓ.cluster) = mapaOf 4
    rw [h.cluster]
    rfl

theorem bounded (pick : Bool) {reg : Valuation} (hr : ∀ i, reg i < 2^64) :
    Slice.Fixed Eₜ limits (bindInputs R t.2 pick reg) := by
  refine ⟨?_,rfl,rfl⟩
  have small : t.2.val < 256 := t.2.isLt.trans_eq (threads h)
  intro i
  match i with
  | 0 => exact h.rank_lt t.1
  | 1 => exact small.trans (by decide)
  | 2 => change pick.toNat < 2^64; cases pick <;> decide
  | d+3 => exact hr (d+1)
end Lachesis.Gemm.Iterations
