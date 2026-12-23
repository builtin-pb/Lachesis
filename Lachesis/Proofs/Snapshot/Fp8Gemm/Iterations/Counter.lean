import Proofs.Snapshot.Fp8Gemm.Iterations.Source
import Proofs.Snapshot.Shared.Project.Rotation

/-! # The common ordinal for one step of the transfer ring -/
namespace Lachesis.Gemm.Iterations
open Front Project

variable {ℓ : KLaunch} {a b c : Nat}
/-- One inner trip per 128 columns, continuing the ring across assignments. -/
def count (ℓ : KLaunch) := (trips (K ℓ)).mma
def limit (ℓ : KLaunch) := (trips (K ℓ)).first
def extra (ℓ : KLaunch) := (trips (K ℓ)).rest

def sent (m : Nat) := Rotation.lap 8 true m
def ready (m : Nat) := Rotation.lap 8 false m

theorem bounds (h : Host ℓ program a b c) :
    0 < limit ℓ ∧ limit ℓ ≤ 8 ∧ limit ℓ + extra ℓ = count ℓ ∧ count ℓ ≤ 8767034 := by
  obtain ⟨l,u,formula⟩ := h.trip_counts
  simp only [count,limit,extra,formula]
  omega

theorem full_count (h : Host ℓ program a b c) : quotient (K ℓ) = count ℓ := by
  obtain ⟨_,_,exactCount⟩ := h.trip_counts
  rw [count,exactCount]
  have := h.k_limit
  exact quotient_eq (by omega)

theorem positive (h : Host ℓ program a b c) : 0 < count ℓ := by
  have := bounds h
  omega

end Lachesis.Gemm.Iterations
