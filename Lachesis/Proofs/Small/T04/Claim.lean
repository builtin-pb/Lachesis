import Proofs.Small.T04.Dyn

/-!
# t04's claim

The kernel's claim (`KernelClaim`) over the launches `Theorem.lean` covers: one-dimensional, with at least `4·B` bytes
of dynamic shared memory and the buffers `Buffers` states. What thread 0 stores is `stores_tree` (`Theorem.lean`). The
launch the contract is shown to admit is `Dyn.lean`'s, one CTA of 8 threads at 32 bytes.
-/

namespace Lachesis.T04

open Lachesis.Front

/-- A 1-D launch with room for a word per thread in dynamic shared memory and its buffers in place. -/
def Contract (ℓ : KLaunch) (d : KDecoded) : Prop :=
  ∃ G B D args allocs, ℓ = KLaunch.line G B D args allocs ∧ ℓ.Admits d ∧ 4 * B ≤ D ∧ Buffers G B args allocs

/-- **The kernel's claim** (`KernelClaim`): the PTX decodes, the contract admits a launch (`T04Dyn.launch 32`), and
every launch it admits is safe and has a complete admitted execution. -/
theorem claim : KernelClaim text Contract := by
  cases hd : decodeKernelText text with
  | error => have h := decoded; simp [checkText, hd] at h
  | ok d =>
    refine ⟨d, hd, KDecoded.unfused_of (by native_decide) hd, ⟨_, 1, 8, 32, _, _, rfl, T04Dyn.admits hd 32, by norm_num, T04Dyn.buffers⟩, ?_⟩
    rintro _ ⟨G, B, D, args, allocs, rfl, hℓ, hdyn, hb⟩
    have hs := safe hd hℓ hdyn hb
    exact ⟨hs, Realizable.of_safe hd hs decoded rfl⟩

#print axioms claim

end Lachesis.T04
