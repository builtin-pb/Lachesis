import Proofs.Small.BarHandoff.Twins

/-!
# The `bar.sync` hand-off's claim

The kernel's claim (`KernelClaim`) over the launches `Theorem.lean` covers: one CTA with a 1-D block that the contract
admits, whose pointer names a 4-byte-aligned word inside an allocation. What the hand-off delivers is `handoff`
(`Theorem.lean`). The launch the contract is shown to admit is `Twins.lean`'s, one CTA of 33 threads with the word `A0`.
-/

namespace Lachesis.BarHandoff

open Lachesis.Front

/-- A one-CTA 1-D launch whose pointer names a 4-byte-aligned word inside an allocation. -/
def Contract (ℓ : KLaunch) (d : KDecoded) : Prop :=
  ∃ (B p : Nat) (allocs : List Alloc) (a off : Nat) (A' : Alloc), ℓ = launch B p allocs ∧ ℓ.Admits d ∧
    allocs[a]? = some A' ∧ p = A'.base + off ∧ off + 4 ≤ A'.size ∧ p % 4 = 0

/-- **The kernel's claim** (`KernelClaim`): the PTX decodes, the contract admits a launch (`BarHandoffTwins.toy_admits`:
33 threads, the word `A0`), and every launch it admits is safe and has a complete admitted execution. -/
theorem claim : KernelClaim text Contract := by
  cases hd : decodeKernelText text with
  | error => have h := decoded; simp [checkText, hd] at h
  | ok d =>
    refine ⟨d, hd, KDecoded.unfused_of (by native_decide) hd, ⟨_, 33, 4096, [BarHandoffTwins.A0], 0, 0, _, rfl, BarHandoffTwins.toy_admits hd, rfl, rfl,
      by decide, rfl⟩, ?_⟩
    rintro _ ⟨B, p, allocs, a, off, A', rfl, hℓ, hA, hp, ho, hal⟩
    have hs := safe hd hℓ hA hp ho hal
    exact ⟨hs, Realizable.of_safe hd hs decoded rfl⟩

#print axioms claim

end Lachesis.BarHandoff
