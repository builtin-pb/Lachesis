import Proofs.Kit.Kit

/-!
# Kernel proofs: a concrete launch's contract

What showing that a contract admits a concrete launch (`KLaunch.Admits`) needs past deciding numbers, for a kernel whose
decode declares no `.global` variable, whatever its other variables (`KDecoded.Is` asks more: no `.local` variable and
parameters aligned to their size):
* `KDecoded.locateIn_low`: a generic address below the shared window (`sharedGeneric`) names no declared variable's byte,
  at any dynamic shared size, so an allocation there holds none (`Admits`'s allocation clause);
* `KDecoded.locateIn_high`: the same above every window, where a driver's own addresses are (`0x7fe93d200000`, T1550);
* `KLaunch.init_ne_leftover`: a byte an address names in an allocation whose every byte starts as a number does not start
  leftover.
-/

namespace Lachesis.Front

/-- **A generic address below the shared window names no declared variable's byte** in a decode declaring no `.global`
variable, at any dynamic shared size. -/
theorem KDecoded.locateIn_low {d : KDecoded} (hg : (d.V.vars.filter (·.space == .global)).isEmpty = true) {n : Nat}
    (hn : n < sharedGeneric) (dyn c t al : Nat) {K : Clusters} : (d.vars dyn).locateIn K c t .generic al n = none := by
  have h1 : ¬(sharedGeneric ≤ n ∧ n - sharedGeneric < PTX.vol K.shape * PTX.ctaSharedWindow) := fun h => by omega
  have h2 : ¬(localGeneric ≤ n ∧ n - localGeneric < slotSpace) := fun h => by
    have : sharedGeneric < localGeneric := by decide
    omega
  simp only [Vars.locateIn_generic, h1, h2, ↓reduceIte, d.vars_locate dyn (sp := .global) (by decide)]
  unfold Vars.locate
  rw [List.isEmpty_iff.1 hg]
  rfl

/-- **So does one above every window**, for clusters whose shared windows end below it. -/
theorem KDecoded.locateIn_high {d : KDecoded} (hg : (d.V.vars.filter (·.space == .global)).isEmpty = true) {K : Clusters}
    (hK : sharedGeneric + PTX.vol K.shape * PTX.ctaSharedWindow ≤ localGeneric) {n : Nat} (hn : localGeneric + slotSpace ≤ n)
    (dyn c t al : Nat) : (d.vars dyn).locateIn K c t .generic al n = none := by
  have h1 : ¬(sharedGeneric ≤ n ∧ n - sharedGeneric < PTX.vol K.shape * PTX.ctaSharedWindow) := fun h => by omega
  have h2 : ¬(localGeneric ≤ n ∧ n - localGeneric < slotSpace) := fun h => by omega
  simp only [Vars.locateIn_generic, h1, h2, ↓reduceIte, d.vars_locate dyn (sp := .global) (by decide)]
  unfold Vars.locate
  rw [List.isEmpty_iff.1 hg]
  rfl

/-- **A byte of an allocation whose bytes all start as numbers does not start leftover.** -/
theorem KLaunch.init_ne_leftover {ℓ : KLaunch} (d : KDecoded) (hi : ∀ A ∈ ℓ.allocs, ∀ b, (A.init b).isSome)
    {al g : Nat} {l : Loc} (h : ℓ.allocLoc al g = some l) : ℓ.init d l ≠ .leftover := by
  obtain ⟨k, A, hA, -, -, rfl⟩ := allocLoc_byte h
  exact init_alloc hA (hi A (List.mem_of_getElem? hA) _)

end Lachesis.Front
