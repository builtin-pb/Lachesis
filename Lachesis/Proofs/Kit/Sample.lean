import Proofs.Kit.Host

/-!
# Kernel proofs: a concrete launch a contract admits

A kernel's `contract_sat` shows that its contract admits a concrete launch. `KLaunch.Admits` there is one
decision (`KLaunch.checkAdmits`) over the decode and the launch, for a launch with no tensor map whose allocations lie
below the shared window (so none holds a declared variable's byte, `KDecoded.generic_none`, where every declared
variable outside `.shared` is a parameter): `KLaunch.admits_of_check`. The decision runs once per kernel, by
`native_decide` on the decode of the kernel's text.
-/

namespace Lachesis.Front

/-- What `KLaunch.Admits` asks of a launch with no tensor map whose allocations lie below the shared window, decided:
PTX's shape ranges, the arguments within their parameters, the allocations disjoint, every declared variable outside
`.shared` a parameter, and the entry's launch directives. -/
def KLaunch.checkAdmits (ℓ : KLaunch) (d : KDecoded) : Bool :=
  decide ((ℓ.grid.1 < 2 ^ 31 ∧ ℓ.grid.2.1 ≤ 65535 ∧ ℓ.grid.2.2 ≤ 65535) ∧
    (ℓ.block.1 ≤ 1024 ∧ ℓ.block.2.1 ≤ 1024 ∧ ℓ.block.2.2 ≤ 64) ∧
    ℓ.args.length = d.params.length ∧ (∀ pn ∈ d.params.zip ℓ.args, pn.2 < 256 ^ pn.1.size) ∧
    (∀ A ∈ ℓ.allocs, A.base + A.size ≤ sharedGeneric) ∧
    ℓ.allocs.Pairwise (fun A A' => A.base + A.size ≤ A'.base ∨ A'.base + A'.size ≤ A.base) ∧
    (∀ q ∈ d.V.vars.filter (·.space != .shared), q.space = .param) ∧ ℓ.maps = [] ∧
    (PTX.checkLaunchDirectives d.dirs { grid := ℓ.grid, block := ℓ.block, cluster := ℓ.cluster }).toOption =
      some d.cluster)

/-- **A launch the decision accepts is admitted.** -/
theorem KLaunch.admits_of_check {ℓ : KLaunch} {d : KDecoded} (h : ℓ.checkAdmits d = true) : ℓ.Admits d := by
  obtain ⟨hg, hb, hl, hargs, hlow, hpw, hvars, hmaps, hdirs⟩ := of_decide_eq_true h
  refine ⟨hg, hb, hl, fun p n hpn => hargs (p, n) hpn,
    fun A hA => (hlow A hA).trans (by simp [sharedGeneric]), fun k k' A A' hk hk' hne => ?_,
    fun A hA c t n _ h2 => KDecoded.generic_none rfl hvars (by have := hlow A hA; omega) _ _ _,
    by simp [hmaps], by simp [hmaps], hdirs⟩
  obtain ⟨hk1, rfl⟩ := List.getElem?_eq_some_iff.1 hk
  obtain ⟨hk2, rfl⟩ := List.getElem?_eq_some_iff.1 hk'
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact List.pairwise_iff_getElem.1 hpw k k' hk1 hk2 hlt
  · exact (List.pairwise_iff_getElem.1 hpw k' k hk2 hk1 hlt).symm

end Lachesis.Front
