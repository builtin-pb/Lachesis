import Front.Litmus
import Proofs.Kit.Host

/-!
# Kernel proofs: a concrete launch a contract admits

A kernel's `contract_sat` shows that its contract admits a concrete launch. `KLaunch.Admits` there is one
decision (`KLaunch.checkAdmits`) over the decode and the launch, for a launch with no tensor map whose allocations lie
below the shared window (so none holds a declared variable's byte, `KDecoded.generic_none`, where every declared
variable outside `.shared` is a parameter): `KLaunch.admits_of_check`. The decision runs once per kernel, by
`native_decide` on the decode of the kernel's text. The litmus launch's reading of a descriptor (`mapOfBits`) reads
every edit that gives a map, of a map it reads (`mapOfBits_set`), so a host can hold any map whose fields fit their widths.
-/

namespace Lachesis.Front

/-- What `KLaunch.Admits` asks of a launch with no tensor map whose allocations lie below the shared window, decided:
PTX's shape ranges, the arguments within their parameters, the allocations disjoint, every declared variable outside
`.shared` a parameter, and the entry's launch directives and pairing at the launch's cluster. -/
def KLaunch.checkAdmits (ℓ : KLaunch) (d : KDecoded) : Bool :=
  decide ((ℓ.grid.1 < 2 ^ 31 ∧ ℓ.grid.2.1 ≤ 65535 ∧ ℓ.grid.2.2 ≤ 65535) ∧
    (ℓ.block.1 ≤ 1024 ∧ ℓ.block.2.1 ≤ 1024 ∧ ℓ.block.2.2 ≤ 64) ∧
    ℓ.args.length = d.params.length ∧ (∀ pn ∈ d.params.zip ℓ.args, pn.2 < 256 ^ pn.1.size) ∧
    (∀ A ∈ ℓ.allocs, A.base + A.size ≤ sharedGeneric) ∧
    ℓ.allocs.Pairwise (fun A A' => A.base + A.size ≤ A'.base ∨ A'.base + A'.size ≤ A.base) ∧
    (∀ q ∈ d.V.vars.filter (·.space != .shared), q.space = .param) ∧ ℓ.maps = [] ∧
    PTX.Launchable d.dirs d.peers ℓ.grid ℓ.block ℓ.cluster)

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

/-- **The litmus launch's reading reads every edit that gives a map, of a map it reads** (`mapOfBits`): the edit's bits are the map's
with the field's replaced by the value cut to its width. -/
theorem mapOfBits_set {n : Nat} {m m' : Tmap} {f : MapField} {v : Nat} (h : mapOfBits n = some m)
    (hs : m.set f v = some m') : ∃ y < 2 ^ 1024, mapOfBits y = some m' := by
  have hB : ∀ lo w v, lo + w ≤ 1024 → ∃ y < 2 ^ 1024, ∀ k w', k + w' ≤ 1024 →
      (k + w' ≤ lo ∨ lo + w ≤ k ∨ (k = lo ∧ w' = w)) →
        bits y k w' = if k = lo ∧ w' = w then v % 2 ^ w else bits n k w' := by
    intro lo w v hw
    refine ⟨n % 2 ^ 1024 ^^^ ((bits (n % 2 ^ 1024) lo w ^^^ v % 2 ^ w) <<< lo),
      Nat.lt_pow_two_of_testBit _ fun i hi => ?_, fun k w' hk hd => Nat.eq_of_testBit_eq fun j => ?_⟩ <;>
      simp only [bits, Nat.testBit_mod_two_pow, Nat.testBit_div_two_pow, Nat.testBit_xor, Nat.testBit_shiftLeft]
    · simp [show ¬ i < 1024 by omega, show ¬ i - lo < w by omega]
    · rcases hd with hd | hd | ⟨rfl, rfl⟩ <;> split_ifs with he <;> (try simp at he) <;> by_cases hj : j < w' <;>
        simp (disch := omega) [hj, Nat.testBit_div_two_pow, decide_eq_true, decide_eq_false, Nat.sub_add_cancel] <;>
        omega
  have hq : ∀ k, v % 4294967296 / k % 4294967296 = v % 4294967296 / k := fun k =>
    Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt (Nat.mod_lt _ (by decide)))
  obtain rfl : (match (generalizing := false) f with
      | .address => { m with base := v % 2 ^ 64 }
      | .dim i => { m with axes := m.axes.modify i fun a =>
          { a with size := v % 2 ^ 32 / if i = 0 then m.pack else 1 } }
      | .stride i => { m with axes := m.axes.modify (i + 1) fun a => { a with stride := v % 2 ^ 64 } } : Tmap) = m' := by
    cases f <;> simp only [Tmap.set, Option.some.injEq, Option.ite_none_right_eq_some] at hs
    exacts [hs, hs.2, hs]
  unfold mapOfBits at h
  by_cases hr : 1 ≤ bits n 64 4 ∧ bits n 64 4 ≤ 5
  · simp only [hr, guard] at h
    cases h
    rcases f with _ | i | i <;> [
      obtain ⟨y, hy, e⟩ := hB 0 64 v (by omega);
      (by_cases hi : i < bits n 64 4 <;>
        [obtain ⟨y, hy, e⟩ := hB (88 + 96 * i) 32 (v % 2 ^ 32 / if i = 0 then bits n 1017 7 else 1) (by omega);
          obtain ⟨y, hy, e⟩ := hB 1024 0 v (by omega)]);
      (by_cases hi : i + 1 < bits n 64 4 <;>
        [obtain ⟨y, hy, e⟩ := hB (120 + 96 * (i + 1)) 64 v (by omega); obtain ⟨y, hy, e⟩ := hB 1024 0 v (by omega)])] <;>
    refine ⟨y, hy, ?_⟩ <;>
    simp (disch := omega) [mapOfBits, e, hr, guard, Tmap.set, ite_eq_right] <;>
    first
    | intro j h1; simp (disch := omega) [e]
    | refine List.ext_getElem (by simp) fun j h1 _ => ?_
      simp only [List.length_map, List.length_range] at h1
      simp (disch := omega) [List.getElem_modify, e, hq]
      all_goals split_ifs <;> simp only [Axis.mk.injEq] <;> omega
  · simp [hr, guard] at h

end Lachesis.Front
