import Kernels.MoeDispatch.Contract
import Kernels.MoeDispatch.Text
import Proofs.Kit.Step

/-! # Identify each launch by call, stage and rank

The same arithmetic works across a prefix in which only some ranks have started
the next call. The order is in the lists of prerequisite and in-flight launches.
-/

namespace Lachesis.Dispatch
open Front

structure Hosted (a : Calls) (S : Launches) : Prop where
  valid : a.Valid
  program : S = a.program programs

namespace Hosted
variable {a : Calls} {S : Launches} (hc : Hosted a S)
include hc

theorem length : S.launches.length = 48 * a.count := by
  rw [hc.program]
  simp only [Calls.program, List.length_flatMap, List.length_map, List.length_range,
    List.map_const', List.sum_replicate_nat, List.length_zipIdx, show programs.length = 6 from rfl]
  omega

theorem at_launch {j s r : Nat} (hj : j < a.count) (hs : s < 6) (hr : r < 8) :
    S.launches[launch j s r]? = some (a.run j r s (programs.getD s prepareText.program)) := by
  rw [hc.program]
  simp only [Calls.program, launch, Nat.add_assoc]
  have here : 8 * s + r < 48 := by omega
  have prog : programs[s]? = some (programs.getD s prepareText.program) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show s < programs.length from hs)]
    rfl
  rw [List.flatMap_def,
    flatten_getElem? (n := 48) (fun z hz => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz
      simp only [List.length_flatMap, List.length_map, List.length_range, List.map_const',
        List.sum_replicate_nat, List.length_zipIdx, show programs.length = 6 from rfl]) here,
    List.getElem?_map, List.getElem?_range hj, Option.map_some, Option.bind_some]
  rw [List.flatMap_def,
    flatten_getElem? (n := 8) (fun z hz => by
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hz
      rw [List.length_map, List.length_range]) hr]
  simp only [List.getElem?_map, List.getElem?_zipIdx, prog, Option.map_some, Option.bind_some,
    Nat.zero_add, List.getElem?_range hr]

variable (κ : Fin S.launches.length)

theorem bound : κ.val / 48 < a.count := by
  have := lt_of_lt_of_eq κ.isLt hc.length
  omega

theorem call :
    S.launches[κ] = a.run (κ.val / 48) (κ.val % 8) (κ.val / 8 % 6)
      (programs.getD (κ.val / 8 % 6) prepareText.program) := by
  have h := hc.at_launch (hc.bound κ) (Nat.mod_lt (κ.val / 8) (by decide : 0 < 6))
    (Nat.mod_lt κ.val (by decide : 0 < 8))
  rw [show launch (κ.val / 48) (κ.val / 8 % 6) (κ.val % 8) = κ.val by unfold launch; omega,
    List.getElem?_eq_getElem κ.isLt] at h
  exact Option.some.inj h

theorem cluster : S.launches[κ].ℓ.cluster = (1,1,1) := by
  rw [hc.call]
  rfl

theorem immediate :
    (S.launches[κ].prereqs.isEmpty && S.launches[κ].inFlight.isEmpty) = true ↔ κ.val < 8 := by
  rw [hc.call]
  simp only [Calls.run, Bool.and_eq_true, List.isEmpty_iff, ← List.length_eq_zero_iff,
    List.length_append, List.length_map, List.length_range, List.length_range']
  by_cases h : κ.val < 8
  · simp [show κ.val / 48 = 0 by omega, show κ.val / 8 = 0 by omega, h]
  split_ifs <;> simp only [List.length_map, List.length_range, List.length_nil] <;> omega

end Hosted
end Lachesis.Dispatch
