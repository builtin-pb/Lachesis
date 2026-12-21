import Proofs.FA4Clc.Plan
import Proofs.Kit.Barriers.Access.Physical
import Proofs.Kit.Barriers.Trace.Blocks
import Proofs.FA4.Contract

/-! # The three input transfers use by-value descriptors -/

namespace Lachesis.FA4Clc.Proof

open Front Flow.Barriers

def descriptors (d : KDecoded) :=
  [5,6,7].all fun i => (d.params[i]?).map (·.base) == some (2^18*(i+1))

theorem credited {ℓ : KLaunch} {d : KDecoded} (addresses : descriptors d)
    (maps : ∀ i ∈ [5,6,7,8], ∃ m ∈ FA4.mapAt ℓ d i, FA4.Tile m)
    (win : Nat → Nat → Fin 32) (t : Fin ℓ.nctas × Fin ℓ.nthreads) :
    Credits ((ℓ.prog d).env t) (description.crew.memberAt (ℓ := ℓ) win t).inp := by
  intro src n credit
  change inputBytes src = some n at credit
  unfold inputBytes at credit
  split at credit
  case isFalse => cases credit
  rename_i member
  cases credit
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp member
  obtain ⟨q,hq,eq⟩ := Option.map_eq_some_iff.mp (beq_iff_eq.mp (List.all_eq_true.mp addresses i hi))
  obtain ⟨m,hm,stride,axes,-⟩ := maps i (by simpa using show i ∈ ([5,6,7] ++ [8]) from List.mem_append_left _ hi)
  change FA4.mapAt ℓ d i = some m at hm
  rw [FA4.mapAt,hq,Option.bind_some,eq] at hm
  refine ⟨m,hm,fun x hx => ?_⟩
  change m.axes.head? = some x at hx
  rw [hx,Option.map_some] at stride
  rw [Option.some.inj stride]
  have lengths := congrArg (fun ps : List (Nat × Nat) =>
    ps.map fun z => (z.1 + z.2 - 1) / z.2) axes
  simp only [List.map_map,Function.comp_def] at lengths
  rw [lengths]
  rfl

#print axioms credited
end Lachesis.FA4Clc.Proof
