import Kernels.TopkMask.Range
import Proofs.Kit.Rename

/-! # The bytes that the mask reaches

K34–41 load parameters. K113 reads a limit in allocation 1. The vector
passes read allocation 2 and write allocation 3. The three blocks
exchange counts through allocation 0. All these are per-launch names
when stepping a thread. The program maps allocation 0 to memory 0
and each other allocation to memory private to that call. -/

namespace Lachesis.TopkMask
open Front

variable {S : Launches} {κ : Fin S.launches.length} {state : Nat}

/-- The prepended wait of a subsequent launch changes the entry PC
and leaves location lookup alone. -/
theorem launch_locate (t : Fin S.launches[κ].ℓ.nctas × Fin S.launches[κ].ℓ.nthreads) (w : Win) (al n : Nat) :
    (S.prog.env ⟨κ, t⟩).locate w al n =
      (S.launches[κ].ℓ.locate S.launches[κ].d t.1 t.2 w al n).map fun l => (some κ.val, l) := by
  simp only [Launches.prog]
  split <;> rfl

/-- Aligned base and successful byte lookups determine the entire
footprint, one list per element. -/
theorem elements {L : Type} {env : Env Reg L} {sp : Win} {p k m : Nat}
    {f : Nat → L}
    (head : env.locate sp (k * m) p = some (f 0))
    (byte : ∀ j < k * m, env.locate sp 1 (p + j) = some (f j)) :
    env.elems sp k m p = some ((List.range m).map fun i =>
      (List.range k).map fun j => f (i * k + j)) := by
  simp only [Env.elems, head, Option.isSome_some, guard, ↓reduceIte, Option.bind_eq_bind,
    Option.pure_def, Option.bind_some]
  refine mapM_some fun i hi => mapM_some fun j hj => ?_
  rw [Nat.add_assoc]
  apply byte
  have h := Nat.mul_le_mul_right k (List.mem_range.mp hi)
  rw [Nat.succ_mul, Nat.mul_comm m] at h
  have := List.mem_range.mp hj
  omega

/-! ## Global allocations -/

/-- Two launches share just the cached state, even at identical numeric addresses. -/
theorem memory_eq {i j a b : Nat} (ha : a < 4) (hb : b < 4) :
    memory i a = memory j b ↔ a = b ∧ (a = 0 ∨ i = j) := by
  unfold memory
  split_ifs <;> omega

theorem Call.byte {Th' Cta : Type} [Inhabited Cta] (h : Call state κ.val S.launches[κ])
    (i b : Nat) :
    (ids Th' Cta (Nat × Nat) (Option Nat × Loc) S.host).byte (some κ.val, .heap i b) =
      (none, .heap (memory κ.val i) b) := by
  simp [Ids.byte, Launches.host]
  exact congrFun h.ordinary.2 i

theorem global_address {i p n : Nat}
    (hs : S.launches[κ].ℓ.allocs[i]?.map (fun a => (a.base, a.size)) = some (p, n))
    (b : Nat) (fp : List (Option Nat × Loc)) :
    S.host.address ((some κ.val, .heap i b) :: fp) = some p := by
  obtain ⟨A, hA, e⟩ := Option.map_eq_some_iff.mp hs
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj e
  have ha : S.launches[κ.val].ℓ.allocs[i]? = some A := hA
  simp [HostProgram.address, Launches.host, ha]

theorem Call.slots {j : Nat} {l : Launched} (h : Call state j l) :
    let slot := fun i : Nat => l.ℓ.allocs[i]?.map fun a => (a.base, a.size)
    slot 0 = some (state, 2 ^ 20) ∧
    slot 1 = some (l.ℓ.arg 2, 4 * rows l.ℓ) ∧
    slot 2 = some (l.ℓ.arg 0, 4 * rows l.ℓ * vocab l.ℓ) ∧
    slot 3 = some (l.ℓ.arg 1, 4 * rows l.ℓ * vocab l.ℓ) := by
  dsimp only
  simp only [← List.getElem?_map, h.buffers]
  exact ⟨rfl, rfl, rfl, rfl⟩

end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.Call.byte
