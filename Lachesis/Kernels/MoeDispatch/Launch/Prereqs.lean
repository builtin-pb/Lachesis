import Kernels.MoeDispatch.Launch.Host

/-! # Exactly which local grids must finish

All six grids of the preceding call are prerequisites. In the current call D
may overlap P, and E, T and C may overlap each other. The other earlier grids
are ordinary prerequisites.
-/

namespace Lachesis.Dispatch.Hosted
open Front

variable {S : Launches} {C : Calls} (hc : Hosted C S) (κ : Fin S.launches.length)
include hc

private theorem split_order (m : Nat) :
    let k := κ.val
    (m ∈ S.launches[κ].prereqs ↔ m < k ∧ m % 8 = k % 8 ∧
      (m / 48 + 1 = k / 48 ∨ m / 48 = k / 48 ∧ m / 8 % 6 ≤ 2 ∧ k / 8 % 6 ≠ 1)) ∧
    (m ∈ S.launches[κ].inFlight ↔ m < k ∧ m % 8 = k % 8 ∧
      m / 48 = k / 48 ∧ (3 ≤ m / 8 % 6 ∨ k / 8 % 6 = 1)) := by
  let s := κ.val / 8 % 6
  let first := match s with | 1 => 0 | 4 | 5 => 3 | _ => s
  have options : s = 0 ∨ s = 1 ∨ s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5 := by omega
  have l : first ≤ s := by
    unfold first
    rcases options with o|o|o|o|o|o <;> simp [o]
  have f (i : Nat) (early : i < s) : i < first ↔ i ≤ 2 ∧ s ≠ 1 := by
    have : s < 6 := Nat.mod_lt _ (by decide)
    unfold first
    rcases options with o|o|o|o|o|o <;> simp [o] <;> omega
  rw [hc.call]
  change ((_ ∈ (if κ.val/48 = 0 then [] else
    (List.range 6).map (fun i => launch (κ.val/48-1) i (κ.val%8))) ++
    (List.range first).map (fun i => launch (κ.val/48) i (κ.val%8))) ↔ _) ∧
    ((_ ∈ (List.range' first (s-first)).map (fun i => launch (κ.val/48) i (κ.val%8))) ↔ _)
  have old : m ∈ (if κ.val/48 = 0 then [] else
      (List.range 6).map (fun i => launch (κ.val/48-1) i (κ.val%8))) ↔
      m/48+1 = κ.val/48 ∧ m%8 = κ.val%8 := by
    split
    · simp; omega
    simp only [List.mem_map, List.mem_range, launch]
    constructor
    · rintro ⟨i,hi,e⟩; omega
    · intro h; exact ⟨m/8%6,by omega,by omega⟩
  rw [List.mem_append, old]
  simp only [List.mem_map, List.mem_range, List.mem_range'_1, launch]
  constructor
  · constructor
    · rintro h
      rcases h with _ | ⟨i,hi,e⟩
      · omega
      · have := (f i (by omega)).mp hi
        omega
    · intro h
      by_cases ho : m/48+1 = κ.val/48
      · exact .inl (by omega)
      exact .inr ⟨m/8%6,(f _ (by omega)).mpr (by omega),by omega⟩
  · constructor
    · rintro ⟨i,hi,e⟩
      have := f i (by omega)
      omega
    · intro h
      have := f (m/8%6) (by omega)
      exact ⟨m/8%6, by omega, by omega⟩

theorem prereqs (m : Nat) :
    m ∈ S.launches[κ].prereqs ↔ m < κ.val ∧ m % 8 = κ.val % 8 ∧
      (m / 48 + 1 = κ.val / 48 ∨
       m / 48 = κ.val / 48 ∧ m / 8 % 6 ≤ 2 ∧ κ.val / 8 % 6 ≠ 1) :=
  (hc.split_order κ m).1

theorem inFlight (m : Nat) :
    m ∈ S.launches[κ].inFlight ↔ m < κ.val ∧ m % 8 = κ.val % 8 ∧
      m / 48 = κ.val / 48 ∧ (3 ≤ m / 8 % 6 ∨ κ.val / 8 % 6 = 1) :=
  (hc.split_order κ m).2

theorem order (m : Nat) :
    m ∈ S.launches[κ].prereqs ∨ m ∈ S.launches[κ].inFlight ↔
      m < κ.val ∧ m%8 = κ.val%8 ∧ κ.val/48 ≤ m/48+1 := by
  rw [hc.prereqs, hc.inFlight]
  omega

end Lachesis.Dispatch.Hosted
