import Kernels.MegaMoeEightGpus.BarT
import Kernels.MegaMoeEightGpus.Count

/-! # Where in its task a lane of the epilogue is: the lines -/

namespace Lachesis.MegaMoeEightGpus.Epi
open Lachesis.MegaMoeEightGpus

/-- The last line before a task's first. -/
def opens (p : Nat) : Bool := [3427, 5160, 5765].any (Nat.beq p)
/-- The lines of a task by the barriers of its half that lie before them in it; not those to which the rounds' ends lead, whose number depends on the rows. -/
def segT : List (Nat × Nat × Int) := [(3428, 3904, 0), (3904, 4028, 1), (4028, 4453, 2), (4453, 4575, 3), (4575, 5005, 4), (5005, 5127, 5), (5127, 5156, 6), (5161, 5324, 0), (5324, 5464, 1), (5464, 5506, 2), (5506, 5646, 3), (5646, 5692, 4), (5692, 5763, 5), (5766, 5767, 0)]
def inB (L : List Nat) (p : Nat) : Bool := L.any (Nat.beq p)
theorem inB_iff {L : List Nat} {p : Nat} : inB L p = true ↔ p ∈ L := by
  unfold inB; rw [List.any_eq_true]
  exact ⟨fun ⟨x, h1, h2⟩ => (Nat.eq_of_beq_eq_true h2) ▸ h1, fun h => ⟨p, h, Nat.beq_refl p⟩⟩
/-- The lines of the epilogue's two kinds of task, and the first. -/
def path1 : List (Nat × Nat) := [(3478, 5156)]
def path2 : List (Nat × Nat) := [(5189, 5763)]
end Lachesis.MegaMoeEightGpus.Epi
