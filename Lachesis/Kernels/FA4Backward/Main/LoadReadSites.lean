import Kernels.FA4Backward.Main.LoadLoop

/-! # Load sites on the elected lane

K, V and Kᵗ occur once at the start. In a steady-state pass the Qᵗ
belongs to the previous tile. The Qᵗ for the final tile occurs on
the drain path even when the loop is empty. -/

namespace Lachesis.Backward.Main.Load
open Front Setup

set_option maxHeartbeats 1400000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {t : S.Thread}
    {i j : Nat} {a : Act}

private theorem inStep (hi : i+1 < work D t) (ha : a ∈ step D t i) : a ∈ program D t :=
  List.mem_append_right _ (List.mem_append_left _
    (List.mem_flatMap.mpr ⟨i,List.mem_range'_1.mpr (by omega),ha⟩))

private theorem pick (e : lane t = leader D t)
    (pc : Nat) (f : Tile.Plane) (i j : Nat) :
    Act.tile D t (f.load D t i j) (f.start j) f.barrier ∈ tensor D t pc f i j := by
  simp only [tensor,picked,gate,ite_eq_left e,List.mem_cons]
  exact .inr (.inl trivial)

private theorem onceOnly (e : lane t = leader D t)
    (i : Nat) (hj : j < 2) (f : Tile.Plane) (hf : f = .k ∨ f = .v ∨ f = .kt) :
    Act.tile D t (f.load D t i j) (f.start j) f.barrier ∈ program D t := by
  apply List.mem_append_left
  simp only [start,List.mem_append]
  let hit := fun pc z s => pick e pc z (firstTile D t) s
  rcases hf with rfl|rfl|rfl
  · interval_cases j
    · iterate 15 left
      exact .inr (hit 248 .k 0)
    · iterate 14 left
      exact .inr (hit 271 .k 1)
  · interval_cases j
    · iterate 8 left
      exact .inr (hit 371 .v 0)
    · iterate 7 left
      exact .inr (hit 394 .v 1)
  exact .inr (hit 513 .kt 0)

private theorem varying (e : lane t = leader D t)
    (hi : i < work D t) (hj : j < 2) (f : Tile.Plane) (hf : f = .q ∨ f = .gt ∨ f = .g) :
    Act.tile D t (f.load D t (firstTile D t+i) j) (f.start j) f.barrier ∈ program D t := by
  let hit := fun pc z s => pick e pc z (firstTile D t+i) s
  cases i with
  | zero =>
    apply List.mem_append_left
    simp only [start,List.mem_append]
    rcases hf with rfl|rfl|rfl
    · interval_cases j
      · iterate 13 left
        exact .inr (hit 296 .q 0)
      · iterate 12 left
        exact .inr (hit 319 .q 1)
    · interval_cases j
      · iterate 5 left
        exact .inr (hit 440 .gt 0)
      · iterate 4 left
        exact .inr (hit 463 .gt 1)
    iterate 6 left
    exact .inr (hit 417 .g 0)
  | succ b =>
    apply inStep (i:=b) hi
    simp only [step,List.mem_append]
    rcases hf with rfl|rfl|rfl
    · interval_cases j
      · iterate 9 left
        exact .inr (hit 600 .q 0)
      · iterate 8 left
        exact .inr (hit 612 .q 1)
    · interval_cases j
      · iterate 3 left
        exact .inr (hit 662 .gt 0)
      · iterate 2 left
        exact .inr (hit 674 .gt 1)
    iterate 4 left
    exact .inr (hit 650 .g 0)

theorem tensor_mem (e : lane t = leader D t)
    (hi : i < work D t) (hj : j < 2) (f : Tile.Plane) :
    Act.tile D t (f.load D t (firstTile D t+i) j) (f.start j) f.barrier ∈ program D t := by
  cases f
  case q => exact varying e hi hj _ (.inl rfl)
  case gt => exact varying e hi hj _ (.inr (.inl rfl))
  case g => exact varying e hi hj _ (.inr (.inr rfl))
  case k => exact onceOnly e _ hj _ (.inl rfl)
  case v => exact onceOnly e _ hj _ (.inr (.inl rfl))
  case kt => exact onceOnly e _ hj _ (.inr (.inr rfl))
  case qt =>
    by_cases more : i+1 < work D t
    · apply inStep more
      simp only [step,List.mem_append]
      iterate 11 left
      exact .inr (pick e 577 .qt (firstTile D t+i) 0)
    have last : firstTile D t+i = D.c.tiles-1 := by unfold work at hi more; omega
    rw [last,program]
    apply List.mem_append_right
    apply List.mem_append_right
    simp only [drain,List.mem_append]
    iterate 2 left
    exact .inr (pick e 719 .qt (D.c.tiles-1) 0)

private theorem statPick (e : lane t = leader D t) (pc : Nat)
    (x : Buffer) (i p b : Nat) : bulk D t x i p b ∈ stats D t pc x i p b := by
  simp only [stats,picked,gate,ite_eq_left e,List.mem_cons]
  exact .inr (.inl trivial)

theorem stats_mem (e : lane t = leader D t) (hi : i < work D t) :
    bulk D t .dot (firstTile D t+i) 214528 48 ∈ program D t ∧
    bulk D t .log₂ (firstTile D t+i) 214016 32 ∈ program D t := by
  cases i with
  | zero =>
    constructor <;> apply List.mem_append_left <;> simp only [start,List.mem_append]
    · iterate 2 left
      exact .inr (statPick e 495 .dot _ 214528 48)
    iterate 10 left
    exact .inr (statPick e 351 .log₂ _ 214016 32)
  | succ b =>
    constructor <;> apply inStep (i:=b) hi <;> simp only [step,List.mem_append]
    · exact .inr (statPick e 694 .dot _ 214528 48)
    iterate 6 left
    exact .inr (statPick e 632 .log₂ _ 214016 32)

end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.tensor_mem
#print axioms Lachesis.Backward.Main.Load.stats_mem
