import Kernels.FA4Backward.Main.LoadReadModes

/-! # One count per physical word

The two initial paired fills include K and V. After that the
transaction sizes depend only on the word. Named barriers carry
their participant count at every arrival. -/

namespace Lachesis.Backward.Main.Word
open Front Exec

def internal (p : Nat) : Ring.Mode :=
  match p with
  | 72 | 88 | 96 => .ring 16 []
  | 152 => .ring 8 []
  | 296 => .ring 32 []
  | 344 => .ring 2 [16384]
  | 104 | 352 => .ring 2 []
  | _ => .ring 1 []

def mode : Word → Nat → Ring.Mode
  | .bar _ b, _ => namedMode b
  | .mb c p, i =>
    if p ∈ [0,16,32,48,304,320] then Load.fullMode c p i
    else if p ∈ [8,24,40,56,312] then Load.emptyMode p
    else internal p

variable {p c i : Nat}

theorem mode_full (h : p ∈ [0,16,32,48,304,320]) :
    mode (.mb c p) i = Load.fullMode c p i := by rw [mode,ite_eq_left h]

theorem mode_empty (h : p ∈ [8,24,40,56,312]) :
    mode (.mb c p) i = Load.emptyMode p := by
  have ne : p ∉ [0,16,32,48,304,320] := by
    simp at h ⊢; omega
  rw [mode,ite_eq_right ne,ite_eq_left h]

theorem mode_internal (h : p ∈ [64,72,80,88,96,104,112,120,144,152,296,328,336,344,352]) :
    mode (.mb c p) i = internal p := by
  simp at h
  rw [mode,ite_eq_right (by simp; omega),ite_eq_right (by simp; omega)]

theorem valid (w : Word) (j : Nat) : (mode w j).Valid := by
  cases w with
  | bar c b =>
    simp only [mode,namedMode,Ring.Mode.Valid]
    split_ifs <;> decide
  | mb c p =>
    rw [mode]
    split
    · exact Load.full_valid _ _ _
    split
    · exact Load.empty_valid _
    unfold internal
    split <;> simp [Ring.Mode.Valid]

theorem empty (w : Word) (j k : Nat) :
    (mode w j).state k ∅ = (mode w 0).state k ∅ := by
  cases w with
  | bar => rfl
  | mb c p =>
    rw [mode,mode]
    split
    · rw [Load.full_state,Load.full_state]
    rfl

theorem named (w : Word) (j : Nat) :
    (mode w j).named = true ↔ ∃ c b, w = .bar c b := by
  cases w with
  | bar => simp [mode,namedMode,Ring.Mode.named]
  | mb c p =>
    rw [mode]
    split
    · simp [Load.fullMode,Ring.Mode.named]
    split
    · simp [Load.emptyMode,Ring.Mode.named]
    unfold internal
    split <;> simp [Ring.Mode.named]

end Lachesis.Backward.Main.Word
#print axioms Lachesis.Backward.Main.Word.valid
#print axioms Lachesis.Backward.Main.Word.empty
