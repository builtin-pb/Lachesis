import Kernels.MegaMoe.Halt
import Kernels.MegaMoe.Parts

/-! # What stands in the buffer: the notions -/

namespace Lachesis.MegaMoe
open Front Exec

variable {k : KLaunch} {d : KDecoded} {C : Call}

namespace World
/-- Whoever writes byte `l` leaves `n` in it. -/
def Leaves (W : World k d C) (l : Loc) (n : Nat) : Prop := ∀ (w : W.E) (i : Nat), W.H.Writes w → ¬W.H.IsInit w → (W.H.fp w)[i]? = some l → ∃ x, W.H.wv w = .num x ∧ bits x (8 * i) 8 = n
/-- And the run does write it. -/
def Wrote (W : World k d C) (l : Loc) (n : Nat) : Prop := (∃ w, W.H.Writes w ∧ ¬W.H.IsInit w ∧ W.H.In w l) ∧ W.Leaves l n

/-- **Row `x` is put at place `p` of the pool**, at line 573 or 845. -/
def At (W : World k d C) (p x : Nat) : Prop :=
  ∃ (u : Thread k) (i : Nat), i < (W.runs u).length ∧ W.Past u i ∧ (W.pc u i = 573 ∧ W.ρ u i 105125 = p ∧ W.ρ u i 105127 = x ∨ W.pc u i = 845 ∧ W.ρ u i 110241 = p ∧ W.ρ u i 110243 = x)
end World

/-- Byte `o` of the buffer. -/
abbrev buf (o : Nat) : Loc := .heap 0 o

/-! ## What a run leaves behind it, but for the layer's own numbers -/

/-- Whichever write is the last to byte `l` leaves `n` there. -/
def World.EndsAs (W : World k d C) (l : Loc) (n : Nat) : Prop := ∀ w, W.LastW w l → ∃ i x, (W.H.fp w)[i]? = some l ∧ W.H.wv w = .num x ∧ bits x (8 * i) 8 = n

/-- **What a run that ends leaves behind it**, but for the layer's own numbers. -/
structure Remains (W : World k d C) : Prop where
  /-- Every row with an expert is put into the pool. -/
  taken : ∀ x < rows k, C.expert x < 16 → ∃ p, W.At p x
  /-- Every byte of the output is written. -/
  full : ∀ j < Arr.size k .output, ∃ w, W.H.Writes w ∧ ¬W.H.IsInit w ∧ W.H.In w (.heap 1 j)
  /-- What is written of the buffer and of the output is numbers. -/
  num : ∀ {w l}, W.H.Writes w → W.H.In w l → (∃ j, l = .heap 0 j ∨ l = .heap 1 j) → ¬W.H.IsInit w → ∃ n, W.H.wv w = .num n
  /-- The buffer's words are left as the next launch needs them. -/
  words : ∀ w ∈ after (C.before + 1), ∀ b < 4, W.EndsAs (buf (w.1 + b)) (bits w.2 (8 * b) 8)
  zeros : ∀ o, 28 ≤ o → o < 155357952 → W.EndsAs (buf o) 0
  /-- Nothing else of global memory is written. -/
  only : ∀ w l, W.H.Writes w → ¬W.H.IsInit w → W.H.In w l → W.H.space l = .global → (∃ j < Arr.size k .buffer, l = .heap 0 j) ∨ ∃ j < Arr.size k .output, l = .heap 1 j
end Lachesis.MegaMoe
