import Kernels.TopkMask.History

/-! # The counter in the launch and in the stream

A raw access is named in one launch. All such names map to the
same four persistent bytes for that group across the stream. -/

namespace Lachesis.TopkMask.History
open Front Exec

def rawCounter (κ g : Nat) : List (Option Nat × Loc) :=
  (List.range 4).map fun b => (some κ,.heap 0 (3104*g+3080+b))

def counter (g : Nat) : List (Option Nat × Loc) :=
  (List.range 4).map fun b => (none,.heap 0 (3104*g+3080+b))

end Lachesis.TopkMask.History
