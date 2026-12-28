import Kernels.FA4Backward.Main.FinalRun

/-! # The four epilogue tcgen05.ld ordinals

Count from the start of the epilogue. The first action of each burst
is its tcgen05.ld. The wait and eight vector stores follow. -/

namespace Lachesis.Backward.Main.Final
open Front Setup

variable {S : Launches}

def atBurst (D : Setup S) (t : S.Thread) (x : Grad) (s : Nat) : Nat :=
  let a := (opening D t).length
  let b := a + (burst t 2769 .v 0).length + (v0 D t).length
  let c := b + (burst t 2800 .v 1).length + (v1 D t).length
  let d := c + (burst t 2828 .k 0).length + (k0 D t).length
  if x = .v then if s = 0 then a else b else if s = 0 then c else d

end Lachesis.Backward.Main.Final
