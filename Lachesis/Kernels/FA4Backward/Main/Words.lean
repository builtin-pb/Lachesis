import Kernels.FA4Backward.Main.Shared
import Kernels.FA4Backward.Ring.Plan

/-! # Physical counters of the main launch

The owner is the block holding the counter, even for a multicast
signal or a copy that completes in the other block. -/

namespace Lachesis.Backward.Main
open Front Exec

inductive Word where
  | mb (cta offset : Nat)
  | bar (cta : Nat) (id : BarId)
  deriving DecidableEq, Repr

def Word.bytes : Word → List Place
  | .mb c p => sharedBytes c p 8
  | .bar c b => [(some 1,.bar c b)]

def Word.namedMode (b : BarId) : Ring.Mode :=
  let n := if b.val = 3 then 256 else if b.val = 5 then 416 else 128
  .bar n n

end Lachesis.Backward.Main
