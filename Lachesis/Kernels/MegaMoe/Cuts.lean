import Kernels.MegaMoe.Engine

/-! # The banks at the heads of the blocks

They were found by a fixed point, by a program that nothing rests on, and quoted; `Follow.lean` checks them. -/

namespace Lachesis.MegaMoe
open Front Flow

/-- The head of a block: its line, its last line, the registers read behind it with their terms, and its own numbers `lo … hi`. -/
structure Cut where
  pc : Nat
  stop : Nat
  lo : Nat
  hi : Nat
  bank : Bk

end Lachesis.MegaMoe
