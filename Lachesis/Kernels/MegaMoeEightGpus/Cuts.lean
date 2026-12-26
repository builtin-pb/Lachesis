import Kernels.MegaMoeEightGpus.May

/-! # The banks at the heads of the blocks

Found by a search over the text (untrusted) and quoted in `Table.lean`; `Scan.lean` checks them. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow

instance : Inhabited Line := ⟨(none, .exit)⟩

/-- The head of a block: its line, its last line, its own numbers `lo … hi`, the registers read behind it with their terms, and those that may be unset. -/
structure Cut where
  pc : Nat
  stop : Nat
  lo : Nat
  hi : Nat
  bank : Bk
  may : May := []

/-- All its registers with their terms. -/
def Cut.all (B : Cut) : Bk := B.bank ++ B.may.map fun (x, t, _) => (x, t)

def showT : Term → String
  | .lit n => s!".lit {n}"
  | .var i => s!".var {i}"
  | .unary o x => s!".unary ({repr o}) ({showT x})"
  | .binary o x y => s!".binary ({repr o}) ({showT x}) ({showT y})"
  | .ternary o x y z => s!".ternary ({repr o}) ({showT x}) ({showT y}) ({showT z})"
  | .part x lo w => s!".part ({showT x}) {lo} {w}"
  | .disp x w k => s!".disp ({showT x}) {w} ({k})"

end Lachesis.MegaMoeEightGpus
