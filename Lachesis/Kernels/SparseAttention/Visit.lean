import Kernels.SparseAttention.Contract

/-! # One row on a CTA's path through the scheduler replies

The row phase advances once per reply. The tile phase counts all
tiles of all preceding rows on this CTA. -/

namespace Lachesis.SparseAttention
open Front

inductive Visit (k : KLaunch) : Nat → Nat → Nat → List Nat → Nat → Nat → Nat → Prop
  | here {r p I raw : Nat} {xs : List Nat} : Visit k r p I (raw::xs) r p I
  | later {s q L raw j r p I : Nat} {xs : List Nat}
      (answer : clcAnswer k.clusters raw = some (some j))
      (tail : Visit k j (q+1) (L+tiles k s) xs r p I) :
      Visit k s q L (raw::xs) r p I

end Lachesis.SparseAttention
