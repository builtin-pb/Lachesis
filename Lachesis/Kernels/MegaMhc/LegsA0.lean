import Kernels.MegaMhc.Heads

/-! # Warps 4 to 7 in the `k`-th hidden block of a split of parity 0: `legAK` with `E` elected, `N` not -/

namespace Lachesis.MegaMhc
open Front Flow

record legAKE00 := path 5 true [] [] 1776 (headPk 0 0 0) [1776]
record legAKE01 := path 5 true [] [] 1776 (headPk 0 0 1) [1776]
record legAKE02 := path 5 true [] [] 1776 (headPk 0 0 2) [1776]
record legAKE03 := path 5 true [] [] 1776 (headPk 0 0 3) [2531]
record legAKN00 := path 5 false [] [] 1776 (headPk 0 0 0) [1776]
record legAKN01 := path 5 false [] [] 1776 (headPk 0 0 1) [1776]
record legAKN02 := path 5 false [] [] 1776 (headPk 0 0 2) [1776]
record legAKN03 := path 5 false [] [] 1776 (headPk 0 0 3) [2531]

end Lachesis.MegaMhc
