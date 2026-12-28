import Kernels.MegaMhc.Heads

/-! # Warps 4 to 7 in the `k`-th hidden block of a split of parity 1: `legAK` with `E` elected, `N` not -/

namespace Lachesis.MegaMhc
open Front Flow

record legAKE10 := path 5 true [] [] 1776 (headPk 0 1 0) [1776]
record legAKE11 := path 5 true [] [] 1776 (headPk 0 1 1) [1776]
record legAKE12 := path 5 true [] [] 1776 (headPk 0 1 2) [1776]
record legAKE13 := path 5 true [] [] 1776 (headPk 0 1 3) [2531]
record legAKN10 := path 5 false [] [] 1776 (headPk 0 1 0) [1776]
record legAKN11 := path 5 false [] [] 1776 (headPk 0 1 1) [1776]
record legAKN12 := path 5 false [] [] 1776 (headPk 0 1 2) [1776]
record legAKN13 := path 5 false [] [] 1776 (headPk 0 1 3) [2531]

end Lachesis.MegaMhc
