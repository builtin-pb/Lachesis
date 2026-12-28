import Kernels.MegaMhc.Heads

/-! # Warps 8 to 11 in the `k`-th hidden block of a split of parity 1: `legBK` with `E` elected, `N` not -/

namespace Lachesis.MegaMhc
open Front Flow

record legBKE10 := path 9 true [] [] 2737 (headPk 1 1 0) [2737]
record legBKE11 := path 9 true [] [] 2737 (headPk 1 1 1) [2737]
record legBKE12 := path 9 true [] [] 2737 (headPk 1 1 2) [2737]
record legBKE13 := path 9 true [] [] 2737 (headPk 1 1 3) [3494]
record legBKN10 := path 9 false [] [] 2737 (headPk 1 1 0) [2737]
record legBKN11 := path 9 false [] [] 2737 (headPk 1 1 1) [2737]
record legBKN12 := path 9 false [] [] 2737 (headPk 1 1 2) [2737]
record legBKN13 := path 9 false [] [] 2737 (headPk 1 1 3) [3494]

end Lachesis.MegaMhc
