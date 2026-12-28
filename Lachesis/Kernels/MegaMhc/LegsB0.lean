import Kernels.MegaMhc.Heads

/-! # Warps 8 to 11 in the `k`-th hidden block of a split of parity 0: `legBK` with `E` elected, `N` not -/

namespace Lachesis.MegaMhc
open Front Flow

record legBKE00 := path 9 true [] [] 2737 (headPk 1 0 0) [2737]
record legBKE01 := path 9 true [] [] 2737 (headPk 1 0 1) [2737]
record legBKE02 := path 9 true [] [] 2737 (headPk 1 0 2) [2737]
record legBKE03 := path 9 true [] [] 2737 (headPk 1 0 3) [3494]
record legBKN00 := path 9 false [] [] 2737 (headPk 1 0 0) [2737]
record legBKN01 := path 9 false [] [] 2737 (headPk 1 0 1) [2737]
record legBKN02 := path 9 false [] [] 2737 (headPk 1 0 2) [2737]
record legBKN03 := path 9 false [] [] 2737 (headPk 1 0 3) [3494]

end Lachesis.MegaMhc
