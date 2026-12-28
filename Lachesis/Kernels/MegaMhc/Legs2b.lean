import Kernels.MegaMhc.Heads

/-! # Warp 2 in the `k`-th hidden block of a split, not elected: `leg2KNqk`, `q` the split's parity -/

namespace Lachesis.MegaMhc
open Front Flow

record leg2KN00 := path 2 false [] [] 495 (head2k 0 0) [495]
record leg2KN01 := path 2 false [] [] 495 (head2k 0 1) [495]
record leg2KN02 := path 2 false [] [] 495 (head2k 0 2) [495]
record leg2KN03 := path 2 false [] [] 495 (head2k 0 3) [1257]
record leg2KN10 := path 2 false [] [] 495 (head2k 1 0) [495]
record leg2KN11 := path 2 false [] [] 495 (head2k 1 1) [495]
record leg2KN12 := path 2 false [] [] 495 (head2k 1 2) [495]
record leg2KN13 := path 2 false [] [] 495 (head2k 1 3) [1257]

end Lachesis.MegaMhc
