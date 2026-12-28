import Kernels.MegaMhc.Heads

/-! # Warp 2 in the `k`-th hidden block of a split, elected: `leg2KEqk`, `q` the split's parity -/

namespace Lachesis.MegaMhc
open Front Flow

record leg2KE00 := path 2 true [] [] 495 (head2k 0 0) [495]
record leg2KE01 := path 2 true [] [] 495 (head2k 0 1) [495]
record leg2KE02 := path 2 true [] [] 495 (head2k 0 2) [495]
record leg2KE03 := path 2 true [] [] 495 (head2k 0 3) [1257]
record leg2KE10 := path 2 true [] [] 495 (head2k 1 0) [495]
record leg2KE11 := path 2 true [] [] 495 (head2k 1 1) [495]
record leg2KE12 := path 2 true [] [] 495 (head2k 1 2) [495]
record leg2KE13 := path 2 true [] [] 495 (head2k 1 3) [1257]

end Lachesis.MegaMhc
