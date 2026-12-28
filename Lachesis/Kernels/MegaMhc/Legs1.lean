import Kernels.MegaMhc.Heads

/-! # The legs of the loaders, the storing warp and the draining ones -/

namespace Lachesis.MegaMhc
open Front Flow

/-! Warp 0, that brings the residuals and x: the elected lane with splits to do, one without any or not elected, a split, and what follows it. -/
record leg0Go := path 0 true [] [(1282, false)] 462 (carry 2) [1293]
record leg0Ne := path 0 true [] [(1282, true)] 462 (carry 2) [3886]
record leg0Nn := path 0 false [] [(1282, true)] 462 (carry 2) [3886]
record leg0Q0 := path 0 true [] [(1334, true)] 1293 (head0 0) [1293]
record leg0L0 := path 0 true [] [(1334, false)] 1293 (head0 0) [3886]
record leg0Q1 := path 0 true [] [(1334, true)] 1293 (head0 1) [1293]
record leg0L1 := path 0 true [] [(1334, false)] 1293 (head0 1) [3886]

/-! Warp 1, that brings the weights. -/
record leg1Go := path 1 true [] [(1346, false)] 462 (carry 2) [1353]
record leg1Ne := path 1 true [] [(1346, true)] 462 (carry 2) [3886]
record leg1Nn := path 1 false [] [(1346, true)] 462 (carry 2) [3886]
record leg1Q := path 1 true [] [(1391, true)] 1353 head1 [1353]
record leg1L := path 1 true [] [(1391, false)] 1353 head1 [3886]

/-! Warp 3, that brings the coefficients, a split ahead, and stores. `legE`, `legF`: elected, a split to follow or not; `legN`, `legM`: not elected. -/
record leg3Goe := path 3 true [] [(1396, false), (1443, false)] 462 (carry 2) [1469]
record leg3Gon := path 3 false [] [(1396, false), (1443, false)] 462 (carry 2) [1469]
record leg3N := path 3 false [] [(1396, true), (1443, true)] 462 (carry 2) [3886]
record leg3E0 := path 3 true [] [(1502, false), (1541, false), (1523, false), (1629, true)] 1469 (head3 0) [1469]
record leg3F0 := path 3 true [] [(1502, true), (1541, true), (1523, false), (1629, false)] 1469 (head3 0) [3886]
record leg3N0 := path 3 false [] [(1502, false), (1541, false), (1523, true), (1629, true)] 1469 (head3 0) [1469]
record leg3M0 := path 3 false [] [(1502, true), (1541, true), (1523, true), (1629, false)] 1469 (head3 0) [3886]
record leg3E1 := path 3 true [] [(1502, false), (1541, false), (1523, false), (1629, true)] 1469 (head3 1) [1469]
record leg3F1 := path 3 true [] [(1502, true), (1541, true), (1523, false), (1629, false)] 1469 (head3 1) [3886]
record leg3N1 := path 3 false [] [(1502, false), (1541, false), (1523, true), (1629, true)] 1469 (head3 1) [1469]
record leg3M1 := path 3 false [] [(1502, true), (1541, true), (1523, true), (1629, false)] 1469 (head3 1) [3886]
record leg3E2 := path 3 true [] [(1502, false), (1541, false), (1523, false), (1629, true)] 1469 (head3 2) [1469]
record leg3F2 := path 3 true [] [(1502, true), (1541, true), (1523, false), (1629, false)] 1469 (head3 2) [3886]
record leg3N2 := path 3 false [] [(1502, false), (1541, false), (1523, true), (1629, true)] 1469 (head3 2) [1469]
record leg3M2 := path 3 false [] [(1502, true), (1541, true), (1523, true), (1629, false)] 1469 (head3 2) [3886]
record leg3E3 := path 3 true [] [(1502, false), (1541, false), (1523, false), (1629, true)] 1469 (head3 3) [1469]
record leg3F3 := path 3 true [] [(1502, true), (1541, true), (1523, false), (1629, false)] 1469 (head3 3) [3886]
record leg3N3 := path 3 false [] [(1502, false), (1541, false), (1523, true), (1629, true)] 1469 (head3 3) [1469]
record leg3M3 := path 3 false [] [(1502, true), (1541, true), (1523, true), (1629, false)] 1469 (head3 3) [3886]

end Lachesis.MegaMhc
