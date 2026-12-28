import Kernels.MegaMhc.Heads

/-! # The legs of warps 12 to 15

They drain the products and the residuals' squares. Warp 12 (`leg4`) publishes, the others (`leg5`) do not. `E`: elected, `N`: not; `h`: the lanes past 15; `L`: the last split. -/

namespace Lachesis.MegaMhc
open Front Flow

record leg4Go := path 13 true [] [(3564, false)] 462 (carry 2) [3571]
record leg4N := path 13 true [] [(3564, true)] 462 (carry 2) [3886]
record leg4E0 := path 12 true [] [(3642, false), (3693, true)] 3571 (head4 0) [3571]
record leg4E0L := path 12 true [] [(3642, false), (3693, false)] 3571 (head4 0) [3886]
record leg4E0h := path 12 true [] [(3642, true), (3693, true)] 3571 (head4 0) [3571]
record leg4E0hL := path 12 true [] [(3642, true), (3693, false)] 3571 (head4 0) [3886]
record leg4N0 := path 12 false [] [(3642, false), (3693, true)] 3571 (head4 0) [3571]
record leg4N0L := path 12 false [] [(3642, false), (3693, false)] 3571 (head4 0) [3886]
record leg4N0h := path 12 false [] [(3642, true), (3693, true)] 3571 (head4 0) [3571]
record leg4N0hL := path 12 false [] [(3642, true), (3693, false)] 3571 (head4 0) [3886]
record leg4E1 := path 12 true [] [(3642, false), (3693, true)] 3571 (head4 1) [3571]
record leg4E1L := path 12 true [] [(3642, false), (3693, false)] 3571 (head4 1) [3886]
record leg4E1h := path 12 true [] [(3642, true), (3693, true)] 3571 (head4 1) [3571]
record leg4E1hL := path 12 true [] [(3642, true), (3693, false)] 3571 (head4 1) [3886]
record leg4N1 := path 12 false [] [(3642, false), (3693, true)] 3571 (head4 1) [3571]
record leg4N1L := path 12 false [] [(3642, false), (3693, false)] 3571 (head4 1) [3886]
record leg4N1h := path 12 false [] [(3642, true), (3693, true)] 3571 (head4 1) [3571]
record leg4N1hL := path 12 false [] [(3642, true), (3693, false)] 3571 (head4 1) [3886]
record leg4E2 := path 12 true [] [(3642, false), (3693, true)] 3571 (head4 2) [3571]
record leg4E2L := path 12 true [] [(3642, false), (3693, false)] 3571 (head4 2) [3886]
record leg4E2h := path 12 true [] [(3642, true), (3693, true)] 3571 (head4 2) [3571]
record leg4E2hL := path 12 true [] [(3642, true), (3693, false)] 3571 (head4 2) [3886]
record leg4N2 := path 12 false [] [(3642, false), (3693, true)] 3571 (head4 2) [3571]
record leg4N2L := path 12 false [] [(3642, false), (3693, false)] 3571 (head4 2) [3886]
record leg4N2h := path 12 false [] [(3642, true), (3693, true)] 3571 (head4 2) [3571]
record leg4N2hL := path 12 false [] [(3642, true), (3693, false)] 3571 (head4 2) [3886]
record leg4E3 := path 12 true [] [(3642, false), (3693, true)] 3571 (head4 3) [3571]
record leg4E3L := path 12 true [] [(3642, false), (3693, false)] 3571 (head4 3) [3886]
record leg4E3h := path 12 true [] [(3642, true), (3693, true)] 3571 (head4 3) [3571]
record leg4E3hL := path 12 true [] [(3642, true), (3693, false)] 3571 (head4 3) [3886]
record leg4N3 := path 12 false [] [(3642, false), (3693, true)] 3571 (head4 3) [3571]
record leg4N3L := path 12 false [] [(3642, false), (3693, false)] 3571 (head4 3) [3886]
record leg4N3h := path 12 false [] [(3642, true), (3693, true)] 3571 (head4 3) [3571]
record leg4N3hL := path 12 false [] [(3642, true), (3693, false)] 3571 (head4 3) [3886]

end Lachesis.MegaMhc
