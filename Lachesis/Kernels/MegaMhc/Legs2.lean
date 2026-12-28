import Kernels.MegaMhc.Heads

/-! # The legs of warp 2, that multiplies: before, in and after the four hidden blocks of a split. `E`: elected, `N`: not; `L`: the last split -/

namespace Lachesis.MegaMhc
open Front Flow

record leg2Go := path 2 true [] [(477, false)] 462 (carry 2) [483]
record leg2N := path 2 true [] [(477, true)] 462 (carry 2) [3886]
record leg2P0 := path 2 true [] [] 483 (head2 0) [495]
record leg2P1 := path 2 true [] [] 483 (head2 1) [495]
record leg2P2 := path 2 true [] [] 483 (head2 2) [495]
record leg2P3 := path 2 true [] [] 483 (head2 3) [495]
record leg2EE0 := path 2 true [] [(1271, true)] 1257 (head2e 0) [483]
record leg2EE0L := path 2 true [] [(1271, false)] 1257 (head2e 0) [3886]
record leg2EN0 := path 2 false [] [(1271, true)] 1257 (head2e 0) [483]
record leg2EN0L := path 2 false [] [(1271, false)] 1257 (head2e 0) [3886]
record leg2EE1 := path 2 true [] [(1271, true)] 1257 (head2e 1) [483]
record leg2EE1L := path 2 true [] [(1271, false)] 1257 (head2e 1) [3886]
record leg2EN1 := path 2 false [] [(1271, true)] 1257 (head2e 1) [483]
record leg2EN1L := path 2 false [] [(1271, false)] 1257 (head2e 1) [3886]
record leg2EE2 := path 2 true [] [(1271, true)] 1257 (head2e 2) [483]
record leg2EE2L := path 2 true [] [(1271, false)] 1257 (head2e 2) [3886]
record leg2EN2 := path 2 false [] [(1271, true)] 1257 (head2e 2) [483]
record leg2EN2L := path 2 false [] [(1271, false)] 1257 (head2e 2) [3886]
record leg2EE3 := path 2 true [] [(1271, true)] 1257 (head2e 3) [483]
record leg2EE3L := path 2 true [] [(1271, false)] 1257 (head2e 3) [3886]
record leg2EN3 := path 2 false [] [(1271, true)] 1257 (head2e 3) [483]
record leg2EN3L := path 2 false [] [(1271, false)] 1257 (head2e 3) [3886]

end Lachesis.MegaMhc
