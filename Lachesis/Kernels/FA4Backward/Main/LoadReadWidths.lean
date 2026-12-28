import Kernels.FA4Backward.Main.LoadReadMark

/-! # Action count of each load -/

namespace Lachesis.Backward.Main.Load
open Front Setup

set_option maxHeartbeats 2400000
set_option maxRecDepth 16384

variable {S : Launches} {D : Setup S} {t : S.Thread}


namespace Segment

theorem tensor_width (D : Setup S) (t : S.Thread) (pc : Nat) (z : Tile.Plane) (i j : Nat) :
    (tensor D t pc z i j).length = Feed.pickWidth D t := Feed.pick_width ..

theorem stats_width (D : Setup S) (t : S.Thread) (pc : Nat) (x : Buffer) (i p q : Nat) :
    (stats D t pc x i p q).length = Feed.pickWidth D t := Feed.pick_width ..

theorem expect_width (D : Setup S) (t : S.Thread) (pc p tx : Nat) :
    (expect D t pc p tx).length = Feed.pickWidth D t := Feed.pick_width ..

end Segment

end Lachesis.Backward.Main.Load
