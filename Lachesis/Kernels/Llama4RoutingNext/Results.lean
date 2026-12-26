import Kernels.Llama4RoutingNext.Contract

/-! # The places of the experts -/

namespace Lachesis.Llama4RoutingNext
open Front

variable (k : KLaunch)

/-- Expert `e` is one of this GPU's. -/
def Local (e : Nat) : Prop := start k ≤ e ∧ e < start k + locals k
instance (e : Nat) : Decidable (Local k e) := by unfold Local; infer_instance

/-- The tiles of expert `e`: as many as its tokens fill, the last perhaps in part. -/
def tilesOf (e : Nat) : Nat := (tokensOf k e + tile k - 1) / tile k
/-- The tiles of the experts before `n`: the first tile of expert `n`; for all the experts, the tiles in use. -/
def upTo (n : Nat) : Nat := ((List.range n).map (tilesOf k)).sum

/-- The first place of expert `e`, a multiple of a tile, and the end of its tokens. -/
def first (e : Nat) : Nat := upTo k e * tile k
def stop (e : Nat) : Nat := first k e + tokensOf k e

end Lachesis.Llama4RoutingNext
