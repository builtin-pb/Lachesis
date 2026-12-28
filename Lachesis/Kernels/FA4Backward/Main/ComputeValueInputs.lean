import Kernels.FA4Backward.Main.ComputeValueChain
import Kernels.FA4Backward.Main.LoadReadObserved

/-! # Identifying the TMA issues that supply one rank

The issuer of the load is determined up to its lane. A score row
reads one rank of K or V. Both B halves have loaders, of which
the feature or query column selects one. -/

namespace Lachesis.Backward.Main.Product.Issued
open Front Setup

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {H : History S} {j : Nat}

def Rows (x : Issued D H j) (f : Tile.Plane) (s k : Nat) : Prop :=
  ∃ u, Active D u ∧ block u = block x.t+j ∧ ∀ e,
    H.X.ev e = .unit x.o ⟨x.p.rows j,.read .weak (.feed .src) (x.u.unit j 0)⟩ →
    Load.FromTile D H u f (firstTile D x.t+s) k e

def Cols (x : Issued D H j) (f : Tile.Plane) (s k : Nat) : Prop :=
  ∀ a < 2, ∃ u, Active D u ∧ block u = block x.t+a ∧ ∀ e,
    H.X.ev e = .unit x.o ⟨x.p.cols a,.read .weak (.feed .src) (x.u.unit j (1+a))⟩ →
    Load.FromTile D H u f (firstTile D x.t+s) k e

end Lachesis.Backward.Main.Product.Issued
