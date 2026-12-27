import Kernels.DeepSeekRouter.Producer.Actual

/-! # Private-store safety from the completed reduction pairs

The low meeting with number m supplies an offer at m and all earlier
replies. Its own reply is not needed from the peer. Reconstruct both
halves of the key offered by that lane. -/

namespace Lachesis.Router.Producer.Trace
open Front Flow

variable {g : Gate} {k : KLaunch} {S : Launches} {t : S.Thread}

/-- The information available on the lane making a high and low offer. -/
def Joined (d : Trace g k t) (last : Nat) : Prop :=
  ∀ m, 8 ≤ m → m ≤ last → m%2 = 0 → ∀ q : Fin 32,
    ∃ u : S.Thread, ∃ e : Trace g k u, group u = 0 ∧ lane u = q.val ∧
      (∀ j, 7 ≤ j → j < m → (d.told j).ins = (e.told j).ins) ∧
      (d.told m).ins q = some ⟨site g m,e.offer m⟩ ∧
      (d.told (m-1)).ins q = some ⟨site g (m-1),e.offer (m-1)⟩

def answers (d : Trace g k t) (i : Nat) : Offers × Offers :=
  ((d.told (7+2*i)).ins,(d.told (8+2*i)).ins)

end Lachesis.Router.Producer.Trace
