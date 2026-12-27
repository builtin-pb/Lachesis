import Kernels.DeepSeekRouter.Producer.Walk

/-! # Static sites of all meetings in each producer warp

The low-numbered warp continues after the block barrier. Its two
passes over the expert loop revisit the same eight static sites, at
distinct meeting numbers. -/

namespace Lachesis.Router.Producer
open Front Flow

variable {S : Launches}

def site (g : Gate) (m : Nat) : Nat :=
  pos g ([7,140,143,152,155,159,177,
    197,200,211,214,224,227,237,240,
    363,366,381,384,399,402,417,420,
    363,366,381,384,399,402,417,420,
    621,625,629,633,637].getD m 711)

def rounds (t : S.Thread) : Nat := if t.2.2.val / 32 = 0 then 36 else 7

theorem rounds_le (t : S.Thread) : rounds t ≤ 36 := by unfold rounds; split <;> decide

set_option maxHeartbeats 1000000 in
theorem bar_iff (g : Gate) {m : Nat} (hm : m < 36) :
    site g m = pos g 177 ↔ m = 6 := by
  have h : ∀ i : Fin 36, site g i = pos g 177 ↔ i.val = 6 := by cases g <;> decide
  exact h ⟨m,hm⟩

end Lachesis.Router.Producer
