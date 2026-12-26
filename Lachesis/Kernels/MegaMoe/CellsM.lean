import Kernels.MegaMoe.CellsSafe
import Kernels.MegaMoe.CellsC
import Kernels.MegaMoe.CellsF
import Kernels.MegaMoe.CellsG
import Kernels.MegaMoe.LackS5
import Kernels.MegaMoe.LoadM
import Kernels.MegaMoe.LoadN

/-! # Tensor Memory is safe -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

namespace World
/-- What the other parts show of the letters and of the stages, as Tensor Memory needs it. -/
theorem lent (TN : Totals W N) : Lent W where
  late := no_later
  one := scale_one TN
  numb := fun {c o e w} h1 h2 hrf hi => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, F⟩ := taken_from TN h1 h2 hrf hi
    obtain ⟨hw, -, hl, -⟩ := W.ha.wf.rf_wf _ _ _ hrf
    exact bytes_num TN w (fun ⟨_, _, h⟩ => by have := F.ev; rw [h] at this; cases this) hw ⟨_, hl, .inr ⟨c, o, by omega, by omega, rfl⟩⟩

/-- **Tensor Memory is safe**: the word that says where its column is, its cells, a pair's word for both its allocators, and the byte by which a pair hands its column over. -/
theorem tensor_safe (R : ∀ W : World k d C, Totals W (rowsOf C (rows k))) (hX : (k.prog d).Executes W.runs W.H) :
    SafeSm W 205936 205940 ∧ (∀ c < 148, ∀ x < 128, ∀ y < 512, Safe W (.cell c x y)) ∧ (∀ c < 148, c % 2 = 0 → Safe W (.alloc c 2)) ∧ ∀ c < 148, Safe W (.hand c) :=
  ⟨fun _ _ h1 h2 => column_safe (R W) h1 h2, fun _ hc _ hx _ hy => cells_safe (R W) (lent (R W)) R hX hc hx hy, fun _ hc h2 => allocator_safe R hX hc h2, fun _ hc => hand_safe R hX hc⟩
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.tensor_safe
#print axioms Lachesis.MegaMoe.World.cells_safe
#print axioms Lachesis.MegaMoe.World.allocator_safe
#print axioms Lachesis.MegaMoe.World.hand_safe
#print axioms Lachesis.MegaMoe.World.column_safe
