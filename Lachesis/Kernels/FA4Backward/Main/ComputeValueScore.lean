import Kernels.FA4Backward.Main.ComputeValueOrder

/-! # The eight chunks of one nonaccumulating score or dP bundle -/

namespace Lachesis.Backward.Main.Product.Issued
open Front Setup
open FA4Causal (Eight)

set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
  {j d r l : Nat}

def Consecutive (f : ∀ i, i < 8 → Issued D H j) : Prop :=
  ∀ i (hi : i < 7), (f i (by omega)).Feeds (f (i+1) (by omega))

theorem Consecutive.score {f : ∀ i, i < 8 → Issued D H j}
    (edges : Consecutive f) (a b : Nat → Nat) (hr : r < 128) (hl : l < 128)
    (layout : ∀ i hi,
      let x := f i hi
      x.t = t ∧ x.p.x.m = 256 ∧ x.p.x.d = d ∧ x.p.x.accumulate = (i != 0))
    (inputs : ∀ i hi, (f i hi).Inputs r l (fun z => a (16*i+z)) (fun z => b (16*i+z))) :
    Eight a b 0 ((f 7 (by decide)).result r l) := by
  let xs := fun i => if hi : i < 8 then f i hi else f 0 (by decide)
  have atStep (i : Nat) (hi : i < 8) : xs i = f i hi := dif_pos hi
  rw [← atStep 7 (by decide)]
  refine eight xs a b ?_ hl ?_ ?_ ?_
  · intro i hi
    rw [atStep i hi,(layout i hi).2.1]
    exact hr
  · rw [atStep 0 (by decide),initial,(layout 0 (by decide)).2.2.2]
    rfl
  · intro i hi
    rw [atStep i (by omega),atStep (i+1) (by omega)]
    obtain ⟨a,ra,da,_⟩ := layout i (by omega)
    obtain ⟨b,rb,db,acc⟩ := layout (i+1) (by omega)
    exact (edges i hi).follows (a.trans b.symm) (ra.trans rb.symm) (da.trans db.symm) acc
  intro i hi
  rw [atStep i hi]
  exact inputs i hi

end Lachesis.Backward.Main.Product.Issued
#print axioms Lachesis.Backward.Main.Product.Issued.Consecutive.score
