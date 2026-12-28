import Kernels.FA4Backward.Post.Finish
import Kernels.FA4Backward.Post.Unique

/-! # Discharge all three postprocessing launches for every valid cell -/

namespace Lachesis.Backward.Post
open Front Setup

variable {S : Launches} {D : Setup S} {H : History S} {T : Table}

/-- The one remaining exclusion on the result heap concerns which launch
writes it. The writer position and the unique event are derived here. -/
theorem gradients (all : S.prog.Executes H.runs H.X) (hc : S.prog.Complete H.runs)
    (stat : Statistics D.c D.A.ℓ H.X T) (parts : Partials D H T)
    (origin : ∀ x w l o, o < D.c.bytes (.result x) →
      D.A.ℓ.allocLoc 1 (D.c.base (.result x)+o) = some l →
      H.X.Writes w → ¬H.X.IsInit w → H.X.In w (none,l) →
      ∃ u : S.Thread, Active D x u ∧ ∃ m k y, H.X.ev w = .own u (u,m) k y) :
    ∀ y : Cell, y.Valid D.c → GradientWord D.c D.A.ℓ H.X T y := by
  intro y hy
  obtain ⟨t,j,i,k,h,hj,live,hi,hk,eq⟩ := store_cell D hy
  have done := h.finish all hc stat parts hj live hi hk
    (fun _ _ _ _ he => h.output_only (.inl all) (origin y.x) live hi he)
  rwa [eq] at done

end Lachesis.Backward.Post
#print axioms Lachesis.Backward.Post.gradients
