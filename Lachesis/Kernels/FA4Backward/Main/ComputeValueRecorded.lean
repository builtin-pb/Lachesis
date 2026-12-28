import Kernels.FA4Backward.Main.ComputeValueFactors
import Kernels.FA4Backward.Main.Roles
import Kernels.FA4Backward.Closed

/-! # Saved statistics and positions in the lane logs -/

namespace Lachesis.Backward.Main.Compute.Logged
open Front Setup Script

variable {S : Launches} {D : Setup S} {H : History S}

def Placed (C : Logged D H) (p : Producer D) : Prop :=
  ∃ log orig, (schedule (Main.actions D) (Main.finish D) p.t).Positions p.t 0
    (H.runs p.t) (Main.actions D p.t) log orig ∧
    ∀ j, C.pos p j = orig ((prologue D p.t ++ [firstAction p.t]).length +
      (before p.t).length + (iterations D p.t 0 p.i).length + j)

def Prepared (C : Logged D H) (p : Producer D) : Prop :=
  let b := Load.batch D p.t
  let x := element D p.t p.i p.g p.j
  Backward.Final D.A.ℓ H.X (statistic D.c .log₂ b x.h x.i) 4 ((C.R p).lse p.g p.j) ∧
  Backward.Final D.A.ℓ H.X (statistic D.c .dot b x.h x.i) 4 ((C.R p).dot p.g p.j)

end Lachesis.Backward.Main.Compute.Logged
