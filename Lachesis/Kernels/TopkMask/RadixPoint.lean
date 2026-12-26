import Kernels.TopkMask.RadixCrew
import Kernels.TopkMask.RadixEdges

/-! # Intervals where a scan or pivot word is live

The setup store is before barrier one. The final pivot load is
before barrier 104. The digits cover the intermediate levels, with
their local numbering shifted by the setup and previous passes. -/

namespace Lachesis.TopkMask.Radix.Crew
open Front

variable {S : Launches} {H : History S} {T : ∀ t, H.Trace t}
  {κ : Fin S.launches.length} {c i : Nat}

inductive Point (A : Crew T κ c i) (j : Nat) : Nat → H.E → Ev (Option Nat × Loc) → Prop
  | setup {e x} (h : (A.body j).SetupAt 348 e x) : Point A j 1 e x
  | digit {d b pc e x} (h : (A.body j).At d b pc e x) : Point A j (4+25*d+b) e x
  | pivot {e x} (h : (A.body j).MaskAt 585 e x) : Point A j 104 e x

def Between (A : Crew T κ c i) : Prop :=
  ∀ {j u start stop o n : Nat} {E R : H.E} {target : Op Empty .thread},
    j < 1024 → u < 1024 → o < 2080 → o % 4 = 0 → start < stop →
    A.Point j start E (.acc ⟨Lane.sharedWord (A.thread j) o,.write .weak n⟩) →
    A.Point u stop R (.acc ⟨Lane.sharedWord (A.thread u) o,target⟩) →
    ∀ f, H.X.Writes f → H.X.Overlap f R → ¬H.X.IsInit f → f ≠ E → f ≠ R →
      H.X.Cause f E ∨ H.X.Cause R f ∨
      ∃ v < 1024, ∃ m, start ≤ m ∧ m ≤ stop ∧ ∃ op : Op Empty .thread, op.writes ∧
        A.Point v m f (.acc ⟨Lane.sharedWord (A.thread v) o,op⟩)

end Lachesis.TopkMask.Radix.Crew
