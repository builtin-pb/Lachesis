import Kernels.FA4SplitContext.InputBottomProtect
import Kernels.FA4SplitContext.InputPhase

/-! # Protection of every byte below the forward statistics arrays -/
namespace Lachesis.FA4SplitContext.Tile.Input
open Front Flow Exec Bottom
open Corr.Fix.Output (atByte)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {x j : Nat}

theorem bottom (F : Frame H) (D : W15.Domains H) (G : W15.Setup H)
    (R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t) (U : H.Units)
    (C : Soft.Certified H) (K : Corr.Fix.Certified H) (hi : j<316) :
    H.X.Protected (atByte x j) (S.prog.Complete H.runs) := by
  cases zone : keep (1024+j) with
  | false => exact protect_data F D G R U hi zone x
  | true =>
    obtain ⟨small,o,ok,place⟩ := occupied (x:=x) hi zone
    exact protect_word F D G R small ok place zone
      (fun _ h => sender_defined F D G R U C K ok h)

end Lachesis.FA4SplitContext.Tile.Input
#print axioms Lachesis.FA4SplitContext.Tile.Input.bottom
#print axioms Lachesis.FA4SplitContext.Tile.Input.bottom_phase
