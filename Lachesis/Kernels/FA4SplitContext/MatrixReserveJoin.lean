import Kernels.FA4SplitContext.MatrixReserveStatus
import Kernels.FA4SplitContext.SoftAllocation
import Kernels.FA4SplitContext.MatrixRoom

/-! # Three rounds of arrivals during allocation -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {t : S.Thread} {H : History c S p f a} {σ : Stall c S p f a}
  {i j k l n : Nat} {b : σ.E} {r : Record}

theorem entered (ht : t.1.val=1) (hw : t.2.2.val/32=12)
    (seen : ∀ u : S.Thread, u.1.val=1 → u.2.1.val=t.2.1.val → u.2.2.val/32=12 →
      Status H u) : Soft.Entered H t := by
  have second (u : S.Thread) (hu : u.1.val=1) (ux : u.2.1.val=t.2.1.val)
      (uw : u.2.2.val/32=12) := (seen u hu ux uw).2.resolve_left (by
    rintro ⟨s,hs,sx,sw,no⟩
    exact no (seen s hs (sx.trans ux) (sw.trans uw)).1.joined)
  have given : Granted H t := by
    obtain ⟨u,hu,ux,tid⟩ := W15.at_lane H ht (l:=384) (by decide)
    exact ⟨fun s hs sx sw => (seen s hs sx sw).1,
      u,hu,ux,tid,(second u hu ux (by omega)).1 tid⟩
  have third (u : S.Thread) (hu : u.1.val=1) (ux : u.2.1.val=t.2.1.val)
      (uw : u.2.2.val/32=12) := (second u hu ux uw).2.resolve_left
    (fun h => h (by unfold Granted; rw [ux]; exact given))
  refine (third t ht rfl hw).2.resolve_left ?_
  rintro ⟨s,hs,sx,sw,no⟩
  exact no (third s hs sx (sw.trans hw)).1

theorem allocated (rnd : σ.Round 1) (C : Soft.Certified σ.H) (R : Corr.Fix.Certified σ.H)
    (ht : t.1.val=1) : (Gate.phases σ.H).Filled t.2.1.val 0 := by
  refine Soft.allocated C R rnd ht ?_
  intro u hu _ uw
  refine entered hu uw ?_
  intro s hs _ sw
  exact status rnd hs sw (fun _ wait _ _ _ _ ev => room σ rnd hs wait ev)

end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.allocated
