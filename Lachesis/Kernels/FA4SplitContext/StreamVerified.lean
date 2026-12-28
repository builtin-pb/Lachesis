import Kernels.FA4SplitContext.StreamCompleted
import Kernels.FA4SplitContext.StreamAccess
import Kernels.FA4SplitContext.InputHealth
import Kernels.FA4SplitContext.CombineCertificate
import Kernels.FA4SplitContext.PrepareHealth
import Kernels.FA4SplitContext.FVisitLane
import Kernels.FA4SplitContext.Units

/-! # The information obtained from a prefix of each thread's run -/
namespace Lachesis.FA4SplitContext
open Front Exec
open Dispatch (Location)
variable {c : Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t u : S.Thread} {w r d e : H.E} {l : Location} {x j : Nat}

structure Verification (H : History c S p f a) : Prop where
  full : S.prog.Executes H.runs H.X
  all : ∀ t, H.Present t
  F : Frame H
  U : H.Units
  E : W15.Election H
  D : W15.Domains H
  G : W15.Setup H
  R : ∀ t : S.Thread, t.1.val=1 → Corr.Receipt H t
  C : Soft.Certified H
  K : Corr.Fix.Certified H

namespace Verification

theorem of_election (full : S.prog.Executes H.runs H.X) (E : W15.Election H) : Verification H := by
  have all : ∀ t, H.Present t := fun _ _ _ _ _ h => full.own_event h
  have F := Frame.whole all
  have U := H.units full
  obtain ⟨G,D,R⟩ := W15.inputs F E
  obtain ⟨C,K⟩ := History.forward_traces F D G R U (.inl all) (.inr all)
  exact ⟨full,all,F,U,E,D,G,R,C,K⟩

variable (V : Verification H)
include V

theorem supply : Combine.Supply H := History.supplied V.F V.D V.R V.K

theorem health (t : S.Thread) :
    (H.runs t).length ≤ 479281 ∧ ∀ (e : H.E) q k, H.X.ev e ≠ .own t q k .fail := by
  rcases H.three t with ht|ht|ht
  · exact (Prepare.health V.F ht (V.all t)).imp_left (fun h => by omega)
  · by_cases warp : t.2.2.val/32=15
    · exact (W15.health V.F V.D V.G ht warp (V.all t)).imp_left (fun h => by omega)
    have := (Tile.limits H ht).2
    exact Tile.Input.health V.F V.D V.G V.R V.C V.K V.U V.all ht (by omega)
  exact (Combine.health V.F V.supply V.U ht (V.all t)).imp_left (fun h => by omega)

end Verification
end Lachesis.FA4SplitContext
#print axioms Lachesis.FA4SplitContext.Verification.health
