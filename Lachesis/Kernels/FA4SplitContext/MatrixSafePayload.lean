import Kernels.FA4SplitContext.MatrixLifetimeSource
import Kernels.FA4SplitContext.CorrChainBits
import Proofs.Kit.ByLocation

/-! # Read and write facts local to one asynchronous access -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow Exec Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {s z : State} {r : Record}
  {x i j k m n q pc row col : Nat} {o : Offer} {ins : Offers}
  {e w d : H.E} {y : Ev Location}

namespace Seat
variable {b : Access Location H.E .unit}

theorem payload (F : Frame H) (fed : H.X.Fed)
    (ev : H.X.ev e=.unit d b) (hit : H.X.In e (some 1,.cell x row col)) :
    ∀ op ∈ H.X.acc? e, op.2.defined := by
  intro op hop
  simp only [acc?,ev,Option.mem_def,Option.some.injEq] at hop
  subst op
  obtain ⟨t,i,r,y,ht,issue,hr,raw,pure⟩ := recover ev hit
  obtain ⟨s,z,pos,next⟩ := Gate.standing F ht issue hr raw.noisy
  have written := pure (origin H ht (Gate.limit pos.body H ht next) next)
  by_cases wr : b.op.writes
  · obtain ⟨v,eq⟩ := written wr
    rw [eq];rfl
  obtain ⟨fp,op⟩ := b
  cases op with
  | read s u v =>
    cases u
    obtain ⟨n,eq⟩ := fed.value H.ok (r:=e) (by rw [Exec.Reads,acc?,ev];rfl) (by rw [obj,acc?,ev];rfl)
    have : v=.num n := by rw [rv,acc?,ev] at eq; exact eq
    subst v
    rfl
  | _ => exact (wr rfl).elim

theorem local_unit (F : Frame H) (ev : H.X.ev e=.unit d b)
    (hit : H.X.In e (some 1,.cell x row col)) :
    H.X.originCta e = H.X.home (some 1,.cell x row col) := by
  obtain ⟨_,_,_,t,i,ht,rfl,role⟩ := source F ev hit
  obtain ⟨_,_,_,_,_,_,_,_,home,_⟩ := H.graph
  rw [originCta,ev]
  rcases role with ⟨_,_,issue,_⟩|⟨_,_,_,_,issue⟩ <;>
    simp only [ctaOf,thOf,issue,Option.map_some,Option.getD_some,H.cta_location,ht,home] <;> rfl

end Seat
end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.Seat.payload
