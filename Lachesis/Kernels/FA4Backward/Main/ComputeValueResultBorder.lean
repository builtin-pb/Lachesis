import Kernels.FA4Backward.Main.ComputeValueReturns

/-! # The senders of gradient strips read the final value of each column -/

namespace Lachesis.Backward.Main.Reduction
open Front Setup Issuer
open Compute.Logged (slot)

set_option maxHeartbeats 1300000
set_option maxRecDepth 16000

variable {S : Launches} {D : Setup S} {H : History S} {pos : S.Thread → Nat → Nat}

theorem resultBorder (path : Load.Evidence D H pos) (hc : S.prog.Complete H.runs)
    {u : S.Thread} {y : Cell} {l i n : Nat} (hu : Active D u) (hy : y.Valid D.c)
    (owner : Backward.writer D.c y l = block u) (times : Times D H u y l i n) :
    ResultBorder D H u y l i := by
  intro t b h j hj rank
  obtain ⟨log,g,index,time⟩ := times
  dsimp only
  by_cases hx : y.x = .q
  · rw [ite_eq_left hx] at time ⊢
    obtain ⟨hw,stamp,_⟩ := time
    intro hm
    rw [stamp,slot,ite_eq_left hx]
    exact Tensor.query_return (r:=Strips.queryWord y/4) path hc h (Tensor.pairing h hj rank)
      hu index hw owner.symm hm
  rw [ite_eq_right hx] at time ⊢
  obtain ⟨lo,hi,stamp,_⟩ := time
  rw [stamp,slot,ite_eq_right hx]
  exact Tensor.kv_return (r:=y.i) path hc h hu index ⟨lo,hi⟩ owner.symm y.x hy.2.2.2

end Lachesis.Backward.Main.Reduction
#print axioms Lachesis.Backward.Main.Reduction.resultBorder
