import Kernels.FA4Backward.Main.ComputeValueDelayPath
import Kernels.FA4Backward.Main.ComputeValuePackedPath

/-! # A score commit also orders the change of MMA accumulator shape -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Exec Pulse Issuer
open Load (statBook)

set_option maxHeartbeats 1300000
set_option maxRecDepth 16000

variable {S : Launches} {D : Setup S} {H : History S} {t : S.Thread}
  {pos : S.Thread → Nat → Nat} {n m i d r c : Nat}
  {a e : H.E} {op : AsyncOp} {product : Product t}

theorem next_score_body (path : Load.Evidence D H pos) (ht : Selected D t)
    (source : Data D H pos c r d a t (site D t m) product.x.issue)
    (dest : Data D H pos c r d e t n op) (hi : i+1 < work D t)
    (le : m ≤ scoreAt (i+1) 7) (late : site D t (dqAt D t i 0 0) ≤ n) :
    H.X.BaseCause a e := by
  obtain ⟨u,hu,cta,wu,el⟩ := elect ht.active (by decide : 4 < 16)
  have hw : 4 ≤ warp u ∧ warp u < 12 := by omega
  have step := hi.trans_eq (work_eq D cta.symm)
  obtain ⟨z,after,lo,hi',_⟩ := ht.before_query (Nat.lt_of_succ_lt hi)
  have reply := early_reply path ht hu hw el (j:=0) cta (by decide)
    step dest.here (lo.trans (hi'.trans_le late))
  have done := reply.replied path hu ht.active dest.here (early_fences hw step).2 after
    (by omega) lo (hi'.trans_le late)
  have head := stat_header path ht hu (j:=0) cta (by decide) hw step done.sent
    (x:=0) (by simp [releaseIndex])
  exact done.prior (product:=product) path head source dest le (hi'.trans_le late)

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.next_score_body
