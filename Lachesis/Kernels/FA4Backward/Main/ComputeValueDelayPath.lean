import Kernels.FA4Backward.Main.ComputeValueDelay
import Kernels.FA4Backward.Main.ComputeValueReuse

/-! # Reusing the upper score columns for the previous tile's dQ -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Exec Pulse Issuer
open Load (statBook)

set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

variable {S : Launches} {D : Setup S} {H : History S} {t u v : S.Thread}
  {pos : S.Thread → Nat → Nat} {n m k p i j x y z d r c g : Nat}
  {a e : H.E} {op : AsyncOp} {product : Product t}

theorem next_score_read (path : Load.Evidence D H pos) (ht : Selected D t)
    (source : Data D H pos c r d a v (readAt D v (i+1) 0 g) .tcLd)
    (dest : Data D H pos c r d e t n op)
    (rank : block v = block t+j) (hj : j < 2)
    (wv : 4 ≤ warp v ∧ warp v < 12) (hi : i+1 < work D v) (hg : g < 2)
    (late : site D t (dqAt D t i 0 0) ≤ n) : H.X.BaseCause a e := by
  obtain ⟨u,⟨same,el⟩,_⟩ := source.active.leader_unique
  have hu : Active D u := ⟨same.1.symm.trans source.active.launch⟩
  have wu : 4 ≤ warp u ∧ warp u < 12 := same.2.2 ▸ wv
  have turn := hi.trans_eq (paired_work D ht.even rank hj).symm
  obtain ⟨z,after,lo,hi',_⟩ := ht.before_query (Nat.lt_of_succ_lt turn)
  have reply := early_reply path ht hu wu el (same.2.1.symm.trans rank)
    hj (hi.trans_eq (work_eq D same.2.1)) dest.here (lo.trans (hi'.trans_le late))
  obtain ⟨entry,before⟩ := early_fences wu (hi.trans_eq (work_eq D same.2.1))
  have done := reply.replied path hu ht.active dest.here before after
    (by omega) lo (hi'.trans_le late)
  have edge := via_warp (early_cross hu wu (hi.trans_eq (work_eq D same.2.1)))
    path done.sent (by omega) (t:=v) ⟨same.1.symm,same.2.1.symm,same.2.2.symm⟩
  exact done.transfer (store:=false) path hu edge source dest (earlyDrain wv hi hg) entry
    (by omega) (by omega) (by omega) (hi'.trans_le late)

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.next_score_read
