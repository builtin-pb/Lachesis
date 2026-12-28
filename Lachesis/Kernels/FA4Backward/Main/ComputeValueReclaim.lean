import Kernels.FA4Backward.Main.ComputeValueReduceMeet
import Kernels.FA4Backward.Main.ComputeValueReuse
import Kernels.FA4Backward.Main.ComputeValuePackedPath

/-! # Returning the high S columns from dQ to the issuer -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Exec Pulse Issuer

set_option maxHeartbeats 1300000
set_option maxRecDepth 16000

variable {S : Launches} {D : Setup S} {H : History S} {t u v : S.Thread}
  {pos : S.Thread → Nat → Nat} {n m k p i j x y z b d r c s g : Nat}
  {a e : H.E} {op : AsyncOp} {product : Product t}

def Reuse (D : Setup S) (t : S.Thread) (i k : Nat) :=
  (i+2 < work D t ∧ scoreAt (i+2) 0 ≤ k) ∨
  (i+2 = work D t ∧ dqAt D t (i+1) 0 0 ≤ k)

theorem reduce_reply (path : Load.Evidence D H pos)
    (ht : Selected D t) (hu : Active D u)
    (wu : warp u < 4) (el : lane u = leader D u)
    (rank : block u = block t+j) (hj : j < 2)
    (past : H.Present t (pos t (site D t k)))
    (late : Reuse D t i k) :
    ∃ z, Replied H pos u t ((reduceBook D u).baseAt i+8) z ∧ z < site D t k := by
  have hi : i+1 < work D t := by unfold Reuse at late; omega
  have turn := (Nat.lt_of_succ_lt hi).trans_eq (paired_work D ht.even rank hj)
  have home : Pulse.base (block u) = block t := by
    have := ht.even; unfold Pulse.base; omega
  obtain ⟨z,after,early,lt⟩ := ht.before_reuse hi late
  obtain ⟨_,before,posted⟩ := reduce_positions wu turn el
  have resp : Response H pos u t 152 i ((reduceBook D u).baseAt i+10) (at152 D t (i+1))
      .relaxed :=
    response path (reduce_ticket hu wu turn el) rfl posted ht.active home past
      (seen152 ⟨ht.role,ht.even⟩ hi) (early.trans lt)
  exact ⟨z,resp.replied path hu ht.active past before after (by omega) early lt,lt⟩

theorem from_query (path : Load.Evidence D H pos) (ht : Selected D t)
    (source : Data D H pos c r d a t (site D t m) product.x.issue)
    (dest : Data D H pos c r d e t (site D t k) op)
    (le : m ≤ dqAt D t i 1 7) (late : Reuse D t i k) : H.X.BaseCause a e := by
  obtain ⟨u,hu,cta,wu,el⟩ := elect ht.active (by decide : 0 < 16)
  have hw : warp u < 4 := by omega
  obtain ⟨z,reply,lt⟩ := reduce_reply path ht hu hw el (j:=0) cta (by decide) dest.here late
  have hi : i < work D t := by unfold Reuse at late; omega
  have step := hi.trans_eq (work_eq D cta.symm)
  have head := query_header path ht hu (j:=0) cta (by decide) hw step reply.sent (by omega)
  exact reply.prior (product:=product) path head source dest le lt

theorem return_query (path : Load.Evidence D H pos) (ht : Selected D t)
    (source : Data D H pos c r d a v ((reduceBook D v).baseAt i+2+g) .tcLd)
    (dest : Data D H pos c r d e t (site D t k) op)
    (rank : block v = block t+j) (hj : j < 2)
    (hw : warp v < 4) (hi : i < work D v) (hg : g < 2)
    (late : Reuse D t i k) : H.X.BaseCause a e := by
  obtain ⟨u,⟨same,el⟩,_⟩ := source.active.leader_unique
  have hu : Active D u := ⟨same.1.symm.trans source.active.launch⟩
  have wu : warp u < 4 := same.2.2 ▸ hw
  have hiu := hi.trans_eq (work_eq D same.2.1)
  obtain ⟨z,reply,lt⟩ := reduce_reply path ht hu wu el (same.2.1.symm.trans rank) hj dest.here late
  have edge := via_warp (reduce_cross hu wu hiu) path reply.sent (by omega)
    (t:=v) ⟨same.1.symm,same.2.1.symm,same.2.2.symm⟩
  exact reply.transfer (store:=false) path hu edge source dest (queryDrain hw hi hg)
    (reduce_positions wu hiu el).1 (by omega) (by omega) (by omega) lt

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.from_query
#print axioms Lachesis.Backward.Main.Tensor.return_query
