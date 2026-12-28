import Kernels.FA4Backward.Main.ComputeValueReturn
import Kernels.FA4Backward.Main.ComputeValueListens

/-! # The two credits returned after P and dS stores -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Exec Pulse Issuer
open Compute (announcement crossAt transmit_at picked_first picked_second)

set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

variable {S : Launches} {D : Setup S} {H : History S} {t u v : S.Thread}
  {pos : S.Thread → Nat → Nat} {n m k p i j x y z b d r c s : Nat}

def takeAt (D : Setup S) (t : S.Thread) (i x : Nat) :=
  if x=0 then at72 D t (i+1) else at88 D t (i+1)

def consumeAt (D : Setup S) (t : S.Thread) (i x : Nat) :=
  if x=0 then dvAt i 0 else dkAt D t i 0

theorem at_reply (path : Load.Evidence D H pos)
    (ht : Selected D t) (hu : Active D u)
    (wu : 4 ≤ warp u ∧ warp u < 12)
    (hi : i < work D u) (el : lane u = leader D u)
    (rank : block u = block t+j) (hj : j < 2)
    (past : H.Present t (pos t n))
    (late : site D t (consumeAt D t i x) ≤ n) :
    Replied H pos u t (crossAt D u i x+2) (takeAt D t i x+1) ∧
    takeAt D t i x+1 < n := by
  have turn := hi.trans_eq (paired_work D ht.even rank hj).symm
  have home : Pulse.base (block u) = block t := by
    have := ht.even; unfold Pulse.base; omega
  have exactSite := Compute.post_pair wu hi el x
  have stop : (actions D t)[takeAt D t i x+1]? = some Issuer.after ∧
      takeAt D t i x+1 < n := by
    unfold consumeAt at late
    unfold takeAt
    split
    · next yes =>
      rw [ite_eq_left yes] at late
      exact ⟨(ht.listen72 turn 0).1,(ht.listen72 turn 0).2.trans_le late⟩
    next no =>
      rw [ite_eq_right no] at late
      exact ⟨(ht.listen88 turn 0).1,(ht.listen88 turn 0).2.trans_le late⟩
  have reply : Response H pos u t (announcement x) i (crossAt D u i x+4) (takeAt D t i x)
      .relaxed := by
    rw [← transmit_at D u i x (rankSeat u)]
    unfold announcement at exactSite ⊢
    unfold takeAt
    by_cases yes : x = 0
    · simp only [ite_eq_left yes] at exactSite ⊢
      exact response path (readyP hu wu hi el) rfl exactSite ht.active home past
        (seen72 ⟨ht.role,ht.even⟩ turn) (by simp only [takeAt,ite_eq_left yes] at stop; omega)
    simp only [ite_eq_right yes] at exactSite ⊢
    exact response path (readyDS hu wu hi el) rfl exactSite ht.active home past
      (seen88 ⟨ht.role,ht.even⟩ turn) (by simp only [takeAt,ite_eq_right yes] at stop; omega)
  exact ⟨reply.replied path hu ht.active past (picked_second wu hi x) stop.1
    (by omega) (Nat.lt_succ_self _) stop.2,stop.2⟩

theorem heard_reply (path : Load.Evidence D H pos)
    (hv : Active D v) (hu : Active D u)
    (wv : 4 ≤ warp v ∧ warp v < 12) (hi : i < work D v)
    (same : SameWarp v u) (hx : x < 2)
    (past : H.Present u (pos u (crossAt D u i x + 2))) :
    Heard H pos v u (crossAt D v i x) (crossAt D u i x) := by
  have wu : 4 ≤ warp u ∧ warp u < 12 := same.2.2 ▸ wv
  have up := hi.trans_eq (work_eq D same.2.1)
  rcases (show x=0 ∨ x=1 by omega) with rfl|rfl
  · exact three path hv hu same.2.1 wv wu past (by omega)
      ⟨nofun,_,Compute.cross_gate wv hi⟩ ⟨nofun,_,Compute.cross_gate wu up⟩
      (by rw [Compute.gate_phase wv hi,Compute.gate_phase wu up])
  let f (w : S.Thread) := crossAt D w i 1
  have schedule : Meeting.Scheduled D u (Named.slot D u (f u)) 2676 f := by
    refine ⟨hu,?_⟩
    intro w sw
    have hw : 4 ≤ warp w ∧ warp w < 12 := sw.2.2 ▸ wu
    exact ⟨Compute.cross_warp hw (up.trans_eq (work_eq D sw.2.1)),
      (Compute.same_slot sw wu up).symm⟩
  exact via_warp schedule path past (by unfold f; omega)
    ⟨same.1.symm,same.2.1.symm,same.2.2.symm⟩

theorem before_replied (D : Setup S) (t : S.Thread) (i x : Nat) :
    releaseIndex D t i x < crossAt D t i x+2 := by
  by_cases hx : x=0
  · simp [releaseIndex,hx,crossAt,Compute.flushAt,Compute.beforeFlush] <;> omega
  simp [releaseIndex,hx,crossAt,Compute.flushAt,Compute.beforeFlush] <;> omega

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.at_reply
#print axioms Lachesis.Backward.Main.Tensor.heard_reply
