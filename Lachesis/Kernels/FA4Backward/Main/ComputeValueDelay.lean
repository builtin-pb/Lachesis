import Kernels.FA4Backward.Main.ComputeValueReturn
import Kernels.FA4Backward.Main.ForwardEdges

/-! # The retrospective credit at +96

For every non-final query tile the credit is posted in the next
turn. Its elected lane has already read both halves of the next
score fragment and heard each lane in the same warp. -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Exec Pulse Load Compute

set_option maxHeartbeats 1400000
set_option maxRecDepth 16000

variable {S : Launches} {D : Setup S} {H : History S} {t u v : S.Thread}
  {pos : S.Thread → Nat → Nat} {n m k i j d r c g : Nat}
  {a e : H.E} {op : AsyncOp} {product : Product t}

theorem earlyDrain (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i+1 < work D t)
    (hg : g < 2) :
    Drain D t (readAt D t (i+1) 0 g) false ((statBook D t).baseAt (i+1)+5) := by
  refine ⟨⟨_,1749,by simp [readAt]; omega,le_rfl,(stat_exact D hw).get (i:=i+1) (x:=5) hi ?_⟩,
    (stat_exact D hw).get (i:=i+1) (x:=6) hi ?_⟩
  all_goals
    simp only [statBook,Compute.iteration,probabilities,a1723,a1735,a1769,Compute.prior,
      gate,Nat.succ_ne_zero,not_false_eq_true,↓reduceIte]
    rfl

theorem early_meeting (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i+1 < work D t) :
    (Main.actions D t)[(statBook D t).baseAt (i+1)+7]? = some (.warpBarrier t 1751) := by
  apply (stat_exact D hw).get (i:=i+1) (x:=7) hi
  simp only [statBook,Compute.iteration,probabilities,a1723,a1735,a1769,Compute.prior,
    gate,Nat.succ_ne_zero,not_false_eq_true,↓reduceIte]
  rfl

theorem early_cross (h : Active D t) (hw : 4 ≤ warp t ∧ warp t < 12)
    (hi : i+1 < work D t) :
    Meeting.Scheduled D t (Named.slot D t ((statBook D t).baseAt (i+1)+7)) 1751
      (fun u => (statBook D u).baseAt (i+1)+7) := by
  refine ⟨h,?_⟩
  intro u sw
  have wu : 4 ≤ warp u ∧ warp u < 12 := sw.2.2 ▸ hw
  have iu := hi.trans_eq (work_eq D sw.2.1)
  refine ⟨early_meeting wu iu,?_⟩
  have length (v : S.Thread) : 7 ≤ ((statBook D v).turn (i+1)).length := by
    change 7 ≤ (Compute.iteration D v (i+1)).length
    simp [Compute.iteration,probabilities,a1723,a1735,a1769,Compute.prior,gate] <;> omega
  have count (v : S.Thread) : Forward.meter ((statBook D v).turn (i+1)) 7 = 3 := by
    simp only [statBook,Compute.iteration,probabilities,a1723,a1735,a1769,Compute.prior,
      gate,Nat.succ_ne_zero,not_false_eq_true,↓reduceIte]
    rfl
  rw [Forward.page D u (stat_exact D wu) iu (length u),
    Forward.page D t (stat_exact D hw) hi (length t),count,count]
  exact congrArg (· + 3) (Forward.base_meter D sw .dot false (i+1)).symm

theorem early_fences (hw : 4 ≤ warp t ∧ warp t < 12) (hi : i+1 < work D t) :
    (Main.actions D t)[(statBook D t).baseAt (i+1)+8]? = some Issuer.after ∧
    (Main.actions D t)[(statBook D t).baseAt (i+1)+9]? = some (fixed Compute.tcBefore) := by
  refine ⟨(stat_exact D hw).get (i:=i+1) (x:=8) hi ?_,
    (stat_exact D hw).get (i:=i+1) (x:=9) hi ?_⟩
  all_goals
    simp only [statBook,Compute.iteration,probabilities,a1723,a1735,a1769,Compute.prior,
      gate,Nat.succ_ne_zero,not_false_eq_true,↓reduceIte]
    rfl

theorem early_reply (path : Load.Evidence D H pos)
    (ht : Issuer.Selected D t) (hu : Active D u)
    (wu : 4 ≤ warp u ∧ warp u < 12) (el : lane u = leader D u)
    (rank : block u = block t+j) (hj : j < 2)
    (hi : i+1 < work D u) (past : H.Present t (pos t n))
    (lt : at96 D t (i+1) < n) :
    Response H pos u t 96 i ((statBook D u).baseAt (i+1)+11) (at96 D t (i+1)) .relaxed := by
  have turn := hi.trans_eq (paired_work D ht.even rank hj).symm
  have home : Pulse.base (block u) = block t := by
    have := ht.even; unfold Pulse.base; omega
  have entry : (Main.actions D u)[(statBook D u).baseAt (i+1)+11]? =
      some (Compute.post96 u) := by
    apply (stat_exact D wu).get (i:=i+1) (x:=11) hi
    simp only [statBook,Compute.iteration,probabilities,a1723,a1735,a1769,Compute.prior,
      picked,gate,el,Nat.succ_ne_zero,not_false_eq_true,↓reduceIte]
    rfl
  have index : sendAt D u 96 i (rankSeat u) = (statBook D u).baseAt (i+1)+11 := by
    change _ + Pulse.send D u 96 i (rankSeat u) = _
    rw [Pulse.send,ite_eq_left hi]
    rfl
  rw [← index] at entry ⊢
  exact response path (staged hu wu (Nat.lt_of_succ_lt hi) el) rfl entry ht.active home past
    (seen96 ⟨ht.role,ht.even⟩ turn.le (Nat.zero_lt_succ _)) lt

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.early_cross
#print axioms Lachesis.Backward.Main.Tensor.early_reply
