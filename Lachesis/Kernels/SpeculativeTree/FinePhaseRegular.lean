import Kernels.SpeculativeTree.FinePhaseOrder
import Kernels.SpeculativeTree.FinePhaseFree

/-! # A common site and compatible opcode at each ordinal in a warp -/

namespace Lachesis.SpeculativeTree.Fine.Follow
open Front Warp

variable {S : Launches} {t : S.Thread} {n : Nat} {calls : Nat → Batch}
  {H : History S programs n calls} (Q : Follow H t)

theorem regular (ht : t.1.val%3 = 2) (i : Nat)
    (hi : i < (Q.d.plan (calls (t.1.val/3)) t).count) :
    Meet.Regular (S:=S) (sites calls t.2.1.val) t (Q.lane.recd i) := by
  intro l o a h
  obtain ⟨eq,rfl⟩ := Q.describes hi h
  obtain ⟨y,hy⟩ := Q.atSlot (Q.scheduled hi h).2
  rw [hy]
  cases e : sends (calls (t.1.val/3)) t.2.1.val (t.2.2.val/32) (Q.lane.state i).meets with
  | none => exact ⟨rfl,_,eq,rfl,fun _ => rfl⟩
  | some f => exact ⟨rfl,_,eq,rfl,fun hb => (free H ht e hb).elim⟩

end Lachesis.SpeculativeTree.Fine.Follow
