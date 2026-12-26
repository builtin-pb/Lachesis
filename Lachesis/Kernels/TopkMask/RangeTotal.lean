import Kernels.TopkMask.RangeSlot
import Kernels.TopkMask.EdgeClock
import Kernels.TopkMask.Reached

/-! # The closing barrier follows the last shared access

The final output loop touches only the two global arrays. Thus at
any shared access in the tail at most six meetings have happened,
including the five shuffles. -/

namespace Lachesis.TopkMask.Radix.Row
open Front Exec Lane
variable {S : Launches} {H : History S} {t : S.Thread} {T : H.Trace t}
    {i pc o : Nat} {e : H.E} {op : Op Empty .thread} {r : Row T i}

theorem MaskAt.before_totals (a : r.MaskAt pc e (.acc ⟨sharedWord t o,op⟩)) :
    weight (r.last.take a.j) ≤ 6 ∧ Quiet a.z := by
  have head : SharedHead t (.acc ⟨sharedWord t o,op⟩) smem o := rfl
  have mem := List.mem_of_getElem? a.hit
  constructor
  · obtain ⟨y,p,u,q,steps,extra,w,v,_,_,_,eq⟩ := r.mask
    let m := (T.seq.atRow i).meets+104
    let pre := opening t y ++ Bar.item t Site.pivot m u ++ loads t q ++ steps ++ extra
    have le : a.j ≤ pre.length := by
      by_contra! lt
      have hit := a.hit
      rw [eq,List.getElem?_append_right (by
        rw [List.length_append]
        exact lt)] at hit
      exact head.outputs (Lane.outputs t _ _ _ v) (List.mem_of_getElem? hit) a.own
    have h := weight.mask r.mask
    rw [eq,weight.append,weight.append,weight.bar] at h
    have len : weight pre ≤ 6 := by unfold pre m; omega
    rw [eq,List.append_assoc,List.take_append_of_le_length le]
    have hm : weight (pre.take a.j) ≤ weight (pre.take pre.length) := weight.take_mono pre le
    rw [List.take_length] at hm
    exact hm.trans len
  · let f (p : Nat) := Sites.selectPC (p - (T.seq.atRow i).meets)
    have tag : Tagged t f r.last := by
      apply r.mask.tagged
      · unfold f; rw [Nat.add_sub_cancel_left]; rfl
      · intro j hj
        unfold f
        rw [show (T.seq.atRow i).meets+104+1+j-(T.seq.atRow i).meets = 104+1+j by omega]
        exact Sites.shuffle_pc j hj
      · unfold f
        rw [show (T.seq.atRow i).meets+104+6-(T.seq.atRow i).meets = 110 by omega]
        rfl
    intro _ _ _ own special
    obtain ⟨_,_,hm⟩ := tag mem own special
    exact head.meeting hm a.own

end Lachesis.TopkMask.Radix.Row
#print axioms Lachesis.TopkMask.Radix.Row.MaskAt.before_totals
