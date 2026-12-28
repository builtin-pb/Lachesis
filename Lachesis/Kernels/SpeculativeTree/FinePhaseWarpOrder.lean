import Kernels.SpeculativeTree.FinePhaseWindows
import Kernels.SpeculativeTree.FinePhaseReuse

/-! # Within the reusable warp slot the load is strictly earlier -/

namespace Lachesis.SpeculativeTree.Fine
open Front
open CoarseStage (crossing)
variable {S : Launches} {n : Nat} {calls : Nat → Batch} {H : History S programs n calls}
  {t : S.Thread} {i c j : Nat} {r s : Record} {a b : Access Location Empty .thread}

theorem Follow.loadBeforeWrite (Q : Follow H t) (ht : t.1.val%3 = 2)
    (hy : t.2.2.val = 0 → Q.d.coarse.y = Q.d.y)
    (hc : crossing (calls (t.1.val/3)) t.2.1.val = some c)
    (hi : i ≤ Q.lane.cut) (ph : H.barIndex t i = 5)
    (hr : (i,r) ∈ (Q.d.plan (calls (t.1.val/3)) t).events)
    (ha : Ev.acc a ∈ r.own.flatten) (need : Needed a)
    (hj : j ≤ Q.lane.cut) (tag : H.barIndex t j = 5)
    (hs : (j,s) ∈ (Q.d.plan (calls (t.1.val/3)) t).events)
    (hb : Sends s b) : i < j := by
  obtain ⟨lo,read⟩ := Q.warpEvent hc hi ph hr
  obtain ⟨lo',write⟩ := Q.warpEvent hc hj tag hs
  rcases read with prev|⟨k,main,eq⟩
  · have := (Q.selected ht hc prev hi ha need).1
    omega
  rcases WarpScan.mem.mp main with ⟨_,⟨rfl,rfl⟩|⟨_,_,_,rfl⟩|⟨_,_,_,rfl⟩|⟨_,rfl⟩⟩|⟨_,rfl⟩
  · rcases write with prev|⟨l,last,hj⟩
    · have stamped := Sends.reduce hc ((H.thread_lt t).2.2 ht).2 prev hb
        (fun h => Sends.coarse Q.fit.coarse (H.inputs t.1).chunks.2.2.2 hy h hb)
      obtain ⟨_,_,_,w,_⟩ := stamped
      obtain ⟨k,less,_,_,slot,_⟩ := w.before
      exact (lo'.not_ge ((less.trans slot.lt).le.trans (Nat.le_add_right _ _))).elim
    rcases WarpScan.mem.mp last with ⟨_,⟨_,rfl⟩|⟨_,_,_,rfl⟩|⟨_,_,_,rfl⟩|⟨rfl,rfl⟩⟩|⟨_,rfl⟩
    · exact hb.read.elim
    · exact hb.ballot.elim
    · exact hb.ballot.elim
    · omega
    exact hb.barrier.elim
  · exact (need.ballot ha).elim
  · exact (need.ballot ha).elim
  · exact (need.write ha).elim
  exact (need.barrier ha).elim

end Lachesis.SpeculativeTree.Fine
