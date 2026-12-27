import Kernels.SparseAttention.MemoryStamp
import Kernels.SparseAttention.MemoryAfter

/-! # Which phase precedes each Tensor Memory reference -/

namespace Lachesis.SparseAttention.Memory
open Front Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {i j w p I v : Nat} {S : Cursor}

def queryTime (I i : Nat) := time I + if i < 2 then 91 else 94
def scoreTime (B i : Nat) := time B + if i < 2 then 136 else 140+2*((i-2)/8)

theorem query_time : time I+91 ≤ queryTime I i ∧ queryTime I i ≤ time I+94 := by
  unfold queryTime; split <;> omega

theorem score_time (hi : i < 18) : time I+136 ≤ scoreTime I i ∧ scoreTime I i ≤ time I+142 := by
  unfold scoreTime; split <;> omega

theorem Stamp.query (hw : Issuer t) (v : Visit k t.1 0 0 (tasks k H.runs t.1) w p I) :
    Stamp H t (queryPos p i) (queryTime I i) := by
  unfold queryTime queryPos
  split
  · exact ⟨_,on_route v,_,rfl,by simp only [Bank.Cell,MbOp.offset];omega,.ropeReady hw⟩
  · exact ⟨_,on_route v,_,rfl,by simp only [Bank.Cell,MbOp.offset];omega,.qReady hw⟩

theorem Stamp.score (hw : Issuer t) (v : Visit k t.1 0 0 (tasks k H.runs t.1) w p I)
    (hj : j < tiles k w) (hi : i < 18) :
    Stamp H t (scorePos (I+j) i) (scoreTime (I+j) i) := by
  unfold scoreTime scorePos
  split
  · exact ⟨_,on_route v,_,rfl,by simp only [Bank.Cell,MbOp.offset];omega,.rotaryReady hw hj⟩
  · rw [← Nat.add_assoc (time (I+j))]
    exact ⟨_,on_route v,_,rfl,by simp only [Bank.Cell,MbOp.offset];omega,
      .mainReady hw hj (by omega)⟩

theorem Stamp.product (hw : Issuer t) (v : Visit k t.1 0 0 (tasks k H.runs t.1) w p I)
    (hj : j < tiles k w) :
    Stamp H t (block 229552 (I+j+1) i) (Job.pv k ⟨w,p,I⟩ j) :=
  ⟨_,on_route v,_,rfl,by simp only [Bank.Cell,MbOp.offset];omega,.pReady hw hj⟩

theorem Stamp.fetch (hw : wp t < 4) (visit : Visit k t.1 0 0 (tasks k H.runs t.1) w p I)
    (hj : j < tiles k w) :
    Stamp H t (block (229576+8*((I+j)%3)) ((I+j)/3+1) v) (time (I+j)+202) :=
  ⟨_,on_route visit,_,rfl,by simp only [Bank.Cell,MbOp.offset];omega,.mask hw hj⟩

theorem Stamp.received (hw : wp t < 4) (v : Visit k t.1 0 0 (tasks k H.runs t.1) w p I)
    (hj : j < tiles k w) (mark : S.mark = some (pvMark (I+j))) :
    Stamp H t S (Job.receive k ⟨w,p,I⟩ j) :=
  ⟨_,on_route v,_,mark,by simp only [Bank.Cell,MbOp.offset,pvMark];omega,.received hw hj⟩

theorem Stamp.scale (hw : wp t < 4) (v : Visit k t.1 0 0 (tasks k H.runs t.1) w p I)
    (hj : j < tiles k w) (pos : 0 < j) :
    Stamp H t (scaled (I+j) i) (Job.receive k ⟨w,p,I⟩ (j-1)) :=
  .received hw v (by omega) (by simp only [scaled,show I+j-1=I+(j-1) by omega])

theorem Stamp.finalIn (hw : wp t < 4) (v : Visit k t.1 0 0 (tasks k H.runs t.1) w p I) :
    Stamp H t (outPos t (I+tiles k w-1) true i) (Job.receive k ⟨w,p,I⟩ (tiles k w-1)) := by
  have := two_le_tiles k w
  exact .received hw v (by omega) (by simp only [outPos,show I+tiles k w-1=I+(tiles k w-1) by omega])

end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.Stamp.score
