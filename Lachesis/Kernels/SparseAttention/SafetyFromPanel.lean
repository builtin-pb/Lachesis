import Kernels.SparseAttention.SafetyPanelRelay

/-! # A subsequent input transfer or sample follows the output panel -/

namespace Lachesis.SparseAttention.Memory.Input
open Front Progress Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {s t : Thread k}
    {r p I b m n z c g B : Nat} {e y : H.E}
variable {wr : Bool}

theorem Traffic.fromPanel (O : Order H) (he : (k.prog d).Executes H.runs H.X)
    (a : Outgoing H c z e B wr) (dst : Traffic H c z y b m)
    (write : H.X.Writes e ∨ H.X.Writes y) (lt : 8*B+4+(!wr).toNat < b) :
    H.X.Cause e y := by
  have stage := a.atStage
  have low : z < 196608 := by omega
  have tgt := dst.shared low
  have ne : e ≠ y := by
    rintro rfl
    have generic := a.generic (a.writes.mp (write.elim id id))
    cases generic.symm.trans tgt.1
  obtain ⟨s,_,_,_,home,hw,vis,endAt,_,last⟩ := a.lane
  obtain ⟨⟨_,next⟩,gap,late⟩ := dst.nextPanel home vis endAt stage (by omega)
  obtain ⟨_,_,_,at_,ev,path⟩ := dst.drained O he hw home next low gap late
  exact last _ _ _ at_ ev y dst.hit tgt ne path

end Lachesis.SparseAttention.Memory.Input
#print axioms Lachesis.SparseAttention.Memory.Input.Traffic.fromPanel
