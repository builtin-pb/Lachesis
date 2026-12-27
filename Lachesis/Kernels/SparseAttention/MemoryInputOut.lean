import Kernels.SparseAttention.MemoryInputLast
import Kernels.SparseAttention.MemoryInputRope

/-! # Input and output stages on the same shared byte -/

namespace Lachesis.SparseAttention.Memory.Input
open Front Progress Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d}
    {B c z n m b h : Nat} {e y : H.E} {wr : Bool}

theorem Traffic.small (a : Traffic H c z e b m) : b%8 ≤ 3 := by
  cases a with
  | sample a => have := a.shape;omega
  | _ => omega

theorem Traffic.toPanel (O : Order H) (he : (k.prog d).Executes H.runs H.X)
    (F : Fences H) (a : Traffic H c z e b m) (dst : Outgoing H c z y B wr)
    (write : H.X.Writes e ∨ H.X.Writes y) (lt : b < 8*B + 4 + (!wr).toNat) :
    H.X.Cause e y := by
  have stage := dst.atStage
  have low : z < 196608 := by omega
  have ne : e ≠ y := by
    rintro rfl
    cases (a.shared low).1.symm.trans (dst.generic (dst.writes.mp (write.elim id id)))
  obtain ⟨_,w,_,I,home,_,vis,end_,⟨_,_,_,tick,ew,send⟩,_⟩ := dst.lane
  refine send e a.hit (a.shared low) ne ?_
  have := two_le_tiles k w
  have small := a.small
  have stop : b ≤ 8*B+3 := by cases wr <;> simp at lt <;> omega
  rw [show B = I + (tiles k w-1) by omega] at tick ew
  exact a.pv O he F home (on_route vis) (j := tiles k w-1) (by simp only;omega) tick ew low
    (by simp only;omega)

theorem Traffic.earlier (O : Order H) (he : (k.prog d).Executes H.runs H.X) (F : Fences H)
    (a : Traffic H c z e b m) (dst : Traffic H c z y h n)
    (write : H.X.Writes e ∨ H.X.Writes y) (lt : b < h) : H.X.Cause e y := by
  cases dst with
  | sample f => exact a.read O he F f (write.resolve_right f.noWrite) lt
  | gather f => exact a.toGather O he F f lt
  | query f => exact a.toQuery O he F f lt
  | rope f => exact a.toRope O he F f lt

end Lachesis.SparseAttention.Memory.Input
#print axioms Lachesis.SparseAttention.Memory.Input.Traffic.earlier
