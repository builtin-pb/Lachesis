import Kernels.SparseAttention.SharedPWord
import Kernels.SparseAttention.SharedPSource
import Kernels.SparseAttention.MemoryRelease
import Kernels.SparseAttention.MmaProfileRank

/-! # The P buffer alternates one write and multiple reads per byte -/

namespace Lachesis.SparseAttention.Memory.Publication
open Front Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {i j a u w p I c z n : Nat} {x : H.E}

structure Place (H : History k d) (t : Thread k) (w p I j c z : Nat) (x : H.E) : Prop where
  visit : Visit k t.1 0 0 (tasks k H.runs t.1) w p I
  tile : j < tiles k w
  hit : H.X.In x (sm c z)

structure Write (H : History k d) (t : Thread k) (i w p I j a c z : Nat) (x : H.E) :
    Prop extends Place H t w p I j c z x where
  lane : wp t < 4
  part : a < 4
  word : Word H t i c z a x
  prior : Prior H t i (powerPos t (I+j) j a)

structure Load (H : History k d) (t : Thread k) (i w p I j a u c z : Nat) (x : H.E) :
    Prop extends Place H t w p I j c z x where
  issuer : Issuer t
  cta : t.1.val = c
  source : Source H t i u x
  prior : Prior H t i (block 229552 (I+j+1) (2*a+u))
  enter : Entered H t i (block 229552 (I+j+1) (2*a+u))

inductive Use (H : History k d) (c z : Nat) : H.E → Nat → Prop
  | write {t : Thread k} {i w p I j a : Nat} {x : H.E} (sender : Write H t i w p I j a c z x) : Use H c z x (2*(I+j))
  | load {t : Thread k} {i w p I j a u : Nat} {x : H.E} (receiver : Load H t i w p I j a u c z x) : Use H c z x (2*(I+j)+1)

theorem Load.readOnly (l : Load H t i w p I j a u c z x) : ¬H.X.Writes x := by
  obtain ⟨_,_,_,_,e,_⟩ := l.source.event
  simp [Exec.Writes,Exec.acc?,e,Op.writes]

theorem Use.present (v : Use H c z x n) :
    H.X.IsMemOp x ∧ H.X.In x (sm c z) ∧ ¬H.X.IsInit x := by
  cases v with
  | write s =>
    obtain ⟨_,_,e⟩ := s.word.event
    exact ⟨.inr (by simp [Exec.Writes,Exec.acc?,e,Op.writes]),s.hit,
      by simp [Exec.IsInit,e]⟩
  | load l =>
    obtain ⟨_,_,_,_,e,_⟩ := l.source.event
    exact ⟨.inl (by rw [Exec.Reads,Exec.acc?,e]; rfl),l.hit,
      by simp [Exec.IsInit,e]⟩

def whenWritten (B j : Nat) := time B + if j = 0 then 208 else 211

theorem Write.stamp (s : Write H t i w p I j a c z x) :
    Stamp H t (powerPos t (I+j) j a) (whenWritten (I+j) j) := by
  have := s.tile
  unfold whenWritten
  split
  · exact ⟨_,on_route s.visit,masksDone t (I+j),by unfold powerPos; rw [if_pos (by assumption)],
      by simp only [Bank.Cell,MbOp.offset,masksDone]; omega,.masked s.lane s.tile⟩
  · have pos : 0 < j := by omega
    have r := Stamp.received (H := H) (S := powerPos t (I+j) j a) s.lane s.visit
      (j := j-1) (by omega) (by simp only [powerPos,if_neg pos.ne',show I+j-1=I+(j-1) by omega])
    simp only [Job.receive,if_neg (show j-1+1 ≠ tiles k w by omega),show I+(j-1)+1=I+j by omega] at r
    exact r

theorem Load.stamp (l : Load H t i w p I j a u c z x) :
    Stamp H t (block 229552 (I+j+1) (2*a+u)) (Job.pv k ⟨w,p,I⟩ j) :=
  .product l.issuer l.visit l.tile

end Lachesis.SparseAttention.Memory.Publication
#print axioms Lachesis.SparseAttention.Memory.Publication.Write.stamp
