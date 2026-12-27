import Kernels.SparseAttention.MemoryInputOut
import Kernels.SparseAttention.MemoryInputCover
import Kernels.SparseAttention.SharedO

/-! # Ranking writes relative to readers on a reused stage -/

namespace Lachesis.SparseAttention.Memory.Input
open Front Progress Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d}
    {c z n b : Nat} {e y : H.E}

theorem Use.split (a : Use H c z e b) :
    (∃ m, Traffic H c z e b m) ∨
    ∃ B wr, Outgoing H c z e B wr ∧ b = 8*B+4+(!wr).toNat := by
  cases a with
  | query a => exact .inl ⟨_,.query a⟩
  | gather a => exact .inl ⟨_,.gather a⟩
  | rope a => exact .inl ⟨_,.rope a⟩
  | sample a => exact .inl ⟨_,.sample a⟩
  | output a => exact .inr ⟨_,_,a,rfl⟩

theorem Use.present (a : Use H c z e b) :
    H.X.IsMemOp e ∧ H.X.In e (sm c z) ∧ ¬H.X.IsInit e := by
  cases a with
  | query a | gather a | rope a =>
    obtain ⟨_,_,h⟩ := a.body.head
    obtain ⟨_,unit⟩ := unitOf_some h
    exact ⟨.inr a.body.written,a.hit,by simp [IsInit,unit]⟩
  | sample a =>
    obtain ⟨_,_,_,_,read,_⟩ := a.event
    exact ⟨.inl (by rw [Reads,acc?,read];rfl),a.hit,by simp [IsInit,read]⟩
  | output a => exact a.here

theorem Use.alone (O : Order H)
    (a : Use H c z e b) (dst : Use H c z y b) (wr : H.X.Writes e) : e = y := by
  rcases a.split with ⟨_,x⟩|⟨B,l,x,eq⟩ <;> rcases dst.split with ⟨_,f⟩|⟨B',l',f,eq'⟩
  · exact x.alone O.clock f rfl wr
  · have := x.small; cases l' <;> simp at eq' <;> omega
  · have := f.small; cases l <;> simp at eq <;> omega
  · exact x.same O f (eq.symm.trans eq') wr

theorem cover (O : Order H) (he : (k.prog d).Executes H.runs H.X)
    (hz : z < 204800) (hm : H.X.IsMemOp e) (hit : H.X.In e (sm c z))
    (hi : ¬ H.X.IsInit e) : ∃ b, Use H c z e b := by
  obtain ⟨t,n,R,S,tick,a⟩ := actualShared O.clock
    (fun safe => by have := safe _ _ rfl;omega) hm hit hi
  rcases classify O he a hit hz with good|cons
  · exact good
  obtain ⟨_,_,out⟩ := outgoing O a hit hz cons
  exact ⟨_,.output out⟩

end Lachesis.SparseAttention.Memory.Input
#print axioms Lachesis.SparseAttention.Memory.Input.cover
