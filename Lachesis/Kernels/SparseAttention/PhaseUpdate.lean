import Kernels.SparseAttention.Execution

namespace Lachesis.SparseAttention
open Front Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {e : H.E} {c p : Nat}

theorem History.updating (mb : H.X.mbUpdate e) :
    H.X.Reads e ∧ H.X.Writes e ∧ H.X.obj e := by
  unfold Exec.mbUpdate Exec.upd? at mb
  unfold Reads Writes Exec.obj
  cases hx : H.X.acc? e with
  | none => simp_all
  | some x =>
    rcases x with ⟨pf,op⟩
    rw [hx] at mb
    cases op <;> simp at mb
    rcases mb with ⟨_,_,rfl⟩|rfl <;> exact ⟨rfl,by split <;> trivial,rfl⟩

end Lachesis.SparseAttention
