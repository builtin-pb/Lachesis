import Kernels.SparseAttention.MemoryUse

/-! # Iteration order of read-modify-write products

The old accumulator is read by the same unit as its replacement.
Every other conflicting pair is a pipelined pair at the same
destination, with the same shape. -/

namespace Lachesis.SparseAttention.Memory
open Front Progress Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {i j w p I h z c w' p' J m n base : Nat} {e f : H.E} {shape : Nat × Nat}
    {x y : Option AsyncOperand} {b b' acc acc' : Bool} {S T : Cursor}

def External (H : History k d) (e f : H.E) :=
  H.X.SameUnit f e → H.X.Writes e ∨ (H.X.operand? e).any (· != .acc)

theorem Use.accum (left : Use H c h z e t i w p I S (.mma base shape true) x b)
    (right : Use H c h z f t j w' p' J T (.mma base shape true) y b')
    (a : D acc x b) (g : D acc' y b')
    (wr : H.X.Writes e ∨ H.X.Writes f) (different : External H e f)
    (lt : 2*m+b.toNat < 2*n+b'.toNat)
    (order : m < n → i < j) (eq : m=n → i=j) : H.X.Cause e f := by
  have either : b = true ∨ b' = true := wr.imp left.body.writes.mp right.body.writes.mp
  have later : m < n := by
    cases Nat.lt_or_ge m n with
    | inl h => exact h
    | inr h =>
      have same : m = n := by cases b <;> cases b' <;> simp at lt <;> omega
      obtain rfl := eq same
      have old : b = false := by
        cases b <;> cases b' <;> simp at lt ⊢ <;> omega
      rcases different (right.toTensor.shared left.body) with he|he
      · cases old.symm.trans (left.body.writes.mp he)
      · rw [left.body.operand] at he
        rcases a with ⟨rfl,_⟩|⟨_,h⟩
        · cases he
        · cases old.symm.trans h
  refine left.toTensor.pipe right.toTensor left.hit right.hit (order later) ?_
  rcases a with ⟨rfl,rfl,_⟩|⟨rfl,rfl⟩ <;> rcases g with ⟨rfl,rfl,_⟩|⟨rfl,rfl⟩ <;>
    simp [pipes] at either ⊢

end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.Use.accum
