import Kernels.GemmListener.MultBase

/-! # Small facts for the listening warp -/

namespace Lachesis.GemmListener
open Front Flow

theorem xorBits {x y : Nat} (hx : x < 2) (hy : y < 2) : AluOp.apply (.xor 32) [x, y] = (x + y) % 2 := by
  obtain rfl | rfl : x = 0 ∨ x = 1 := by omega
  all_goals obtain rfl | rfl : y = 0 ∨ y = 1 := by omega
  all_goals rfl

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {a : Nat → Nat} {n pc m cl : Nat} {q : St} {b : Regs} {F : List Entry}

/-- What only the elected lane does, one after another, another lane passes over. -/
theorem Go.leaves (hq : q.fl = false) : ∀ {L : List Entry}, (∀ x ∈ L, x.lead = true) → Go k d t a n pc m cl q b F → Go k d t a (n + L.length) pc m cl q b (L ++ F)
  | [], _, h => h
  | x :: _, hl, h => .leave (hl x (.head _)) hq (Go.leaves hq (fun y hy => hl y (.tail _ hy)) h)

theorem loop_length {α : Type} {st : Nat → List α} {c : Nat} (h : ∀ i, (st i).length ≤ c) : ∀ {f g : Nat}, (loop st f g).length ≤ c * f
  | 0, _ => Nat.le_refl 0
  | f + 1, g => by
    rw [loop, List.length_append, Nat.mul_succ]
    have := h g; have := loop_length h (f := f) (g := g + 1); omega

theorem hear1_length {c v j g m : Nat} : (hear1 k c v j g m).length ≤ 5 := by unfold hear1; dsimp only; split <;> simp
theorem hear1_lead {c v j g m : Nat} : ∀ x ∈ hear1 k c v j g m, x.lead = true := by
  unfold hear1; dsimp only; split <;> simp

end Lachesis.GemmListener
