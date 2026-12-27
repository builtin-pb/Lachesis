import Kernels.DeepSeekRouter.Spec
import Kernels.GemmFp4.Rounds

/-! # Bit widths at the two ends of the normalization calculation -/

namespace Lachesis.Router.Producer
open Front

private theorem bytes_lt (a : Alloc) (p n : Nat) :
    ((List.range n).map fun j =>
      ((a.init (p - a.base + j)).map Fin.val).getD 0 * 256 ^ j).sum < 256 ^ n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have h : ((a.init (p - a.base + n)).map Fin.val).getD 0 < 256 := by
      cases a.init (p - a.base + n) with
      | none => decide
      | some b => exact b.isLt
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, Nat.pow_succ', Nat.add_comm]
    exact (Nat.add_lt_add_left ih _).trans_le (by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ h)

theorem word_lt (ℓ : KLaunch) (p : Nat) : ℓ.word p < 2 ^ 32 := by
  have h (q : Option Alloc) :
      (q.map fun a => ((List.range 4).map fun j =>
        ((a.init (p - a.base + j)).map Fin.val).getD 0 * 256 ^ j).sum).getD 0 < 2 ^ 32 := by
    cases q with
    | none => exact Nat.two_pow_pos _
    | some a =>
      rw [Option.map_some, Option.getD_some, show (2 : Nat)^32 = 256^4 by decide +kernel]
      exact bytes_lt a p 4
  exact h (ℓ.allocs.find? fun a => a.base ≤ p ∧ p + 4 ≤ a.base + a.size)

theorem narrow_lt {x y : Nat} (h : Narrow x y) : y < 65536 := by
  cases he : Float.bf16.round .rn false false (Float.f32.ex false x) with
  | none =>
    simp [Narrow,AluOp.gives,AluOp.unspec,AluOp.lanes,CvtSrc.ex,cvtFtz,he] at h
    exact h.1
  | some w =>
    have hy : y = w := by
      simpa [Narrow,AluOp.gives,AluOp.unspec,AluOp.apply,AluOp.lanes,CvtSrc.ex,cvtFtz,he] using h
    exact hy.symm ▸ Static.bf16_round_lt he

end Lachesis.Router.Producer
