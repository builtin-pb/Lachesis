import Proofs.Kit.Flow.Arith

/-! # Which bank holds the counts

Subtract one before reading bit one. The odd and even tags of one call give
the same answer, including when the even tag wraps. Prepare clears its
complement. Dispatch, sanitize and stage test the bit with a signed shift.
-/

namespace Lachesis.Dispatch
open Flow

def bank (x : Nat) := (x+3)/2%2

theorem bank_odd (h : Nat) : bank ((2*h+1)%2^32) = h%2 := by
  unfold bank
  omega

theorem bank_even (h : Nat) : bank ((2*h+2)%2^32) = h%2 := by
  unfold bank
  omega

theorem bank_shr (x : Nat) :
    AluOp.apply (.shr 32 true) [((x*1073741824)%2^32 + 3221225472)%2^32,31] =
      (2^32-1)*bank x := by
  have eq : ((x*1073741824)%2^32 + 3221225472)%2^32 = ((x%4+3)%4)*1073741824 := by
    omega
  rw [eq]
  unfold bank
  have bit : (x+3)/2%2 = (x%4+3)/2%2 := by omega
  rw [bit]
  have h : x%4 = 0 ∨ x%4 = 1 ∨ x%4 = 2 ∨ x%4 = 3 := by omega
  rcases h with h | h | h | h <;> rw [h] <;> decide

theorem bank_and (x : Nat) : AluOp.apply (.and 32) [(2^32-1)*bank x,8] = 8*bank x := by
  have h : bank x = 0 ∨ bank x = 1 := by unfold bank; omega
  rcases h with h | h <;> rw [h] <;> decide

theorem bank_clear (x : Nat) :
    AluOp.apply (.and 32) [2^32-1-(((x+4294967295)%2^32/2)%2^32),1] = 1-bank x := by
  rw [a_low (k := 1) (y := 1) (w := 32) rfl (by decide)]
  unfold bank
  omega

end Lachesis.Dispatch
