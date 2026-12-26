import Kernels.TopkMask.Contract

namespace Lachesis.TopkMask

/-! # Register arithmetic at the unroll and histogram boundaries -/

/-- Complement, then add. Used for %r12 and %r143 at K76–81. -/
theorem add_not {x y : Nat} (hy : y < x) (hx : x < 2 ^ 32) :
    AluOp.apply (.add 32) [x, AluOp.apply (.not 32) [y]] = x - 1 - y := by
  change (x + (2 ^ 32 - 1 - y % 2 ^ 32)) % 2 ^ 32 = _
  omega

/-- K486. A negative immediate undoes three quarters of the vector
stride to find this lane's first scalar shared word. -/
theorem scalar_start {t : Nat} (ht : t < 1024) :
    AluOp.apply (.madLo 32) [t, 4294967284, 1040 + 2080 + 16 * t] =
      1040 + 2080 + 4 * t := by
  change (t * 4294967284 + (1040 + 2080 + 16 * t)) % 2 ^ 32 = _
  rw [show t * 4294967284 + (1040 + 2080 + 16 * t) =
      (1040 + 2080 + 4 * t) + t * 2 ^ 32 by omega, Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt (by omega)]

/-- K245–248, K465–468 and K543–546. The high product and shift
give the quotient by three. Thus the subtraction picks the slot. -/
theorem slot_div : ∀ u < 85,
    AluOp.apply (.shr 32 false) [AluOp.apply (.mulHi 32 false) [u, 2863311531], 1] =
      u / 3 := by decide +kernel

theorem slot_rem : ∀ u < 85,
    AluOp.apply (.sub 32) [u, AluOp.apply (.mulLo 32) [u / 3, 3]] = u % 3 := by
  decide +kernel

end Lachesis.TopkMask
#print axioms Lachesis.TopkMask.slot_div
