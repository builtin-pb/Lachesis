import Proofs.Kit.Flow.Arith

/-! # The fast division of a slot number by eight

For x in [0,2048), mul.hi of x and the signed multiplier -2^31+1
represents floor(x/2)-x. The following addition recovers floor(x/2),
a nonnegative value. Arithmetic right shift by two finishes the quotient. -/

namespace Lachesis.Router.Cluster
open Flow

def highWord (x : Nat) := AluOp.apply (.mulHi 32 true) [0x80000001,x]

theorem recoverHalf {x : Nat} (hx : x < 2048) :
    AluOp.apply (.add 32) [highWord x,x] = x/2 := by
  rw [a_add]
  change (ofInt 32 (toInt 32 0x80000001 * toInt 32 x / 2^32) + x) % 2^32 = x/2
  rw [show toInt 32 0x80000001 = -2147483647 from rfl,toInt_small (by omega)]
  have div : ((-2147483647 : Int) * x) / 2^32 = ↑(x/2) - (x : Int) := by omega
  rw [div]
  unfold ofInt
  omega

theorem divide8 {x : Nat} (hx : x < 2048) :
    AluOp.apply (.shr 32 true) [x/2,2] = x/8 := by
  change ofInt 32 (toInt 32 (x/2) / 4) = x/8
  rw [toInt_small (by omega)]
  unfold ofInt
  omega

theorem signZero {x : Nat} (hx : x < 2048) :
    AluOp.apply (.shr 32 false) [x/2,31] = 0 := by
  rw [a_shr_div (P := 2147483648) rfl]
  omega

theorem timesFour {x : Nat} (hx : x < 2^31) :
    AluOp.apply (.mulWide 32 true) [x,4] = 4*x := by
  change ofInt 64 (toInt 32 x * toInt 32 4) = 4*x
  rw [toInt_small hx,show toInt 32 4 = 4 from rfl]
  unfold ofInt
  omega

end Lachesis.Router.Cluster
