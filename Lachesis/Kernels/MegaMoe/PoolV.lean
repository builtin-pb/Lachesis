import Kernels.MegaMoe.PoolW
import Kernels.MegaMoe.Plain5

/-! # Which lines touch the pool, its scales and weights, and the table of origins -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

/-- The stores of a row's weight, and of its origin; the loads of either. -/
def wtSt : List Nat := [506, 773]
def owSt : List (Nat × Nat) := [(509, 0), (510, 4), (511, 8), (776, 0), (777, 4), (778, 8)]
def wtLd : List Nat := [2990, 3338, 3895, 4438]
def owLd : List (Nat × Nat) := [(4958, 0), (4965, 8), (4972, 16), (4979, 24), (4986, 32), (5103, 40), (5110, 48), (5117, 56), (5124, 64), (5131, 72), (5249, 80), (5256, 88), (5263, 96), (5270, 104), (5277, 112)]
def poolLs : List Nat := [496, 763] ++ wtSt ++ owSt.map (·.1) ++ wtLd ++ owLd.map (·.1)
/-- The bytes asked about. -/
def Pooled (o : Nat) : Prop := 155357952 ≤ o ∧ o < 155611392 ∨ 192314112 ≤ o ∧ o < 246465792

def offOk (p : Nat) : Bool := (gtaps (line p).2).isEmpty || byHand.any (Nat.beq p) || Nat.beq p 627 || poolLs.any (Nat.beq p) || Nat.ble 118 p && (((consAt (allAt facts (ranges ++ owed) p) p).any fun c => Nat.blt c.hi c.lo) ||
  (gtaps (line p).2).all fun x => Nat.ble x.2 16 && (rd (bankAt p) x.1).any fun t => (rngAt (allAt facts (ranges ++ owed) p) p [] t).any fun r => r.le ⟨1, 0, 155357952 - x.2, 1, 0⟩ || r.le ⟨1, 155611392, 192314112 - x.2, 1, 0⟩ || r.le ⟨1, 246465792, 371311872 - x.2, 1, 0⟩)
theorem offs1 : ((List.range' 0 2800).all offOk) = true := by decide +kernel
theorem offs2 : ((List.range' 2800 1700).all offOk) = true := by decide +kernel
theorem offs3 : ((List.range' 4500 1430).all offOk) = true := by decide +kernel
theorem offs_ok {p : Nat} (hp : p < len) : offOk p = true := by
  unfold len at hp
  rcases Nat.lt_or_ge p 2800 with h | h
  · exact List.all_eq_true.1 offs1 p (List.mem_range'_1.2 (by omega))
  rcases Nat.lt_or_ge p 4500 with h' | h'
  · exact List.all_eq_true.1 offs2 p (List.mem_range'_1.2 (by omega))
  · exact List.all_eq_true.1 offs3 p (List.mem_range'_1.2 (by omega))
end Lachesis.MegaMoe
