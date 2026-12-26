import Kernels.MegaMoe.Room
import Kernels.MegaMoe.Held

/-! # Where the copies and the allocation write shared memory -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-! ## Places outside a range -/

theorem outside_no {lo hi n v j c o : Nat} (h : outside lo hi n v = true) (hn : n ≤ 1024 + lo) (hj : j < n) (he : v + j = adr c o) (h1 : lo ≤ o) (h2 : o < hi) (h3 : o < smBytes) : False := by
  simp only [outside, Bool.and_eq_true, Bool.or_eq_true, ble_dec, decide_eq_true_eq] at h
  rw [adr_def] at he
  unfold smBytes at h3
  omega

/-- The copies of tokens and weights; the others copy scales. -/
def big (p : Nat) : Bool := [1518, 1583, 1625, 1665, 1777, 1817, 1857, 1897].any (Nat.beq p)
/-- What the lines that `taps` does not list write by addresses of their own: the operand, and how many bytes at most. -/
def spots' (p : Nat) : List (Src Nat × Nat) := match (line p).2 with
  | .cpBulk .cluster _ dst _ (.bytes _) _ _ _ => [(dst, 4096)]
  | .cpBulk .cluster _ dst _ _ _ _ _ => [(dst, bif big p then 16384 else 1024)]
  | .alloc a _ => [(a, 4)]
  | _ => []

theorem spots_away : ((List.range len).all fun p => (spots' p).all fun x => awayFrom 205568 205936 p ⟨x.1, x.2, true, true⟩) = true := by decide +kernel
theorem taps_small : ((List.range len).all fun p => (taps (line p).2).all fun x => Nat.ble x.n 16384) = true := by decide +kernel
/-- The number that a copy's map is the address of. -/
def mapv (p : Nat) (src : Src Nat) : Option Nat := (rd (bankAt p) src).bind mapT
def spanOk (p : Nat) (src : Src Nat) : Span Nat → Bool
  | .bytes x => ((rd (bankAt p) x).any fun t => tryAt p t fun _ _ _ _ v => Nat.ble (v % 2 ^ 32) 4096)
  | .tile [_] => (mapv p src).any fun v => big p || Nat.beq p 1522 && Nat.beq v 123040 || within [(1555, 1681), (1722, 1917)] p && Nat.beq v 128160
  | _ => false
/-- Where a lane of the epilogue keeps what it stores. -/
def at2818 (w r l : Nat) : Nat := r * 2 ^ 24 + 1024 + 10240 * ((w - 8) / 4) + ((5120 * (w % 4 / 2)) ||| (128 * (l % 8))) + 16 * ((4 * (w % 2) + l / 8) ^^^ (l % 8))
theorem held2818 : heldOk 2818 [(2819, 5395)] at2818 = true := by decide +kernel
/-- The copies: into the pair's shared memory from the device's, or out of it. -/
def bulkOk (p : Nat) : Bool := match line p with
  | (_, .cpBulk dw sw _ src sz _ cm g) => cm.isNone && !g && Nat.ble 24 p && (decide (dw = .sp .global) || decide (dw = .cluster) && decide (sw = .sp .global) && spanOk p src sz)
  | (_, .stmatrix n tr a xs) => tr && (Nat.beq n 1 || Nat.beq n 2) && Nat.ble xs.length 4 && Nat.ble 24 p && (awayFrom 205568 205936 p ⟨a, 16, false, true⟩ || within [(2819, 5395)] p && (rd (bankAt p) a).any fun t => only (ans 2818 0) t && [8, 9, 10, 11, 12, 13, 14, 15].all fun w => (List.range 2).all fun r => (List.range 32).all fun l => outside 205568 205936 16 (t.eval fun _ => at2818 w r l))
  | (_, .alloc ..) => Nat.ble 24 p
  | _ => true
theorem bulks : ((List.range len).all bulkOk) = true := by decide +kernel
theorem c1423 : constOk 123040 1423 [1572864, 3932160, 5242880, 2883584] = true := by decide +kernel
theorem c1721 : constOk 128160 1721 [2097152, 4456448, 5767168, 3407872] = true := by decide +kernel
theorem dom1423 : domOk 1423 [(1424, 1555)] = true := by decide +kernel
theorem dom1721 : domOk 1721 [(1555, 1681), (1722, 1917)] = true := by decide +kernel

end Lachesis.MegaMoe

#print axioms Lachesis.MegaMoe.spots_away
