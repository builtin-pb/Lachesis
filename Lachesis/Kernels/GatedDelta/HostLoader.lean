import Kernels.GatedDelta.HostArith

/-! # The loader's peeled loop

If `v` chunks contain real rows, the ordinary loop takes the first `v-1` in pairs then, when needed, a singleton. One more iteration always takes the last real chunk. Only for odd `v` is the next, wholly padded chunk needed. Its exit test succeeds before the second pair loop.
-/

namespace Lachesis.GatedDelta
open Front Flow

/-- Counts before the last real chunk and after it, from the two ceiling divisions. -/
theorem loader_split {n : Nat} (hn : 0 < n) :
    let v := (n+63)/64
    let pairs := (v-1)/2
    0 < v ∧ 2*pairs + (if v % 2 = 0 then 1 else 0) = v-1 ∧
    2*((n+127)/128) = v + v%2 := by
  dsimp
  split <;> omega

/-- The two-real-chunk case goes straight to the singleton. -/
theorem loader_two {n f bit neg sub test : Nat} (hn : n < 2 ^ 31)
    (hf : f = n/64) (hb : bit = ind (n % 64 ≠ 0))
    (e1 : neg = AluOp.apply .selp [4294967295, 0, bit])
    (e2 : sub = AluOp.apply (.add 32) [f, 4294967294])
    (e3 : test = AluOp.apply (.setp .eq 32 false) [sub, neg]) :
    test = ind ((n + 63) / 64 = 2) := by
  rw [e3, e2, e1, hf, hb, a_sel_ind, a_add, a_eq]
  unfold ind
  split <;> split <;> split <;> omega

/-- The pair loop stops exactly at the even part of the count before the last chunk. -/
theorem loader_limit {v a stop : Nat} (hv : 0 < v) (hb : v < 2 ^ 31)
    (e1 : a = AluOp.apply (.add 32) [v, 4294967295])
    (e2 : stop = AluOp.apply (.and 32) [a, 4294967294]) :
    stop = 2 * ((v - 1) / 2) := by
  have ha : a = v - 1 := by rw [e1, a_add]; omega
  rw [e2, ha]
  exact (mask_down (n := v-1) (p := 1) (by omega) (by decide)).trans (by omega)

/-- On the odd path the quotient parity and the remainder indicator differ, so the loader issues the padded chunk. -/
theorem loader_pad {n f bit low nz parity skip : Nat} (h : (n+63)/64 < 2*((n+127)/128))
    (hf : f = n/64) (hb : bit = ind (n % 64 ≠ 0))
    (e1 : low = AluOp.apply (.and 32) [f, 1])
    (e2 : nz = AluOp.apply (.setp .ne 32 false) [low, 0])
    (e3 : parity = AluOp.apply (.xor 1) [bit, nz])
    (e4 : skip = AluOp.apply (.not 1) [parity]) : skip = 0 := by
  have lower : low = n / 64 % 2 := by rw [e1, hf]; exact a_low (k := 1) rfl (by decide)
  rw [e4, e3, e2, a_ne, lower, hb]
  by_cases hz : n % 64 = 0
  · rw [ind_zero (by omega), ind_one (by omega)]
    rfl
  · rw [ind_one hz, ind_zero (by omega)]
    rfl

/-- The masked-pair loop following the peeled odd case is unreachable. -/
theorem loader_exit {n f m bit neg add test : Nat}
    (h : (n+63)/64 < 2*((n+127)/128)) (hf : f = n/64)
    (hm : m = 2*((n+127)/128)) (hb : bit = ind (n % 64 ≠ 0))
    (e1 : neg = AluOp.apply (.not 32) [f])
    (e2 : add = AluOp.apply (.add 32) [m, neg])
    (e3 : test = AluOp.apply (.setp .eq 32 false) [add, bit]) : test = 1 := by
  rw [e3, e2, e1, a_not, a_add, a_eq, hf, hm, hb]
  apply ind_one
  unfold ind
  split <;> omega

end Lachesis.GatedDelta
