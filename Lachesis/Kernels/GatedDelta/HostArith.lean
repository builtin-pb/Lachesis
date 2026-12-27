import Kernels.GatedDelta.Host
import Proofs.Kit.Flow.Arith

/-! # Arithmetic common to the six role loops

The multiplier and two shifts are the CuTe divider as in FA4Causal.Tile. Here a divider may be specified only up to the last task or the last prompt.
-/

namespace Lachesis.GatedDelta
open Front Flow

/-- The byte loaded into a half register is unchanged by widening it. -/
theorem cvt_field {a o s : Nat} (e : s = AluOp.apply (.cvt 32 16 false) [a.field o 1]) : s = a.field o 1 := by
  have : a.field o 1 < 256 := Nat.mod_lt _ (by decide)
  rw [e, a_cvt]; omega

/-- The five lines of a division by `D`. The factors of the first stand in either order. -/
theorem Divides.quot {a D N n s1 s2 m u v w r : Nat} (hD : Divides a D N) (hn : n < N) (h32 : n < 2 ^ 32) (h1 : s1 = a.field 8 1) (h2 : s2 = a.field 9 1)
    (e1 : m = AluOp.apply (.mulHi 32 false) [n, a.field 4 4] ∨ m = AluOp.apply (.mulHi 32 false) [a.field 4 4, n]) (e2 : u = AluOp.apply (.sub 32) [n, m]) (e3 : v = AluOp.apply (.shr 32 false) [u, s1])
    (e4 : w = AluOp.apply (.add 32) [v, m]) (e5 : r = AluOp.apply (.shr 32 false) [w, s2]) : r = n / D := by
  obtain ⟨-, h⟩ := hD
  have h := h n hn
  have hm4 : a.field 4 4 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have b1 : a.field 8 1 < 256 := Nat.mod_lt _ (by decide)
  have b2 : a.field 9 1 < 256 := Nat.mod_lt _ (by decide)
  generalize a.field 4 4 = M at *
  have hm : m = n * M / 2 ^ 32 := by
    have key : ∀ x y : Nat, x < 2 ^ 32 → y < 2 ^ 32 → AluOp.apply (.mulHi 32 false) [x, y] = x * y / 2 ^ 32 := fun x y hx hy => by
      change ofInt 32 (((x % 2 ^ 32 * (y % 2 ^ 32) : Nat) : Int) / 2 ^ 32) = _
      rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, show ((x * y : Nat) : Int) / 2 ^ 32 = ((x * y / 2 ^ 32 : Nat) : Int) by push_cast; rfl]
      refine ofInt_nat (Nat.div_lt_of_lt_mul (Nat.mul_lt_mul_of_lt_of_lt hx hy))
    rcases e1 with e | e
    · rw [e, key _ _ (by omega) hm4]
    · rw [e, key _ _ hm4 (by omega), Nat.mul_comm]
  have mn : n * M / 2 ^ 32 ≤ n := Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hm4.le)
  have shr : ∀ x s : Nat, x < 2 ^ 32 → s < 256 → AluOp.apply (.shr 32 false) [x, s] = x / 2 ^ s := fun x s hx hs => by
    rw [a_shr_div (P := 2 ^ Nat.min s 32) (by rw [Nat.mod_eq_of_lt (by omega)]), Nat.mod_eq_of_lt hx]
    rcases Nat.le_total s 32 with hs | hs
    · rw [show Nat.min s 32 = s from Nat.min_eq_left hs]
    · rw [show Nat.min s 32 = 32 from Nat.min_eq_right hs, Nat.div_eq_of_lt hx, Nat.div_eq_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) hs))]
  generalize n * M / 2 ^ 32 = hi at *
  subst hm
  have hv : v = (n - m) / 2 ^ a.field 8 1 := by rw [e3, h1, e2, a_sub_nat mn (by omega), shr _ _ (by omega) b1]
  have hle : v ≤ n - m := hv ▸ Nat.div_le_self _ _
  rw [e5, e4, a_add, Nat.mod_eq_of_lt (by omega), h2, shr _ _ (by omega) b2, hv, Nat.add_comm]
  exact h

theorem Divides.remainder {a D N n q p r : Nat} (hD : Divides a D N) (hn : n < 2 ^ 32)
    (hq : q = n / D) (e1 : p = AluOp.apply (.mulLo 32) [q, a.field 0 4])
    (e2 : r = AluOp.apply (.sub 32) [n, p]) : r = n % D := by
  have := Nat.div_add_mod n D
  rw [e1, a_mul, hq, hD.1, Nat.mul_comm, Nat.mod_eq_of_lt (by omega)] at e2
  rw [e2, a_sub_nat (by omega) hn]
  omega

/-- The input to the second divider is already a valid prompt index. -/
theorem Setup.second {k : KLaunch} {d : KDecoded} (s : Setup k d) {c i n : Nat}
    (hc : c < k.nctas) (hi : i < tasks k c) (hn : n = task k c i / 32) :
    n < B k ∧ n / B k = 0 ∧ n % B k = seqNo k c i := by
  have lt : n < B k := hn ▸ s.seq_lt hc hi
  exact ⟨lt, Nat.div_eq_of_lt lt, (Nat.mod_eq_of_lt lt).trans hn⟩

theorem Setup.rowCount {k : KLaunch} {d : KDecoded} (s : Setup k d) {b : Nat} (hb : b < B k) :
    AluOp.apply (.sub 32) [start k (b+1), start k b] = rows k b :=
  a_sub_nat (s.host.rising b hb).le (by have := s.start_le (b := b+1) hb; have := s.total_le; omega)

theorem signed_nat {n : Nat} (hn : n < 2 ^ 31) : toInt 32 n = n := by
  unfold toInt
  split <;> omega

theorem sar_nat {n p : Nat} (hn : n < 2 ^ 31) (hp : p < 32) :
    AluOp.apply (.shr 32 true) [n, p] = n / 2 ^ p := by
  change ofInt 32 (toInt 32 n / 2 ^ Nat.min (p % 2 ^ 32) 32) = _
  rw [signed_nat hn, Nat.mod_eq_of_lt (by omega), show Nat.min p 32 = p from Nat.min_eq_left hp.le]
  rw [show (n : Int) / 2 ^ p = ((n / 2 ^ p : Nat) : Int) by push_cast; rfl]
  exact ofInt_nat (by have := Nat.div_le_self n (2 ^ p); omega)

/-- The mask used by both ceiling divisions and by the loader's peeled loop. -/
theorem mask_down {n p : Nat} (hn : n < 2 ^ 32) (hp : p ≤ 32) :
    AluOp.apply (.and 32) [n, (2 ^ (32 - p) - 1) * 2 ^ p] = n / 2 ^ p * 2 ^ p := by
  have h : n &&& ((2 ^ (32 - p) - 1) * 2 ^ p) = n / 2 ^ p * 2 ^ p := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow,
      Nat.testBit_two_pow_sub_one, Nat.testBit_div_two_pow]
    by_cases hpi : p ≤ i
    · by_cases hi : i < 32
      · simp [hpi, show i - p < 32 - p by omega, Nat.sub_add_cancel hpi]
      · simp [hpi, Nat.sub_add_cancel hpi,
          Nat.testBit_lt_two_pow (lt_of_lt_of_le hn (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hi)))]
    · simp [hpi]
  rw [a_and (by rw [h]; exact lt_of_le_of_lt (Nat.div_mul_le_self n _) hn), h]

/-- For p = 6 this counts real chunks. For p = 7 it counts pairs. -/
theorem ceil_count {n p a u s r l t b c i o : Nat} (hn : n < 2 ^ 31) (hp : p = 6 ∨ p = 7)
    (e1 : a = AluOp.apply (.shr 32 true) [n, 31])
    (e2 : u = AluOp.apply (.shr 32 false) [a, 32 - p])
    (e3 : s = AluOp.apply (.add 32) [n, u])
    (e4 : r = AluOp.apply (.shr 32 true) [s, p])
    (e5 : l = AluOp.apply (.and 32) [s, (2 ^ (32 - p) - 1) * 2 ^ p])
    (e6 : t = AluOp.apply (.setp .ne 32 false) [n, l])
    (e7 : b = AluOp.apply (.setp .gt 32 true) [n, 4294967295])
    (e8 : c = AluOp.apply (.and 1) [b, t])
    (e9 : i = AluOp.apply .selp [1, 0, c])
    (e10 : o = AluOp.apply (.add 32) [r, i]) :
    r = n / 2 ^ p ∧ c = ind (n % 2 ^ p ≠ 0) ∧ i = c ∧ o = (n + (2 ^ p - 1)) / 2 ^ p := by
  have hp' : p < 32 := by omega
  have hu : u = 0 := by
    rw [e2, e1, sar_nat hn (by decide), Nat.div_eq_of_lt hn]
    rcases hp with rfl | rfl <;> rfl
  have hs : s = n := by rw [e3, hu, a_add]; omega
  rw [hs, sar_nat hn hp'] at e4
  rw [hs, mask_down (by omega) hp'.le] at e5
  rw [a_gts, signed_nat hn, show toInt 32 4294967295 = -1 by decide, ind_one (by omega)] at e7
  have ht : t = ind (n % 2 ^ p ≠ 0) := by
    rw [e6, a_ne, e5]
    unfold ind
    rcases hp with rfl | rfl <;> split <;> split <;> omega
  have hc : c = ind (n % 2 ^ p ≠ 0) := by
    rw [e8, e7, ht]
    unfold ind
    split <;> rfl
  have hi : i = c := by rw [e9, hc, a_sel_ind]; rfl
  refine ⟨e4, hc, hi, ?_⟩
  rw [e10, e4, hi, hc, a_add]
  unfold ind
  rcases hp with rfl | rfl <;> split <;> omega

end Lachesis.GatedDelta
