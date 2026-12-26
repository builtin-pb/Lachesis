import Kernels.MegaMoeEightGpus.Contract
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Blocks and places

An expert's `n` rows lie in `blk n` blocks of 192 places. A block takes `per n` rows, the last what is left; the experts' blocks lie one after another in the ring, `off N e` of them before expert `e`'s. So row `p` of expert `e` has the place `spot N e p`. With 98,304 rows on a rank at most, 559 of the ring's 640 blocks are enough: nobody goes round the ring in one call. -/

namespace Lachesis.MegaMoeEightGpus.Arith
open Finset

/-- The blocks of `n` rows (493–495). -/
def blk (n : Nat) : Nat := (n + 191) / 192
/-- The rows of a full block (496–502, 533): a multiple of 16. -/
def per (n : Nat) : Nat := max ((n + max 1 (blk n) - 1) / max 1 (blk n) + 15) 16 / 16 * 16
/-- The rows in block `b` of `n` rows. -/
def tall (n b : Nat) : Nat := min (n - b * per n) (per n)
/-- The blocks of the experts before `e`, where expert `i` has `N i` rows. -/
def off (N : Nat → Nat) (e : Nat) : Nat := ∑ i ∈ range e, blk (N i)
/-- **The place in the ring** of expert `e`'s row `p` (629). -/
def spot (N : Nat → Nat) (e p : Nat) : Nat := 192 * (off N e + p / per (N e)) + p % per (N e)
/-- What row `p` of `n` adds to its block's count (775): 1, and the last of a block all that is missing to 192. -/
def adds (n p : Nat) : Nat := if p + 1 ≠ n ∧ p % per n + 1 ≠ per n then 1 else 192 - p % per n

/-! ## The text's numbers -/

theorem blk_value {n : Nat} (h : n < 4294967105) : (n + 191) % 2 ^ 32 * 2863311531 / 2 ^ 32 / 2 ^ 7 = blk n := by unfold blk; omega
theorem most_value {n : Nat} (h : n < 4294967105) : (if (n + 191) % 2 ^ 32 < 192 then 1 else blk n) = max 1 (blk n) := by unfold blk; split <;> omega
theorem ceil_value {n : Nat} (h : n < 2147483648) : ((n + max 1 (blk n)) % 2 ^ 32 + 4294967295) % 2 ^ 32 / max 1 (blk n) = (n + max 1 (blk n) - 1) / max 1 (blk n) := by
  rw [show ((n + max 1 (blk n)) % 2 ^ 32 + 4294967295) % 2 ^ 32 = n + max 1 (blk n) - 1 by unfold blk; omega]
theorem mask16 {x : Nat} (h : x < 2 ^ 32) : x &&& 4294967280 = x / 16 * 16 := by
  rw [show (4294967280 : Nat) = (2 ^ 28 - 1) <<< 4 by decide, show x / 16 * 16 = (x >>> 4) <<< 4 by rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases h4 : 4 ≤ i
  · rw [show 4 + (i - 4) = i by omega]
    by_cases h32 : i - 4 < 28
    · simp [h4, h32]
    · simp [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by decide) (show 32 ≤ i by omega)))]
  · simp [h4]

/-! ## The rows of a block -/

theorem per_is (n : Nat) : 16 ≤ per n ∧ per n ≤ 192 ∧ 16 ∣ per n ∧ n ≤ blk n * per n := by
  unfold per
  obtain ⟨m, hm⟩ : ∃ m, m = max 1 (blk n) := ⟨_, rfl⟩
  rw [← hm]
  have h1 : n ≤ 192 * m ∧ 1 ≤ m := by unfold blk at hm; omega
  obtain ⟨c, hc⟩ : ∃ c, c = (n + m - 1) / m := ⟨_, rfl⟩
  rw [← hc]
  have h2 : c ≤ 192 := by rw [hc]; exact Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by omega))
  have h3 : n + m - 1 < m * (c + 1) := by rw [hc]; exact Nat.lt_mul_div_succ _ h1.2
  rw [Nat.mul_add, Nat.mul_one] at h3
  refine ⟨by omega, by omega, Nat.dvd_mul_left .., ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  have h4 : blk n = m := by unfold blk at *; omega
  rw [h4]
  have := Nat.mul_le_mul_left m (show c ≤ max (c + 15) 16 / 16 * 16 by omega)
  omega

/-- **Every block there is has from 1 to 192 rows**, all before it are full, and beyond them there are none. -/
theorem tall_pos {n b : Nat} : 0 < tall n b ↔ b < blk n := by
  obtain ⟨h1, h2, -, h4⟩ := per_is n
  unfold tall
  constructor
  · intro h
    by_contra hb
    have := Nat.mul_le_mul_right (per n) (not_lt.1 hb)
    omega
  · intro h
    have h5 := Nat.mul_le_mul_left b h2
    have : b * 192 < n := by unfold blk at h; omega
    omega
theorem tall_le (n b : Nat) : tall n b ≤ per n ∧ tall n b ≤ 192 := ⟨Nat.min_le_right .., (Nat.min_le_right ..).trans (per_is n).2.1⟩
/-- **Row `p` is row `p % per n` of block `p / per n`**, and these are all rows of all blocks. -/
theorem row_in {n p : Nat} (h : p < n) : p / per n < blk n ∧ p % per n < tall n (p / per n) := by
  have h1 := (per_is n).1
  have h2 := Nat.mod_lt p (show 0 < per n by omega)
  have h3 := Nat.div_add_mod' p (per n)
  have : p % per n < tall n (p / per n) := by unfold tall; omega
  exact ⟨tall_pos.1 (by omega), this⟩
theorem row_of {n b j : Nat} (h : j < tall n b) : b * per n + j < n ∧ (b * per n + j) / per n = b ∧ (b * per n + j) % per n = j := by
  have h1 := (per_is n).1
  unfold tall at h
  refine ⟨by omega, ?_, ?_⟩
  · rw [Nat.mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt (by omega), Nat.add_zero]
  · rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]

/-! ## The rows of the experts -/

/-- What is cut into pieces of lengths `f 0`, `f 1`, ... has each number in one of them, at one place. -/
theorem piece {f : Nat → Nat} : ∀ {m x : Nat}, x < ∑ i ∈ range m, f i → ∃ e < m, ∃ b < f e, x = ∑ i ∈ range e, f i + b
  | 0, x, h => by simp at h
  | m + 1, x, h => by
    rw [sum_range_succ] at h
    by_cases h1 : x < ∑ i ∈ range m, f i
    · obtain ⟨e, he, h2⟩ := piece h1; exact ⟨e, by omega, h2⟩
    · exact ⟨m, by omega, x - ∑ i ∈ range m, f i, by omega, by omega⟩
theorem sum_mono (f : Nat → Nat) {a b : Nat} (h : a ≤ b) : ∑ i ∈ range a, f i ≤ ∑ i ∈ range b, f i := sum_le_sum_of_subset (range_mono h)
theorem piece_one {f : Nat → Nat} {e e' b b' : Nat} (hb : b < f e) (hb' : b' < f e') (h : ∑ i ∈ range e, f i + b = ∑ i ∈ range e', f i + b') : e = e' ∧ b = b' := by
  have key : ∀ {e e' b b' : Nat}, b < f e → ∑ i ∈ range e, f i + b = ∑ i ∈ range e', f i + b' → ¬e < e' := fun {e e' b b'} hb h h1 => by
    have := sum_mono f (show e + 1 ≤ e' from h1)
    rw [sum_range_succ] at this; omega
  obtain rfl : e = e' := by have := key hb h; have := key hb' h.symm; omega
  exact ⟨rfl, by omega⟩

variable {N : Nat → Nat}

/-- **All blocks**: 559 at most, of the ring's 640. -/
theorem off_le (h : ∑ e ∈ range 48, N e ≤ 98304) : off N 48 ≤ 559 := by
  have : 192 * off N 48 ≤ ∑ e ∈ range 48, (N e + 191) := by
    unfold off; rw [mul_sum]; exact sum_le_sum fun e _ => by unfold blk; omega
  rw [sum_add_distrib, sum_const, card_range, smul_eq_mul] at this; omega
theorem off_mono {a b : Nat} (h : a ≤ b) : off N a ≤ off N b := sum_mono _ h
theorem off_succ (e : Nat) : off N (e + 1) = off N e + blk (N e) := sum_range_succ ..
/-- Each block is one expert's one (2853–2932, 3005–3087). -/
theorem block_of {m : Nat} (h : m < off N 48) : ∃ e < 48, ∃ b < blk (N e), m = off N e + b := piece h
theorem block_one {e e' b b' : Nat} (hb : b < blk (N e)) (hb' : b' < blk (N e')) (h : off N e + b = off N e' + b') : e = e' ∧ b = b' := piece_one hb hb' h

/-- **A row's place**: its block and its row there. -/
theorem spot_is {e p : Nat} (h : p < N e) : spot N e p / 192 = off N e + p / per (N e) ∧ spot N e p % 192 = p % per (N e) := by
  have h1 := (row_in h).2; have h2 := (tall_le (N e) (p / per (N e))).2
  unfold spot; omega
theorem spot_lt {e p : Nat} (he : e < 48) (h : p < N e) : spot N e p < 192 * off N 48 := by
  have h1 := row_in h; have h2 := (tall_le (N e) (p / per (N e))).2
  have h3 := off_succ (N := N) e
  have h4 := off_mono (N := N) (show e + 1 ≤ 48 from he)
  unfold spot; omega
/-- **No two rows have one place.** -/
theorem spot_inj {e e' p p' : Nat} (h : p < N e) (h' : p' < N e') (hs : spot N e p = spot N e' p') : e = e' ∧ p = p' := by
  have h1 := spot_is h; have h2 := spot_is h'
  rw [hs] at h1
  obtain ⟨rfl, h3⟩ := block_one (row_in h).1 (row_in h').1 (h1.1.symm.trans h2.1)
  refine ⟨rfl, ?_⟩
  rw [← Nat.div_add_mod' p (per (N e)), ← Nat.div_add_mod' p' (per (N e)), h3, ← h1.2, ← h2.2]
/-- **Below the ring's end**, so the quotients by its 122,880 places and 640 blocks are 0 (630, 643–653, 1332). -/
theorem spot_small (hN : ∑ e ∈ range 48, N e ≤ 98304) {e p : Nat} (he : e < 48) (h : p < N e) : spot N e p < 107328 := by
  have := spot_lt he h; have := off_le hN; omega
theorem ring_values {x : Nat} (h : x < 122880) : min x 840959 = x ∧ x * 22369622 / 2 ^ 32 = x / 192 ∧ x / 192 < 640 ∧ x * 559241 / 2 ^ 32 / 2 ^ 4 = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-! ## A block's count -/

theorem adds_pos {n p : Nat} (h : p < n) : 1 ≤ adds n p := by
  have := (row_in h).2; have := (tall_le n (p / per n)).2
  unfold adds; split <;> omega
/-- The rows of a block before the last add 1 each. -/
theorem adds_is {n b j : Nat} (h : j < tall n b) : adds n (b * per n + j) = if j + 1 = tall n b then 192 - j else 1 := by
  obtain ⟨h1, h2, h3⟩ := row_of h
  unfold adds; rw [h3]
  unfold tall at *
  split_ifs <;> omega
/-- **A block's rows add up to 192** (776). -/
theorem adds_sum {n b : Nat} (h : b < blk n) : ∑ j ∈ range (tall n b), adds n (b * per n + j) = 192 := by
  obtain ⟨m, hm⟩ : ∃ m, tall n b = m + 1 := ⟨tall n b - 1, by have := tall_pos.2 h; omega⟩
  rw [sum_congr rfl fun j hj => adds_is (mem_range.1 hj), hm, sum_range_succ, sum_congr rfl fun j hj => ite_eq_right (by have := mem_range.1 hj; omega)]
  have := (tall_le n b).2
  simp; omega
/-- **And no fewer of them do**: who reads 192 has every row's add. -/
theorem adds_all {n b : Nat} {J : Finset Nat} (hJ : J ⊆ range (tall n b)) (h : 192 ≤ ∑ j ∈ J, adds n (b * per n + j)) : J = range (tall n b) := by
  by_contra hne
  obtain ⟨j, h1, h2⟩ := exists_of_ssubset (hJ.ssubset_of_ne hne)
  have hj := mem_range.1 h1
  have h3 : ∑ j ∈ insert j J, adds n (b * per n + j) ≤ 192 := by
    rw [← adds_sum (tall_pos.1 (show 0 < tall n b by omega))]
    exact sum_le_sum_of_subset (insert_subset h1 hJ)
  rw [sum_insert h2] at h3
  have := adds_pos (row_of hj).1; omega

/-! ## Tiles -/

/-- **A tile of `h` rows** is read 16 rows at a time, 192 at most: through the map for 192 (1307), or the low one for as many (1314). -/
theorem pad {h : Nat} (h1 : 1 ≤ h) (h2 : h ≤ 192) : (h + 15) % 2 ^ 32 &&& 4294967280 = (h + 15) / 16 * 16 ∧ h ≤ (h + 15) / 16 * 16 ∧ (h + 15) / 16 * 16 ≤ 192 ∧
    (191 < h + 15 ∧ (h + 15) / 16 * 16 = 192 ∨ (h + 15) / 16 - 1 < 11 ∧ 2 * (8 * ((h + 15) / 16 - 1 + 1)) = (h + 15) / 16 * 16) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [mask16 (Nat.mod_lt _ (by decide)), Nat.mod_eq_of_lt (by omega)]
  all_goals omega
/-- The shared expert's rows lie as the tokens do: 192 a block, the last what is left (1187, 2691, 3192). -/
theorem shared_tall {n m : Nat} (hn : n < 2 ^ 32) (h : m < blk n) : (4294967104 * m + n) % 2 ^ 32 = n - 192 * m ∧ 1 ≤ min (n - 192 * m) 192 := by unfold blk at h; omega
end Lachesis.MegaMoeEightGpus.Arith
