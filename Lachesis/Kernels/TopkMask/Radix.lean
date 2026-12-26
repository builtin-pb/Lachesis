import Kernels.TopkMask.Spec

/-! # Selecting a word one byte at a time

A prefix occupies a half-open interval of keys. The residual rank counts
from its upper end. At any scan distance, even next to the last bin, the
partial sum counts a subinterval. All counts retain multiplicities. -/

namespace Lachesis.TopkMask.Radix

variable {size n d p m t u w : Nat} {x : Nat → Nat}

theorem key_lt (v : Nat) : key v < 2 ^ 32 := by
  unfold key
  split <;> omega

/-- The inverse permutation at K788–791. -/
def unkey (v : Nat) : Nat :=
  if v < 2 ^ 31 then 2 ^ 32 - 1 - v else v - 2 ^ 31

theorem unkey_key {v : Nat} (hv : v < 2 ^ 32) : unkey (key v) = v := by
  unfold key unkey
  split_ifs <;> omega

theorem key_unkey {v : Nat} (hv : v < 2 ^ 32) : key (unkey v) = v := by
  unfold key unkey
  split_ifs <;> omega

def atLeast (size : Nat) (x : Nat → Nat) (lo : Nat) : Nat :=
  ((List.range size).filter fun i => lo ≤ key (x i)).length

/-- Left boundary of bin t within the current prefix, clipped at bin 256. -/
def cut (d p t : Nat) := p + min t 256 * 2 ^ (24 - 8 * d)

/-- The scan entry of thread t just before the addition at distance w.
At distance 1 this is the original histogram, at distance 256 the suffix. -/
def window (size : Nat) (x : Nat → Nat) (d p t w : Nat) : Nat :=
  ((List.range size).filter fun i =>
    cut d p t ≤ key (x i) ∧ key (x i) < cut d p (t + w)).length

def suffix (size : Nat) (x : Nat → Nat) (d p t : Nat) := window size x d p t 256

/-- The store guard at K693–705. -/
def Wins (size : Nat) (x : Nat → Nat) (d p m t : Nat) : Prop :=
  t < 256 ∧ suffix size x d p (t + 1) < m ∧ m ≤ suffix size x d p t

/-- At K464 the pair of words is (p,m). The first d bytes of the selected
key are known and the low bits of p are clear. -/
structure Prefix (size : Nat) (x : Nat → Nat) (n d p m : Nat) : Prop where
  aligned : 2 ^ (32 - 8 * d) ∣ p
  limit : p + 2 ^ (32 - 8 * d) ≤ 2 ^ 32
  rank : atLeast size x (p + 2 ^ (32 - 8 * d)) + m = n
  pos : 0 < m
  enough : n ≤ atLeast size x p

theorem Prefix.init (h : 1 ≤ n) (hn : n ≤ size) : Prefix size x n 0 0 n := by
  refine ⟨dvd_zero _, by decide, ?_, h, ?_⟩
  · have he : ((List.range size).filter fun i => 2 ^ 32 ≤ key (x i)) = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro i _
      exact fun hi => Nat.not_le.mpr (key_lt _) (of_decide_eq_true hi)
    change atLeast size x (2 ^ 32) + n = n
    simp only [atLeast, he, List.length_nil, Nat.zero_add]
  · simpa [atLeast] using hn

private theorem cut_mono (h : t ≤ u) : cut d p t ≤ cut d p u :=
  Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _

theorem window_le : window size x d p t w ≤ size :=
  (List.length_filter_le _ _).trans (List.length_range (n := size)).le

private theorem window_count :
    atLeast size x (cut d p (t + w)) + window size x d p t w = atLeast size x (cut d p t) := by
  have h : cut d p t ≤ cut d p (t + w) := cut_mono (by omega)
  unfold window atLeast
  induction List.range size with
  | nil => rfl
  | cons i l ih =>
    simp at ih
    by_cases hu : cut d p (t + w) ≤ key (x i)
    · simp [hu, h.trans hu, Nat.not_lt.mpr hu, ih, Nat.succ_add]
    · by_cases hl : cut d p t ≤ key (x i) <;> simp [hu, Nat.lt_of_not_le hu, hl, ← Nat.add_assoc, ih]

theorem window_zero (ht : 256 ≤ t) : window size x d p t w = 0 := by
  have eq : cut d p t = cut d p (t + w) := by
    simp only [cut, min_eq_right ht, min_eq_right (show 256 ≤ t + w by omega)]
  simp [window, eq]

/-- All eight unrolled scan stages K584–687, with no read beyond bin 255. -/
theorem window_double :
    window size x d p t (2 * w) =
      (if t + w < 256 then window size x d p (t + w) w else 0) + window size x d p t w := by
  rw [show 2 * w = w + w by omega]
  have h1 := window_count (size := size) (x := x) (d := d) (p := p) (t := t) (w := w)
  have h2 := window_count (size := size) (x := x) (d := d) (p := p) (t := t + w) (w := w)
  have h3 := window_count (size := size) (x := x) (d := d) (p := p) (t := t) (w := w + w)
  rw [Nat.add_assoc t w w] at h2
  split
  · omega
  · rename_i h
    rw [window_zero (Nat.le_of_not_gt h)] at h2
    omega

theorem suffix_zero (ht : 256 ≤ t) : suffix size x d p t = 0 := window_zero ht

private theorem whole (hd : d < 4) : 2 ^ (32 - 8 * d) = 256 * 2 ^ (24 - 8 * d) := by
  rw [show 32 - 8 * d = 8 + (24 - 8 * d) by omega, pow_add]
  rfl

private theorem suffix_count (hd : d < 4) (ht : t ≤ 256) :
    atLeast size x (p + 2 ^ (32 - 8 * d)) + suffix size x d p t =
      atLeast size x (p + t * 2 ^ (24 - 8 * d)) := by
  have h := window_count (size := size) (x := x) (d := d) (p := p) (t := t) (w := 256)
  rw [whole hd]
  simp only [cut, min_eq_right (show 256 ≤ t + 256 by omega), min_eq_left ht] at h
  exact h

theorem suffix_antitone (h : t ≤ u) : suffix size x d p u ≤ suffix size x d p t := by
  have h1 := window_count (size := size) (x := x) (d := d) (p := p) (t := t) (w := u - t)
  rw [Nat.add_sub_of_le h] at h1
  have h2 := window_count (size := size) (x := x) (d := d) (p := p) (t := t) (w := 256)
  have h3 := window_count (size := size) (x := x) (d := d) (p := p) (t := u) (w := 256)
  rw [show cut d p (u + 256) = cut d p (t + 256) by simp [cut]] at h3
  unfold suffix
  omega

theorem Wins.unique (h : Wins size x d p m t) (g : Wins size x d p m u) : t = u := by
  rcases Nat.lt_trichotomy t u with l | e | r
  · exact False.elim ((Nat.not_lt_of_ge (g.2.2.trans (suffix_antitone l))) h.2.1)
  · exact e
  · exact False.elim ((Nat.not_lt_of_ge (h.2.2.trans (suffix_antitone r))) g.2.1)

theorem Prefix.winner (h : Prefix size x n d p m) (hd : d < 4) :
    ∃ t, Wins size x d p m t := by
  have first : m ≤ suffix size x d p 0 := by
    have c := suffix_count (size := size) (x := x) (p := p) hd (Nat.zero_le 256)
    simp only [Nat.zero_mul, Nat.add_zero] at c
    have := h.rank
    have := h.enough
    omega
  by_contra none
  have all (t : Nat) (ht : t ≤ 256) : m ≤ suffix size x d p t := by
    induction t with
    | zero => exact first
    | succ t ih =>
      exact Nat.le_of_not_gt fun lt => none ⟨t, ht, lt, ih (by omega)⟩
  have := all 256 le_rfl
  rw [suffix_zero le_rfl] at this
  exact Nat.not_le.mpr h.pos this

theorem Prefix.step (h : Prefix size x n d p m) (hd : d < 4) (g : Wins size x d p m t) :
    Prefix size x n (d + 1) (p + t * 2 ^ (24 - 8 * d)) (m - suffix size x d p (t + 1)) := by
  obtain ⟨ht, lo, hi⟩ := g
  have up := suffix_count (size := size) (x := x) (p := p) hd (show t + 1 ≤ 256 from ht)
  rw [Nat.add_mul, Nat.one_mul, ← Nat.add_assoc p] at up
  have dn := suffix_count (size := size) (x := x) (p := p) hd ht.le
  have rank := h.rank
  have align := h.aligned
  have limit := h.limit
  rw [whole hd] at align limit
  constructor
  · rw [show 32 - 8 * (d + 1) = 24 - 8 * d by omega]
    exact Nat.dvd_add (dvd_trans (dvd_mul_left _ _) align) (dvd_mul_left _ _)
  · rw [show 32 - 8 * (d + 1) = 24 - 8 * d by omega]
    have bound := Nat.mul_le_mul_right (2 ^ (24 - 8 * d)) (show t + 1 ≤ 256 from ht)
    rw [Nat.add_mul, Nat.one_mul] at bound
    omega
  · rw [show 32 - 8 * (d + 1) = 24 - 8 * d by omega]
    omega
  · omega
  · omega

theorem Prefix.kth (h : Prefix size x n 4 p m) (hx : ∀ i < size, x i < 2 ^ 32) :
    Kth size x n (unkey p) := by
  have bound : p + 1 ≤ 2 ^ 32 := h.limit
  have hi : atLeast size x (p + 1) < n := by
    have rank : atLeast size x (p + 1) + m = n := h.rank
    have := h.pos
    omega
  have lo := h.enough
  unfold Kth
  rw [key_unkey (by omega : p < 2 ^ 32)]
  refine ⟨?_, hi, lo⟩
  by_contra none
  have he : atLeast size x (p + 1) = atLeast size x p := by
    unfold atLeast
    apply congrArg List.length
    apply List.filter_congr
    intro i hi'
    have hlt := List.mem_range.mp hi'
    have hne : key (x i) ≠ p := by
      rintro rfl
      exact none ⟨i, hlt, (unkey_key (hx i hlt)).symm⟩
    simp only [decide_eq_decide]
    omega
  omega

/-! ## The register operations for a digit -/

private theorem sign_test {v : Nat} (hv : v < 2 ^ 32) :
    AluOp.apply (.setp .gt 32 true) [v, 2^32 - 1] = if v < 2^31 then 1 else 0 := by
  simp only [AluOp.apply, Cmp.on, Cmp.test, ↓reduceIte, decide_eq_true_eq]
  rw [show toInt 32 (2^32 - 1) = -1 by decide]
  unfold toInt
  rw [Nat.mod_eq_of_lt hv]
  split_ifs <;> omega

private theorem xor_key {v : Nat} (hv : v < 2 ^ 32) :
    (if v < 2^31 then 2^31 else 2^32 - 1) ^^^ v = key v := by
  unfold key
  split
  · rename_i h
    rw [Nat.add_comm]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor, Nat.testBit_two_pow]
    rcases Nat.lt_trichotomy i 31 with hi | rfl | hi
    · rw [Nat.testBit_two_pow_add_gt hi, decide_eq_false (by omega)]
      simp
    · rw [Nat.testBit_two_pow_add_eq]
      simp
    · rw [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by decide) hi.le)),
          Nat.testBit_lt_two_pow (show 2 ^ 31 + v < 2 ^ i from
            lt_of_lt_of_le (show 2 ^ 31 + v < 2 ^ 32 by omega)
              (Nat.pow_le_pow_right (by decide) hi)),
          decide_eq_false (by omega)]
      rfl
  · rw [show 2 ^ 32 - 1 - v = 2 ^ 32 - (v + 1) by omega]
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_xor, Nat.testBit_two_pow_sub_one, Nat.testBit_two_pow_sub_succ hv]
    by_cases hi : i < 32
    · simp [hi]
    · rw [Nat.testBit_lt_two_pow (hv.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp [hi]

/-- K267–269 and all paired copies. -/
theorem make_key {v : Nat} (hv : v < 2 ^ 32) :
    AluOp.apply (.xor 32) [AluOp.apply .selp
      [2^31, 2^32 - 1, AluOp.apply (.setp .gt 32 true) [v, 2^32 - 1]], v] = key v := by
  rw [sign_test hv]
  have e : AluOp.apply .selp [2^31, 2^32 - 1, if v < 2^31 then 1 else 0] =
      if v < 2^31 then 2^31 else 2^32 - 1 := by split <;> rfl
  rw [e]
  change ((_ ^^^ v) % 2 ^ 32) = _
  rw [xor_key hv, Nat.mod_eq_of_lt (key_lt v)]

/-- K788–790 uses the opposite pair of masks to recover the original bits. -/
theorem invert_key {v : Nat} (hv : v < 2 ^ 32) :
    AluOp.apply (.xor 32) [AluOp.apply .selp
      [2^32 - 1, 2^31, AluOp.apply (.setp .gt 32 true) [v, 2^32 - 1]], v] = unkey v := by
  have hu : unkey v < 2 ^ 32 := by unfold unkey; split <;> omega
  have e : AluOp.apply .selp [2^32 - 1, 2^31, AluOp.apply (.setp .gt 32 true) [v, 2^32 - 1]] =
      if unkey v < 2^31 then 2^31 else 2^32 - 1 := by
    rw [sign_test hv]
    unfold unkey
    split
    · rw [ite_eq_right (by omega : ¬2 ^ 32 - 1 - v < 2^31)]
      rfl
    · rw [ite_eq_left (by omega : v - 2^31 < 2^31)]
      rfl
  rw [e]
  have inv := xor_key hu
  rw [key_unkey hv] at inv
  change ((_ ^^^ v) % 2 ^ 32) = _
  conv => lhs; arg 1; arg 2; rw [← inv]
  rw [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.mod_eq_of_lt hu]

private theorem shift_amount {s : Nat} (hs : s ≤ 32) : Nat.min (s % 2^32) 32 = s := by
  rw [Nat.mod_eq_of_lt (by omega), Nat.min_eq_min, Nat.min_eq_left hs]

/-- K710–711 append the byte in the previously clear part of the prefix. -/
theorem Prefix.append (h : Prefix size x n d p m) (hd : d < 4) (ht : t < 256) :
    AluOp.apply (.or 32) [AluOp.apply (.shl 32) [t, 24 - 8 * d], p] =
      p + t * 2 ^ (24 - 8 * d) := by
  have small : t * 2 ^ (24 - 8 * d) < 2 ^ (32 - 8 * d) := by
    rw [whole hd]
    exact Nat.mul_lt_mul_of_pos_right ht (Nat.two_pow_pos _)
  have bound := h.limit
  have disjoint : p + t * 2 ^ (24 - 8 * d) = p ||| (t * 2 ^ (24 - 8 * d)) := by
    obtain ⟨q, rfl⟩ := h.aligned
    exact Nat.two_pow_add_eq_or_of_lt small q
  change (((t <<< Nat.min ((24 - 8 * d) % 2^32) 32) % 2^32 ||| p) % 2^32) = _
  rw [shift_amount (show 24 - 8*d ≤ 32 by omega), Nat.shiftLeft_eq,
    Nat.mod_eq_of_lt (show t * 2 ^ (24 - 8 * d) < 2^32 by omega), Nat.or_comm,
    ← disjoint, Nat.mod_eq_of_lt (by omega)]

private theorem low_bits {v : Nat} (hv : v < 2 ^ 32) (s : Nat) :
    v &&& ((2^32 - 1) <<< s) = v - v % 2 ^ s := by
  have hi : (v &&& ((2^32 - 1) <<< s)) / 2 ^ s = v / 2 ^ s := by
    rw [Nat.and_div_two_pow, Nat.shiftLeft_eq, Nat.mul_div_cancel _ (Nat.two_pow_pos s)]
    exact Nat.and_two_pow_sub_one_of_lt_two_pow ((Nat.div_le_self _ _).trans_lt hv)
  have lo : (v &&& ((2^32 - 1) <<< s)) % 2 ^ s = 0 := by
    rw [Nat.and_mod_two_pow, Nat.shiftLeft_eq, Nat.mul_mod_left, Nat.and_zero]
  have h := Nat.mod_add_div (v &&& ((2^32 - 1) <<< s)) (2 ^ s)
  rw [hi, lo, Nat.zero_add, Nat.mul_div_self_eq_mod_sub_self] at h
  exact h.symm

/-- K478–489 accept precisely the keys in this prefix. -/
theorem masked {v : Nat} (hv : v < 2 ^ 32) (d : Nat) :
    AluOp.apply (.and 32) [v, if d = 0 then 0 else
      AluOp.apply (.shl 32) [2^32 - 1, 32 - 8*d]] = v - v % 2 ^ (32 - 8*d) := by
  split
  · subst d
    change (v &&& 0) % 2^32 = v - v % 2^32
    rw [Nat.and_zero, Nat.zero_mod, Nat.mod_eq_of_lt hv, Nat.sub_self]
  · change (v &&& (((2^32 - 1) <<< Nat.min ((32 - 8*d) % 2^32) 32) % 2^32)) % 2^32 = _
    rw [shift_amount (show 32 - 8*d ≤ 32 by omega)]
    have h := Nat.and_mod_two_pow (a := v) (b := (2^32 - 1) <<< (32 - 8*d)) (n := 32)
    rw [Nat.mod_eq_of_lt hv, low_bits hv] at h
    rw [← h, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]

/-- K491–493 produce four times the byte, with wrap at bit 32 harmless. -/
theorem bin_offset {v : Nat} (hv : v < 2 ^ 32) (d : Nat) :
    AluOp.apply (.and 32) [AluOp.apply (.shl 32)
      [AluOp.apply (.shr 32 false) [v, 24 - 8*d], 2], 1020] = 4 * bits v (24 - 8*d) 8 := by
  change (((((v % 2^32) >>> Nat.min ((24 - 8*d) % 2^32) 32) <<< 2) % 2^32 &&& 1020) % 2^32) = _
  rw [Nat.mod_eq_of_lt hv, shift_amount (show 24 - 8*d ≤ 32 by omega),
    Nat.shiftRight_eq_div_pow]
  have h := Nat.and_mod_two_pow (a := (v / 2^(24 - 8*d)) <<< 2) (b := (2^8 - 1) <<< 2) (n := 32)
  rw [← Nat.shiftLeft_and_distrib, Nat.and_two_pow_sub_one_eq_mod] at h
  rw [show 1020 = ((2^8 - 1) <<< 2) % 2^32 by decide, ← h, Nat.mod_mod,
    Nat.shiftLeft_eq, Nat.mul_comm]
  unfold bits
  omega

/-- A comparison with the masked prefix followed by an eight-bit digit
lookup counts exactly one of the intervals used by the scan. -/
theorem Prefix.bin (h : Prefix size x n d p m) (hd : d < 4) (ht : t < 256) (v : Nat) :
    (v - v % 2 ^ (32 - 8*d) = p ∧ bits v (24 - 8*d) 8 = t) ↔
      cut d p t ≤ v ∧ v < cut d p (t+1) := by
  obtain ⟨q, hp⟩ := h.aligned
  rw [whole hd] at hp ⊢
  let z := 2 ^ (24 - 8*d)
  have hz : 0 < z := Nat.two_pow_pos _
  have eq : v - v % (256 * z) = p ↔ v / z / 256 = q := by
    rw [hp, ← Nat.mul_div_self_eq_mod_sub_self, Nat.mul_left_cancel_iff (Nat.mul_pos (by decide) hz),
      Nat.div_div_eq_div_mul, Nat.mul_comm z 256]
  have bin : ∀ u ≤ 256, cut d p u = (256 * q + u) * z := by
    intro u hu
    rw [cut, min_eq_left hu, hp, Nat.add_mul, Nat.mul_right_comm 256]
  rw [eq, bin t ht.le, bin (t+1) ht]
  change (_ ∧ v / z % 256 = t) ↔ _
  rw [show 256 * q + (t+1) = 256 * q + t + 1 by omega, Nat.add_mul (256*q+t) 1, Nat.one_mul]
  have ediv := Nat.div_eq_iff (x := v) (y := 256 * q + t) hz
  omega

theorem Prefix.histogram (h : Prefix size x n d p m) (hd : d < 4) (ht : t < 256) :
    window size x d p t 1 =
      ((List.range size).filter fun i =>
        key (x i) - key (x i) % 2 ^ (32 - 8*d) = p ∧ bits (key (x i)) (24 - 8*d) 8 = t).length := by
  apply congrArg List.length
  apply List.filter_congr
  intro i _
  rw [decide_eq_decide]
  exact (h.bin hd ht _).symm

end Lachesis.TopkMask.Radix
