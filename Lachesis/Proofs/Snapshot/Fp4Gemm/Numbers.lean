import Proofs.Snapshot.Fp4Gemm.Roles
import Mathlib.Data.Nat.Log
import Mathlib.Tactic

/-! # The numbers a launch is made of

What the kernel computes of its launch, in plain arithmetic: how many steps, tiles and turns there are, which tile a turn
works on, and the places and parities of its rings. `rho` gives each variable of the symbolic runs its number at turn `i` and
step `k`; the rest of the file proves the words' arithmetic equal to it. -/
namespace Lachesis.Fp4
open Front Flow

variable (ℓ : KLaunch)

/-- Steps of 256 terms. -/
def steps : Nat := tiles (K ℓ) 256
/-- Tiles along the rows and along the columns, and all of them. -/
def high : Nat := tiles (M ℓ) 256
def wide : Nat := tiles (N ℓ) 256
def count : Nat := high ℓ * wide ℓ
/-- Clusters. -/
def crowd : Nat := ℓ.grid.2.2
/-- The tile of cluster `z`'s turn `i`, and how many turns it takes. -/
def tileOf (z i : Nat) : Nat := z + i * crowd ℓ
def turns (z : Nat) : Nat := tiles (count ℓ - z) (crowd ℓ)

/-- The number of a variable, for thread `tid` of warp kind `w` in the CTA of rank `rank` of cluster `z`, at turn `i` and step
`k`. The epilogue's steps are its eight strips. -/
def rho (rank w tid z i k : Nat) : Valuation :=
  let n := i * steps ℓ + k
  fun
  | V.tid => tid
  | V.w => tid / 32
  | V.z => z
  | V.C => crowd ℓ
  | V.K => K ℓ
  | V.tm => tiles (M ℓ) 128
  | V.tn => wide ℓ
  | V.m1 => (divider (high ℓ)).1
  | V.d1 => high ℓ
  | V.a1 => (divider (high ℓ)).2.1
  | V.b1 => (divider (high ℓ)).2.2
  | V.m2 => (divider (wide ℓ)).1
  | V.d2 => wide ℓ
  | V.a2 => (divider (wide ℓ)).2.1
  | V.b2 => (divider (wide ℓ)).2.2
  | V.alpha => alpha ℓ
  | V.steps => steps ℓ
  | V.all => count ℓ
  | V.at_ => tileOf ℓ z i
  | V.next => tileOf ℓ z (i+1)
  | V.row => 2 * (tileOf ℓ z i % high ℓ) + rank
  | V.col => tileOf ℓ z i / high ℓ % wide ℓ
  | V.row' => 2 * (tileOf ℓ z (i+1) % high ℓ) + rank
  | V.col' => tileOf ℓ z (i+1) / high ℓ % wide ℓ
  | V.k => k
  | V.s => if w < 4 then k % 4 else n % 5
  | V.p => n / 5 % 2
  | V.p' => (n / 5 + 1) % 2
  | V.u => i % 2
  | V.v => (i + 1) % 2
  | V.acc => min k 1
  | V.left => 7 - k
  | V.past => (k + 4294967288) % 4294967296
  | V.t => if k < 2 then i % 2 else (i + 1) % 2
  | _ => 0

/-! ## Division by multiplication -/

/-- **The dividers divide.** `n / d` from the multiplier `⌊(2^l − d)·2^32 / d⌋ + 1` and two shifts, `2^l` being the power of two at
or above `d`. -/
theorem divided {n d : Nat} (hd : 0 < d) (hn : n < 2^32) (hl : d ≤ 2^31) :
    ((n - (divider d).1 * n / 2^32) / 2^(divider d).2.1 + (divider d).1 * n / 2^32) / 2^(divider d).2.2 = n / d ∧
      (divider d).1 * n / 2^32 ≤ n ∧ (divider d).1 < 2^32 := by
  obtain ⟨l,hdef⟩ : ∃ l, l = Nat.clog 2 d := ⟨_,rfl⟩
  have up : d ≤ 2^l := hdef ▸ Nat.le_pow_clog (by decide) d
  have low : 2^l < 2*d := by
    rcases Nat.eq_or_lt_of_le hd with h | h
    · have : d = 1 := h.symm
      subst this; simp at hdef; subst hdef; decide
    · have := Nat.pow_pred_clog_lt_self 2 h
      have pos : 0 < Nat.clog 2 d := Nat.clog_pos (by decide) h
      rw [← hdef] at this pos
      have : 2^l = 2 * 2^(l-1) := by rw [← pow_succ']; congr 1; omega
      have : (2:Nat)^(l.pred) = 2^(l-1) := rfl
      omega
  obtain ⟨m,hm⟩ : ∃ m, m = (2^l-d)*2^32/d + 1 := ⟨_,rfl⟩
  have div : divider d = (m,min l 1,l-min l 1) := by rw [divider,← hdef,hm]
  rw [div]; dsimp only
  obtain ⟨e,he⟩ : ∃ e, e = 2^l := ⟨_,rfl⟩
  rw [← he] at up low hm
  have sm : m*d ≤ (e-d)*2^32 + d ∧ (e-d)*2^32 < m*d := by
    have := Nat.div_add_mod ((e-d)*2^32) d
    have := Nat.mod_lt ((e-d)*2^32) hd
    rw [hm,Nat.add_mul,Nat.one_mul,Nat.mul_comm _ d]; omega
  have small : m < 2^32 := by
    have : (e-d)*2^32 ≤ (d-1)*2^32 := Nat.mul_le_mul_right _ (by omega)
    have : m*d < 2^32*d := by
      have : (d-1)*2^32 + 2^32 = d*2^32 := by rw [← Nat.succ_mul]; congr 1; omega
      omega
    exact Nat.lt_of_mul_lt_mul_right this
  have hle : m*n/2^32 ≤ n := Nat.div_le_of_le_mul (Nat.mul_le_mul_right _ small.le)
  refine ⟨?_,hle,small⟩
  have key : (n + m*n/2^32) / e = n / d := by
    have : n + m*n/2^32 = (2^32+m)*n/2^32 := by
      rw [Nat.add_mul,Nat.add_div_of_dvd_right (Dvd.intro _ rfl),Nat.mul_div_cancel_left _ (by decide)]
    rw [this,Nat.div_div_eq_div_mul]
    have pos : 0 < 2^32*e := Nat.mul_pos (by decide) (by omega)
    have a1 : 2^32*e < (2^32+m)*d := by
      obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le up
      have := sm.2; simp only [Nat.add_sub_cancel_left] at this; nlinarith
    have a2 : (2^32+m)*d ≤ 2^32*e + e := by
      obtain ⟨c,rfl⟩ := Nat.exists_eq_add_of_le up
      have := sm.1; simp only [Nat.add_sub_cancel_left] at this; nlinarith
    have dm := Nat.div_add_mod n d
    have ml := Nat.mod_lt n hd
    obtain ⟨q,hq⟩ : ∃ q, q = n/d := ⟨_,rfl⟩
    obtain ⟨r,hr⟩ : ∃ r, r = n%d := ⟨_,rfl⟩
    rw [← hq,← hr] at dm; rw [← hr] at ml; rw [← hq]
    refine Nat.div_eq_of_lt_le ?_ ?_
    · -- q·2^32·e ≤ (2^32+m)·n
      have : q*(2^32*e) ≤ q*((2^32+m)*d) := Nat.mul_le_mul_left _ a1.le
      calc q*(2^32*e) ≤ (2^32+m)*(d*q) := by nlinarith
        _ ≤ (2^32+m)*n := Nat.mul_le_mul_left _ (by omega)
    · have b : (2^32+m)*n*d < (q+1)*(2^32*e)*d := by
        have c : (2^32+m)*d*n ≤ (2^32*e+e)*n := Nat.mul_le_mul_right _ a2
        have d' : (2^32*e+e)*n < (q+1)*(2^32*e)*d := by
          have : n + 1 ≤ (q+1)*d := by nlinarith
          have : (2^32*e)*(n+1) ≤ (2^32*e)*((q+1)*d) := Nat.mul_le_mul_left _ this
          have : e*n < e*2^32 := Nat.mul_lt_mul_of_pos_left hn (by omega)
          nlinarith
        nlinarith
      exact Nat.lt_of_mul_lt_mul_right b
  rcases Nat.eq_zero_or_pos l with h | h
  · subst h
    have he : e = 1 := he
    rw [he,Nat.div_one] at key
    have q : n/d = n := by rw [show d = 1 by omega,Nat.div_one]
    rw [q] at key ⊢
    simp only [Nat.zero_min,Nat.sub_zero,pow_zero,Nat.div_one]; omega
  · have : min l 1 = 1 := by omega
    rw [this,show (n - m*n/2^32)/2^1 + m*n/2^32 = (n + m*n/2^32)/2 by omega,Nat.div_div_eq_div_mul,← pow_succ',
      show l-1+1 = l by omega,← he]
    exact key

end Lachesis.Fp4
