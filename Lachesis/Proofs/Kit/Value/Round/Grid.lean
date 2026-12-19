import Proofs.Kit.Value.Round.Word
import Tools.ApproxMono
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# The grid selected by the model's rounding

Scale an exact magnitude into units of the last place retained.
The quotient and remainder in Fmt.mag give a point within half a
unit under RN, and the integer floor under RD for positive inputs.
The interpretation works for rational inputs as well as dyadics.
-/

namespace Lachesis.Float

private theorem half_unit (N D : Nat) (hd : 0 < D) :
    let plus := N % D != 0 && (decide (D < 2 * (N % D)) ||
      (2 * (N % D) == D && N / D % 2 == 1))
    |(((N / D + plus.toNat : Nat) : ℝ)) - N / (D:ℝ)| ≤ 1/2 := by
  dsimp only
  rw [up_eq N D hd,abs_le]
  have hd' : (0:ℝ) < D := by exact_mod_cast hd
  have he : (D:ℝ) * (↑(N / D) : ℝ) + (↑(N % D) : ℝ) = N := by exact_mod_cast Nat.div_add_mod N D
  have hr : (↑(N % D) : ℝ) < D := by exact_mod_cast Nat.mod_lt N hd
  have hz : 0 ≤ (↑(N % D) : ℝ) := Nat.cast_nonneg _
  rw [le_sub_iff_add_le, sub_le_iff_le_add, ← le_sub_iff_add_le', div_le_iff₀ hd',
    ← sub_le_iff_le_add', le_div_iff₀ hd']
  split
  next h =>
    have : (D:ℝ) ≤ 2 * (↑(N % D) : ℝ) := by exact_mod_cast (by omega : D ≤ 2 * (N%D))
    push_cast
    constructor <;> linarith
  next h =>
    have : 2 * (↑(N % D) : ℝ) ≤ D := by exact_mod_cast (by omega : 2 * (N%D) ≤ D)
    push_cast
    constructor <;> linarith

private theorem place_size {n d : Nat} {q e : ℤ} (hn : 0 < n) (hd : 0 < d)
    (he : (n.log2 : ℤ) - d.log2 - (if n * 2 ^ d.log2 < d * 2 ^ n.log2 then 1 else 0) + q = e) :
    (2 : ℝ)^e ≤ (n:ℝ)/d*2^q ∧ (n:ℝ)/d*2^q < 2^(e+1) := by
  obtain ⟨h₁,h₂⟩ := bracket n d n.log2 d.log2 (e-q) (by omega) hd
    (Nat.log2_self_le hn.ne') Nat.lt_log2_self (Nat.log2_self_le hd.ne') Nat.lt_log2_self
  rw [show e-q+1 = e+1-q by ring] at h₂
  have h₁' := Rat.cast_le (K := ℝ) |>.mpr h₁
  have h₂' := Rat.cast_lt (K := ℝ) |>.mpr h₂
  push_cast at h₁' h₂'
  rw [zpow_sub₀ two_ne_zero,div_le_iff₀ (by positivity)] at h₁'
  rw [zpow_sub₀ two_ne_zero,lt_div_iff₀ (by positivity)] at h₂'
  exact ⟨h₁',h₂'⟩

/-- The two grid coordinates needed for round-to-nearest and, on
nonnegative numbers, round-down. No overflow condition yet. -/
theorem Fmt.grid (f : Fmt) (s : Bool) {n d : Nat} (hn : 0 < n) (hd : 0 < d) (q : ℤ) :
    let x := (n:ℝ) / d * 2^q
    ∃ L : ℤ, 1-(f.exponentBias : ℤ) ≤ L ∧ x < 2^(L+1) ∧
      (1-(f.exponentBias : ℤ) < L → (2:ℝ)^L ≤ x) ∧
      ∃ r : Nat, |(r : ℝ) - x * 2^((f.fracWidth:ℤ)-L)| ≤ 1/2 ∧
        f.mag .rn s false n d q = ((L+f.exponentBias-1)*2^f.fracWidth+r).toNat ∧
        f.mag .rm false false n d q =
          ((L+f.exponentBias-1)*2^f.fracWidth+(⌊x * 2^((f.fracWidth:ℤ)-L)⌋₊:ℤ)).toNat := by
  intro x
  obtain ⟨lo,hi⟩ := place_size (q := q) hn hd rfl
  unfold Fmt.mag Mode.rint
  simp only [Bool.false_eq_true,↓reduceIte]
  generalize (n.log2 : ℤ) - d.log2 - (if n * 2 ^ d.log2 < d * 2 ^ n.log2 then 1 else 0) + q = e at lo hi ⊢
  generalize hL : max e (1-(f.exponentBias:ℤ)) = L
  refine ⟨L,by omega,hi.trans_le (zpow_le_zpow_right₀ (by norm_num) (by omega)),
    fun h => (by rw [show L = e by omega]; exact lo),?_⟩
  generalize hk : q - L + f.fracWidth = k
  generalize hN : n * 2 ^ k.toNat = N
  generalize hD : d * 2 ^ (-k).toNat = D
  have hDpos : 0 < D := by rw [← hD]; positivity
  have hND : x * 2^((f.fracWidth:ℤ)-L) = (N:ℝ)/D := by
    rw [show x = (n:ℝ) / d * 2^q from rfl,mul_assoc,← zpow_add₀ two_ne_zero,
      show q + ((f.fracWidth:ℤ)-L) = k by omega,←hN,←hD]
    push_cast
    rw [mul_div_mul_comm, ← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ two_ne_zero, Int.toNat_sub_toNat_neg]
  rw [hND,Nat.floor_div_natCast,Nat.floor_natCast]
  refine ⟨_,half_unit N D hDpos,rfl,?_⟩
  simp

end Lachesis.Float
