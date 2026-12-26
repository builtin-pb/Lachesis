import Kernels.GemmFp4.BoundRound
import Kernels.GemmFp4.BlockScaled

/-! # Error of one output through every MMA and both epilogue roundings -/

namespace Lachesis.GemmFp4.Numeric
open Front
open Lachesis.Float (e2m1 e4m3 f32 bf16)
open Finset (range)

theorem number_val {w : Nat} (hw : w < 16) : Numerics.number w = val e2m1 w := by
  unfold Numerics.number Numerics.real val
  rw [Lachesis.Float.Fmt.signed_decode (Numerics.item_some w hw).1]
theorem scale_val {u : Nat} (hu : u % 128 ≠ 127) : Numerics.scale u = val e4m3 (u % 128) := by
  unfold Numerics.scale Numerics.real val
  rw [Lachesis.Float.Fmt.signed_decode (Numerics.gain_some _ (Nat.mod_lt _ (by decide)) hu).1]
theorem number_top : ∀ w < 16, |Numerics.number w| ≤ 2^3 := by
  intro w hw
  obtain ⟨_,f,_,e,_,s⟩ := Numerics.item_some w hw
  unfold Numerics.number Numerics.real
  rw [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2 ^ ((Numerics.item w).exp - (Numerics.item w).frac : ℤ)),f]
  have a : |((Numerics.item w).sig : ℝ)| ≤ 2^2 := by rw [← Int.cast_abs,Int.abs_eq_natAbs]; exact_mod_cast s.trans (by decide)
  have b : (2:ℝ) ^ ((Numerics.item w).exp - ((1:Nat):ℤ)) ≤ 2 ^ (1:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
  calc _ ≤ (2:ℝ)^2 * 2 ^ (1:ℤ) := mul_le_mul a b (by positivity) (by positivity)
    _ = _ := by norm_num
theorem bulk_top {u : Nat} (hu : u % 128 ≠ 127) : Numerics.bulk u ≤ 2^9 := by
  obtain ⟨_,f,_,e,_,s,_⟩ := Numerics.gain_some (u % 128) (Nat.mod_lt _ (by decide)) hu
  have top : Numerics.scale u ≤ 2^9 := by
    unfold Numerics.scale Numerics.real
    rw [f]
    have a : ((Numerics.gain (u % 128)).sig : ℝ) ≤ 2^4 := by exact_mod_cast s.trans (by decide)
    have b : (2:ℝ) ^ ((Numerics.gain (u % 128)).exp - ((3:Nat):ℤ)) ≤ 2 ^ (5:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by push_cast; omega)
    calc _ ≤ (2:ℝ)^4 * 2 ^ (5:ℤ) := mul_le_mul a b (by positivity) (by positivity)
      _ = _ := by norm_num
  unfold Numerics.bulk; split_ifs
  · positivity
  · exact max_le top (by norm_num)

variable {ℓ : KLaunch} {d : KDecoded} {I J : Nat}

/-- The four sequences of an element: its rows' numbers and factors. -/
abbrev seqA (ℓ : KLaunch) (d : KDecoded) (I k : Nat) : Nat := digit ℓ d (tensor ℓ d 2) (M ℓ) I k
abbrev seqB (ℓ : KLaunch) (d : KDecoded) (J k : Nat) : Nat := digit ℓ d (tensor ℓ d 4) (N ℓ) J k
abbrev codeA (ℓ : KLaunch) (d : KDecoded) (I b : Nat) : Nat := byte ℓ d (scale ℓ (tensor ℓ d 6) (M ℓ) I b)
abbrev codeB (ℓ : KLaunch) (d : KDecoded) (J b : Nat) : Nat := byte ℓ d (scale ℓ (tensor ℓ d 8) (N ℓ) J b)

theorem digit_lt {base lines i k : Nat} : digit ℓ d base lines i k < 16 := Nat.mod_lt _ (by decide)
theorem digit_past {base lines i k : Nat} (h : K ℓ ≤ k) (even : K ℓ % 32 = 0) : digit ℓ d base lines i k = 0 := by
  unfold digit two; rw [ite_eq_right (by omega)]; simp [byte,bits]
theorem code_past {base lines i b : Nat} (h : 4 * tiles (K ℓ) 64 ≤ b) : byte ℓ d (scale ℓ base lines i b) = 0 := by
  unfold GemmFp4.scale; rw [ite_eq_right (by omega)]; rfl

section
variable (V : Values ℓ d) (hI : I < M ℓ) (hJ : J < N ℓ) (even : K ℓ % 32 = 0)
include V

theorem codeA_ok (hI : I < M ℓ) (b : Nat) : codeA ℓ d I b % 128 ≠ 127 := by
  by_cases h : b < 4 * tiles (K ℓ) 64
  · exact V.A I hI b h
  · rw [codeA,code_past (by omega)]; decide
theorem codeB_ok (hJ : J < N ℓ) (b : Nat) : codeB ℓ d J b % 128 ≠ 127 := by
  by_cases h : b < 4 * tiles (K ℓ) 64
  · exact V.B J hJ b h
  · rw [codeB,code_past (by omega)]; decide

include hI hJ even in
/-- The terms and their sizes are the statement's, and nothing past `K`. -/
theorem whole_sums {m : Nat} (long : K ℓ ≤ m) : ∑ k ∈ range m, Numerics.term (seqA ℓ d I) (seqB ℓ d J) (codeA ℓ d I) (codeB ℓ d J) k = product ℓ d I J ∧
    ∑ k ∈ range m, Numerics.weight (seqA ℓ d I) (seqB ℓ d J) (codeA ℓ d I) (codeB ℓ d J) k = bulk ℓ d I J := by
  have cut {f : Nat → ℝ} (z : ∀ k, K ℓ ≤ k → f k = 0) : ∑ k ∈ range m, f k = ∑ k ∈ range (K ℓ), f k :=
    (Finset.sum_subset (Finset.range_mono long) fun k _ no => z k (by simpa using no)).symm
  have zero : Numerics.number 0 = 0 := by simp [Numerics.number,Numerics.real,show (Numerics.item 0).sig = 0 by decide +kernel]
  constructor
  · rw [cut fun k h => by simp only [Numerics.term,seqA,digit_past h even,zero,zero_mul]]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Numerics.term,number_val digit_lt,scale_val (codeA_ok V hI _),scale_val (codeB_ok V hJ _)]
    unfold a b sa sb factor; ring
  · rw [cut fun k h => by simp only [Numerics.weight,seqA,digit_past h even,zero,zero_mul,abs_zero]]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Numerics.weight,Numerics.bulk,number_val digit_lt,scale_val (codeA_ok V hI _),scale_val (codeB_ok V hJ _)]
    rfl

include hI hJ in
theorem weight_top (k : Nat) : 0 ≤ Numerics.weight (seqA ℓ d I) (seqB ℓ d J) (codeA ℓ d I) (codeB ℓ d J) k ∧
    Numerics.weight (seqA ℓ d I) (seqB ℓ d J) (codeA ℓ d I) (codeB ℓ d J) k ≤ 2^24 := by
  unfold Numerics.weight
  have n1 := Numerics.bulk_nonneg (codeA ℓ d I (k/16)); have n2 := Numerics.bulk_nonneg (codeB ℓ d J (k/16))
  refine ⟨mul_nonneg (abs_nonneg _) (mul_nonneg n1 n2),?_⟩
  rw [abs_mul]
  calc _ ≤ ((2:ℝ)^3 * 2^3) * (2^9 * 2^9) := mul_le_mul (mul_le_mul (number_top _ digit_lt) (number_top _ digit_lt) (abs_nonneg _) (by positivity))
        (mul_le_mul (bulk_top (codeA_ok V hI _)) (bulk_top (codeB_ok V hJ _)) n2 (by positivity)) (mul_nonneg n1 n2) (by positivity)
    _ = _ := by norm_num
end

/-- The accumulator after `q` instructions. Each adds 64 products, four groups of 16, using
the path for the B300. The last stage is padded out to four instructions. -/
def sum (ℓ : KLaunch) (d : KDecoded) (I J q : Nat) : Option Nat :=
  (List.range q).foldlM (fun x k =>
    Numerics.dot Numerics.scaledKey Numerics.gst
      ((List.range 4).map fun j => codeA ℓ d I (4*k+j)) ((List.range 4).map fun j => codeB ℓ d J (4*k+j))
      ⟨(List.range 64).map fun i => seqA ℓ d I (64*k+i), Numerics.operand_length⟩
      ⟨(List.range 64).map fun i => seqB ℓ d J (64*k+i), Numerics.operand_length⟩ x) 0

/-- Every partial sum has a finite result on the measured tensor-core path. -/
theorem running (h : Contract ℓ d) (V : Values ℓ d) (hI : I < M ℓ) (hJ : J < N ℓ) (q : Nat) :
    ∃ z, sum ℓ d I J q = some z ∧
      Numerics.Running (seqA ℓ d I) (seqB ℓ d J) (codeA ℓ d I) (codeB ℓ d J) (bulk ℓ d I J) q z := by
  induction q with
  | zero => exact ⟨0,rfl,Numerics.Running.zero⟩
  | succ q ih =>
    obtain ⟨x,hx,r⟩ := ih
    have even := h.sizes.2.2.2.2.2
    have top : bulk ℓ d I J ≤ 2^126 := by
      rw [← (whole_sums V hI hJ even le_rfl).2]
      have h32 : K ℓ < 2^32 := Nat.mod_lt _ (by decide)
      calc _ ≤ ∑ _k ∈ range (K ℓ), (2:ℝ)^24 := Finset.sum_le_sum fun k _ => (weight_top V hI hJ k).2
        _ = K ℓ * 2^24 := by simp
        _ ≤ 2^32 * 2^24 := by gcongr; exact_mod_cast h32.le
        _ ≤ _ := by norm_num
    have all : ∑ κ ∈ range (64*(q+1)), Numerics.weight (seqA ℓ d I) (seqB ℓ d J) (codeA ℓ d I) (codeB ℓ d J) κ ≤ bulk ℓ d I J := by
      rw [← (whole_sums V hI hJ even (le_max_left (K ℓ) (64*(q+1)))).2]
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (le_max_right ..)) fun κ _ _ => (weight_top V hI hJ κ).1
    obtain ⟨z,step,next⟩ := r.next top all (fun _ => digit_lt) (fun _ => digit_lt) (codeA_ok V hI) (codeB_ok V hJ)
    refine ⟨z,?_,next⟩
    unfold sum at hx ⊢
    rw [List.range_succ (n := q), List.foldlM_append, hx]
    simpa using step

/-- A word from this sum and the two instructions in the epilogue meets the stated bound. -/
theorem close (h : Contract ℓ d) (V : Values ℓ d) (hI : I < M ℓ) (hJ : J < N ℓ) (fits : Fits ℓ d I J)
    {v : Nat} (store : ∀ x, sum ℓ d I J (4 * tiles (K ℓ) 256) = some x → Scaled x (alphaWord ℓ d) v) :
    (bf16.ex false v).fin = true ∧ |val bf16 v - α ℓ d * product ℓ d I J| ≤ allowed ℓ d I J := by
  obtain ⟨x,hx,r⟩ := running h V hI hJ (4 * tiles (K ℓ) 256)
  have long : K ℓ ≤ 64 * (4 * tiles (K ℓ) 256) := by unfold tiles; omega
  obtain ⟨s,b⟩ := whole_sums V hI hJ h.sizes.2.2.2.2.2 long
  have big : |val f32 x| ≤ bulk ℓ d I J := r.size.trans b.le
  have err : |val f32 x - product ℓ d I J| ≤ 4 * tiles (K ℓ) 256 * (9 / 2^26 * bulk ℓ d I J) := by
    rw [← s]
    exact r.close.trans_eq (by push_cast; rfl)
  obtain ⟨finite,near⟩ := scaled (store x hx) r.fin V.alpha (by
    rw [abs_mul]; exact (mul_le_mul_of_nonneg_left big (abs_nonneg _)).trans fits)
  exact ⟨finite, combined ((abs_nonneg _).trans big) (Nat.cast_nonneg _) err near⟩

end Lachesis.GemmFp4.Numeric
#print axioms Lachesis.GemmFp4.Numeric.close
