import Kernels.AllReduce.Spec
import Kernels.Adam.Output.Round

/-! # The scalar operations of the two kernels

The FTZ operands of a widened result are used for both its square and the product
by its weight. We track that value separately from the bf16 result stored before
normalization. -/

namespace Lachesis.AllReduce.Bound
open Lachesis.Float Lachesis.Adam
open Inputs (value)
set_option maxRecDepth 4096

/-- Inputs to the square and the product, including operand flushing. -/
noncomputable def operand (x : ℕ) := ftz32 ((f32.round .rn false false (bf16.ex false x)).getD 0)

theorem zero : (f32.ex false 0).fin = true ∧ real32 0 = 0 := by
  exact ⟨rfl, by rw [real32, show f32.ex false 0 = .num false 0 1 (-149) from rfl]; simp [Ex.toRat]⟩

theorem sent_eq {x : ℕ} (hx : (bf16.ex false x).fin = true) :
    (bf16.ex false (sent x)).fin = true ∧ value bf16 (sent x) = value bf16 x := by
  unfold sent
  split
  · subst x
    exact ⟨rfl, by rw [value,value,show bf16.ex false 0 = .num false 0 1 (-133) from rfl,
      show bf16.ex false (2^15) = .num true 0 1 (-133) from rfl]; simp [Ex.toRat]⟩
  exact ⟨hx,rfl⟩


private theorem parts {f : Fmt} {x : ℕ} (h : (f.ex false x).fin = true) :
    ∃ s n q, f.ex false x = .num s n 1 q := by
  obtain ⟨t, ht⟩ := Fmt.decode_fin h
  exact ⟨_,_,_,by rw [Fmt.ex,ht]⟩

private theorem add_num (s t : Bool) (n r : ℕ) (q p : ℤ) :
    ∃ u m k, (Ex.num s n 1 q).add .rn (.num t r 1 p) = .num u m 1 k ∧
      ((Ex.num u m 1 k).toRat : ℝ) =
        ((Ex.num s n 1 q).toRat : ℝ) + ((Ex.num t r 1 p).toRat : ℝ) := by
  refine ⟨_,_,_,rfl,?_⟩
  rw [over_rat s n (min_le_left q p), over_rat t r (min_le_right q p), ← add_mul, ← Int.cast_add]
  simp only [num_value, Nat.cast_one, div_one]
  generalize Ex.over s n 1 (q - min q p) + Ex.over t r 1 (p - min q p) = z
  rw [← mul_assoc]
  congr 1
  by_cases hz : z = 0
  · simp [hz]
  simp only [hz, ↓reduceIte, decide_eq_true_eq]
  split
  · rw [neg_one_mul, ← Int.cast_natCast, ← Int.cast_neg]; congr 1; omega
  · rw [one_mul, ← Int.cast_natCast]; congr 1; omega

private theorem cvt {f g : Fmt} {x w y : ℕ} (hr : g.round .rn false false (f.ex false x) = some y)
    (hg : (AluOp.fcvt (.flt f) g 1 1 .rn false false false).gives [x] w) : w = y := by
  simpa [AluOp.gives,AluOp.apply,AluOp.unspec,AluOp.lanes,CvtSrc.ex,cvtFtz,hr] using hg

theorem plus_half {x y z : ℕ} (h : PlusHalf x y z)
    (hx : (bf16.ex false x).fin = true) (hy : (bf16.ex false y).fin = true)
    (hm : |value bf16 x + value bf16 y| ≤ 2^127) :
    (bf16.ex false z).fin = true ∧ |value bf16 z - (value bf16 x + value bf16 y)| ≤
      |value bf16 x + value bf16 y|/2^8 + 1/2^134 := by
  obtain ⟨s,n,q,ex⟩ := parts hx
  obtain ⟨t,r,p,ey⟩ := parts hy
  obtain ⟨u,m,k,e1,e2⟩ := add_num s t n r q p
  unfold value at hm ⊢
  rw [ex, ey, ← e2] at hm ⊢
  obtain ⟨v,hv,hf,he,-⟩ := bf16_nearest u (by decide) hm
  have e : z = v := (AluOp.gives_flt_some (sat:=false) (o:=.add) (f:=bf16) (m:=.rn)
    (ftz:=false) (xs:=[x,y]) (by simp only [Bool.false_eq_true,↓reduceIte,List.map_cons,
      List.map_nil,Arith.eval,ex,ey]; rw [e1]; exact hv)).mp h
  rw [e]
  exact ⟨hf, he.trans (max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity)))⟩

theorem narrow {x y : ℕ} (h : Narrow x y) (hx : (f32.ex false x).fin = true)
    (hm : |real32 x| ≤ 2^127) :
    (bf16.ex false y).fin = true ∧ |value bf16 y - real32 x| ≤ |real32 x|/2^8 + 1/2^134 := by
  obtain ⟨s,n,q,ex⟩ := parts hx
  unfold real32 at hm ⊢
  rw [ex] at hm ⊢
  obtain ⟨v,hv,hf,he,-⟩ := bf16_nearest s (by decide) hm
  rw [cvt (y:=v) (by rw [ex]; exact hv) h]
  exact ⟨hf, he.trans (max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity)))⟩

/-- The grid of the target format contains the number exactly. -/
private theorem wide_exact {x : ℕ} (hx : (bf16.ex false x).fin = true) (hb : |value bf16 x| ≤ 2^120) :
    ∃ w, f32.round .rn false false (bf16.ex false x) = some w ∧
      (f32.ex false w).fin = true ∧ real32 w = value bf16 x := by
  obtain ⟨t,ht⟩ := Fmt.decode_fin hx
  have hsig : t.sig.natAbs < 2^8 ∧ -133 ≤ t.exp - (t.frac:ℤ) := by
    let v := bf16.model x
    have hf : v.fracField < 2^7 := v.fracField_lt_pow2
    rw [Fmt.decode] at ht
    dsimp only at ht
    split at ht
    · contradiction
    obtain rfl := Option.some.inj ht
    change (if v.signBit then -((if v.expField == 0 then 0 else 2^7) + (v.fracField : ℤ))
        else (if v.expField == 0 then 0 else 2^7) + (v.fracField : ℤ)).natAbs < 2^8 ∧
      -133 ≤ ((max v.expField 1 : Nat):ℤ) - 127 - 7
    split_ifs <;> omega
  have ex : bf16.ex false x = .num (bf16.model x).signBit t.sig.natAbs 1 (t.exp - t.frac) := by rw [Fmt.ex,ht]; rfl
  rw [value,ex,num_abs,Nat.cast_one,div_one] at hb
  rw [value,ex,num_value]
  generalize (bf16.model x).signBit = s
  generalize t.sig.natAbs = n at hsig hb ⊢
  generalize t.exp - (t.frac:ℤ) = q at hsig hb ⊢
  obtain ⟨L,hl,hi,lo,r,hr,hm⟩ := f32.grid_rn s n (by decide : 0 < 1) q
  rw [Nat.cast_one,div_one] at hi lo hr
  have room : (n:ℝ)*2^q ≤ (2*2^f32.fracWidth-1) * 2^((f32.exponentBias:ℤ)-f32.fracWidth) := by
    refine hb.trans ?_
    change (2:ℝ)^120 ≤ (2*2^23-1) * 2^(104:ℤ)
    norm_num
  obtain ⟨hu,hn,htop⟩ := Fmt.rn_fits (.inr (.inr rfl)) room hl hi lo hr
  obtain ⟨hf,hv⟩ := Fmt.ex_place (.inr (.inr rfl)) s hl hu hn htop
  refine ⟨_,by simp [Fmt.round,hm,htop,show f32.low = 0 from rfl],hf,hv.trans ?_⟩
  have low : L ≤ q+23 := by
    rcases hl.eq_or_lt with h|h
    · change (1:ℤ)-127 = L at h; omega
    have := (lo h).trans_lt (mul_lt_mul_of_pos_right (show (n:ℝ) < 2^(8:ℤ) by exact_mod_cast hsig.1) (by positivity : (0:ℝ) < 2^q))
    rw [← zpow_add₀ two_ne_zero] at this
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp this
    omega
  obtain ⟨k,hk⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.mpr low)
  have eq : r = n*2^k := by
    rw [mul_assoc,← zpow_add₀ two_ne_zero,show q+((f32.fracWidth:ℤ)-L) = k by rw [← hk]; change q+(23-L) = _; ring,zpow_natCast] at hr
    have : |((r:ℤ)-(n*2^k:ℕ):ℤ)| < 1 := by
      rw [← Int.cast_lt (R := ℝ)]
      push_cast
      linarith
    have := Int.abs_lt_one_iff.mp this
    omega
  rw [eq,mul_assoc,Nat.cast_one,div_one,Nat.cast_mul,mul_assoc,Nat.cast_pow,Nat.cast_ofNat,
    ← zpow_natCast,← zpow_add₀ two_ne_zero]
  congr 3
  change (k:ℤ)+(L-23) = q
  omega

theorem operand_near {x : ℕ} (hx : (bf16.ex false x).fin = true) (hb : |value bf16 x| ≤ 2^120) :
    |operand x - value bf16 x| ≤ 1/2^126 := by
  obtain ⟨w,hw,hf,hv⟩ := wide_exact hx hb
  rw [operand,hw,Option.getD_some,← hv]
  exact (ftz_input_error hf).2

theorem wide {x y : ℕ} (h : Widen x y) (hx : (bf16.ex false x).fin = true)
    (hb : |value bf16 x| ≤ 2^120) :
    (f32.ex false y).fin = true ∧ real32 y = value bf16 x ∧ ftz32 y = operand x := by
  obtain ⟨w,hw,hf,hv⟩ := wide_exact hx hb
  rw [cvt hw h,operand,hw,Option.getD_some]
  exact ⟨hf,hv,rfl⟩

/-- One FTZ sum, including its two input flushes. -/
theorem add {x y z : ℕ} (h : Plus x y z)
    (hx : (f32.ex false x).fin = true) (hy : (f32.ex false y).fin = true)
    (hm : |real32 x + real32 y| ≤ 2^119) :
    (f32.ex false z).fin = true ∧ |real32 z - (real32 x + real32 y)| ≤
      |real32 x + real32 y| / 2^24 + 6.01 / 2^126 := by
  have he : |(ftz32 x + ftz32 y) - (real32 x + real32 y)| ≤ 2 / 2^126 := by
    rw [add_sub_add_comm]
    exact (abs_add_le _ _).trans (by linarith only [(ftz_input_error hx).2,(ftz_input_error hy).2])
  have h₁ := abs_sub_abs_le_abs_sub (ftz32 x + ftz32 y) (real32 x + real32 y)
  obtain ⟨hf,h₂⟩ := add_ftz h hx hy (by linarith only [hm,he,h₁])
  exact ⟨hf,(abs_sub_le _ (ftz32 x + ftz32 y) _).trans (by linarith only [h₁,h₂,he])⟩

end Lachesis.AllReduce.Bound
