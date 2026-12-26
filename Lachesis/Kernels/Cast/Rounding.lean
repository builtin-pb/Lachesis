import Kernels.Cast.Specification

/-! # The numbers the FP8 cast stores, and the maximum it keeps

The cast rounds three times: the product with the scale in single precision, the result to `e4m3` with saturation, and
the scale's reciprocal. Read within `±448`, `e4m3`'s range, the first two hold for every number, an overflow included
(`f32_clip`, `e4m3_clip`); so `cast_close` has no premise on the element's size. The maximum rounds nothing: `level`
orders the values of single-precision words, and `|·|`, `max.f32` and the signed integer maximum of the bits follow it. -/

namespace Lachesis.Float

open FloatLib.Floats.Formats.BinaryInterchange

/-! ## Words and exact conversions -/

section
variable {w b : Nat}
set_option maxRecDepth 2048

theorem f32_magnitude (hf : (f32.ex false w).fin = true) : w % 2^31 < 255*2^23 := by
  obtain ⟨t,ht⟩ := Fmt.decode_fin hf
  let v := f32.model w
  have h : v.expField ≠ 255 := by
    rw [Fmt.decode] at ht
    dsimp only at ht
    split at ht
    · contradiction
    next hv =>
      change ¬ ((v.expField == 255 && v.fracField != 0) || (v.expField == 255 && v.fracField == 0)) = true at hv
      intro he
      by_cases hr : v.fracField = 0 <;> simp [he,hr] at hv
  have hw : v.toNatBits = w % 2^32 := by
    change w / 2^0 % 2^32 = _
    simp
  rw [Model.expField_eq_internal_apply,Model.Internal.expField,hw] at h
  change (((w % 2^32) >>> (23 : Nat)) &&& (2^8-1)) ≠ 255 at h
  rw [Nat.shiftRight_eq_div_pow,Nat.and_two_pow_sub_one_eq_mod] at h
  omega

theorem f32_raw (hb : w % 2^31 = b) (ht : b < 255*2^23) :
    ∃ s : Bool, w % 2^32 = f32.sign s + b ∧
      f32.ord w = (if s then -(b : ℤ) else (b:ℤ)) ∧
      f32.ex false w = .num s ((if b/2^23 = 0 then 0 else 2^23) + b%2^23) 1
        ((max (b/2^23) 1 : Nat) - (150:ℤ)) := by
  let s := decide (w / 2^31 % 2 = 1)
  have hw : w % 2^32 = f32.sign s + b := by
    change _ = (if s then 2^31 else 0) + b
    simp only [s,decide_eq_true_eq]
    split <;> omega
  refine ⟨s,hw,?_,?_⟩
  · simp only [Fmt.ord,show f32.signMaskNat = 2^31 from rfl,hb,s,decide_eq_true_eq]
  have h := Fmt.ex_fields (f := f32) (x := w) (s := s) (e := b/2^23) (r := b%2^23) (.inr (.inr rfl))
    (by change b/2^23 < 255; omega) (by change b%2^23 < 2^23; omega)
    (by change w%2^32 = _ + (b/2^23*2^23+b%2^23); omega)
  rw [h]
  simp only [show f32.exponentBias = 127 from rfl,show f32.fracWidth = 23 from rfl]
  congr 1
  omega

theorem f32_bound (hf : (f32.ex false w).fin = true) :
    |((f32.ex false w).toRat : ℝ)| ≤ 2^128 := by
  have hb := f32_magnitude hf
  obtain ⟨s,_,_,he⟩ := f32_raw rfl hb
  rw [he,num_abs,Nat.cast_one,div_one]
  have hn : (((if w%2^31/2^23 = 0 then 0 else 2^23) + w%2^31%2^23 : Nat) : ℝ) ≤ 2^24 := by
    norm_cast; split <;> omega
  have hm : (2:ℝ)^((max (w%2^31/2^23) 1 : Nat) - (150:ℤ)) ≤ 2^(104:ℤ) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  exact (mul_le_mul hn hm (by positivity) (by positivity)).trans (by norm_num)

end

/-- What one element's conversion gives: its rounding, or any NaN. -/
theorem convert_gives {f g : Fmt} {m : Mode} {sf : Bool} {x y : Nat} :
    (AluOp.fcvt (.flt f) g 1 1 m false false sf).gives [x] y = match g.round m false sf (f.ex false x) with
      | some r => y == r
      | none => decide (y < 2^g.bits) && (g.model (y % 2^g.bits)).isNaN := by
  cases h : g.round m false sf (f.ex false x) <;>
    simp [AluOp.gives,AluOp.unspec,AluOp.apply,AluOp.lanes,CvtSrc.ex,cvtFtz,h,bits]

theorem Fmt.ex_nan {f : Fmt} {x : Nat} (h : (f.model x).isNaN = true) : f.ex false x = .nan false := by
  simp [Fmt.ex,Fmt.decode,h]

theorem Fmt.nan_open {f : Fmt} {x : Nat} {c : Bool} (h : f.ex false x = .nan c) : c = false := by
  unfold Fmt.ex at h
  dsimp only at h
  split at h
  · contradiction
  split at h <;> cases h
  rfl

theorem Fmt.ex_fin {f : Fmt} {x : Nat} (h : (f.ex false x).fin = true) : ∃ s n q, f.ex false x = .num s n 1 q := by
  obtain ⟨t,ht⟩ := Fmt.decode_fin h
  exact ⟨_,_,_,by rw [Fmt.ex,ht]⟩

/-- The four kinds of single-precision word. -/
theorem f32_word {w : Nat} (hw : w < 2^32) : (f32.ex false w).fin = true ∨ w = 0x7f800000 ∨ w = 0xff800000 ∨
    f32.ex false w = .nan false ∧ 0x7f800000 < w % 2^31 := by
  rcases lt_trichotomy (w % 2^31) (255*2^23) with h|h|h
  · obtain ⟨s,-,-,he⟩ := f32_raw rfl h
    exact .inl (by rw [he]; rfl)
  · omega
  · refine .inr (.inr (.inr ⟨Fmt.ex_nan ?_,h⟩))
    let v := f32.model w
    have hv : v.toNatBits = w % 2^32 := by
      change w / 2^0 % 2^32 = _
      simp
    change (v.expField == 2^8-1 && v.fracField != 0) = true
    rw [Model.expField_eq_internal_apply,Model.fracField_eq_internal_apply,Model.Internal.expField,Model.Internal.fracField,hv]
    change (((w % 2^32) >>> (23 : Nat)) &&& (2^8-1) == 2^8-1 && ((w % 2^32) &&& (2^23-1)) != 0) = true
    rw [Nat.shiftRight_eq_div_pow,Nat.and_two_pow_sub_one_eq_mod,Nat.and_two_pow_sub_one_eq_mod]
    simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne]
    omega

/-- A word that is no NaN is the rounding of its number. -/
theorem f32_round_word {w : Nat} (hw : w < 2^32) (h : ∀ c, f32.ex false w ≠ .nan c) :
    f32.round .rn false false (f32.ex false w) = some w := by
  rcases f32_word hw with h'|rfl|rfl|h'
  · exact f32_round_ex _ hw h'
  · rfl
  · rfl
  · exact (h _ h'.1).elim

/-- A number with 24 significant bits in range rounds to itself. -/
theorem f32_exact (s : Bool) {n : Nat} {q : ℤ} (hn : n < 2^24) (hq : -149 ≤ q) (hb : (n:ℝ)*2^q ≤ (2*2^23-1)*2^(104:ℤ)) :
    ∃ w, f32.round .rn false false (.num s n 1 q) = some w ∧ w ≤ f32.sign s + f32.maxFin ∧ (f32.ex false w).fin = true ∧
      val f32 w = ((Ex.num s n 1 q).toRat : ℝ) := by
  obtain ⟨L,hl,hi,lo,r,hr,hm⟩ := f32.grid_rn s n (by decide : 0 < 1) q
  rw [Nat.cast_one,div_one] at hi lo hr
  obtain ⟨hu,hn',ht⟩ := Fmt.rn_fits (.inr (.inr rfl)) hb hl hi lo hr
  obtain ⟨hf,hv⟩ := Fmt.ex_place (.inr (.inr rfl)) s hl hu hn' ht
  refine ⟨_,by simp [Fmt.round,hm,ht,show f32.low = 0 from rfl],Nat.add_le_add_left ht _,hf,hv.trans ?_⟩
  have low : L ≤ q+23 := by
    rcases hl.eq_or_lt with h|h
    · change (1:ℤ)-127 = L at h; omega
    have := (lo h).trans_lt (mul_lt_mul_of_pos_right (show (n:ℝ) < 2^(24:ℤ) by exact_mod_cast hn) (by positivity : (0:ℝ) < 2^q))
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
  rw [num_value,eq,mul_assoc]
  congr 1
  rw [Nat.cast_one,div_one,Nat.cast_mul,mul_assoc,Nat.cast_pow,Nat.cast_ofNat,← zpow_natCast,← zpow_add₀ two_ne_zero]
  congr 2
  change (k:ℤ)+(L-23) = q
  omega

theorem bf16_num {x : Nat} (h : (bf16.ex false x).fin = true) :
    ∃ s n q, bf16.ex false x = .num s n 1 q ∧ n < 2^8 ∧ -133 ≤ q ∧ q ≤ 120 := by
  obtain ⟨t,ht⟩ := Fmt.decode_fin h
  let v := bf16.model x
  have hf : v.fracField < 2^7 := v.fracField_lt_pow2
  have he : v.expField < 2^8 := v.expField_lt_pow2
  rw [Fmt.ex,ht]
  refine ⟨_,_,_,rfl,?_⟩
  rw [Fmt.decode] at ht
  dsimp only at ht
  split at ht
  · contradiction
  next hv =>
    have hn : v.expField ≠ 255 := by
      change ¬ ((v.expField == 255 && v.fracField != 0) || (v.expField == 255 && v.fracField == 0)) = true at hv
      intro hx
      by_cases hz : v.fracField = 0 <;> simp [hx,hz] at hv
    obtain rfl := Option.some.inj ht
    simp only [Bool.false_and,Bool.false_eq_true,↓reduceIte]
    change (if v.signBit then -((if v.expField == 0 then 0 else 2^7) + (v.fracField : ℤ))
        else (if v.expField == 0 then 0 else 2^7) + (v.fracField : ℤ)).natAbs < 2^8 ∧
      -133 ≤ ((max v.expField 1 : Nat):ℤ) - 127 - 7 ∧ ((max v.expField 1 : Nat):ℤ) - 127 - 7 ≤ 120
    refine ⟨by split_ifs <;> omega,by omega,by omega⟩

/-- **Widening `bf16` is exact.** -/
theorem widen_exact {x f : Nat} (g : (AluOp.fcvt (.flt bf16) f32 1 1 .rn false false false).gives [x] f) :
    ((bf16.ex false x).fin = true ∧ (f32.ex false f).fin = true ∧ val f32 f = val bf16 x) ∨
    (∃ s, bf16.ex false x = .inf s ∧ f32.ex false f = .inf s) ∨
    ((∃ c, bf16.ex false x = .nan c) ∧ f32.ex false f = .nan false) := by
  rw [convert_gives] at g
  cases h : bf16.ex false x with
  | nan c =>
    obtain rfl := Fmt.nan_open h
    simp [h,Fmt.round] at g
    refine .inr (.inr ⟨⟨_,rfl⟩,?_⟩)
    rw [← f32_ex_mod]
    exact Fmt.ex_nan g.2
  | inf s =>
    refine .inr (.inl ⟨s,rfl,?_⟩)
    rw [h] at g
    cases s <;> (rw [show f = _ from beq_iff_eq.mp g]; rfl)
  | num s n d q =>
    obtain ⟨s,n,q,h',hn,lo,hi⟩ := bf16_num (x := x) (by rw [h]; rfl)
    have hb : (n:ℝ)*2^q ≤ (2*2^23-1)*2^(104:ℤ) := by
      refine (mul_le_mul (show (n:ℝ) ≤ 255 by exact_mod_cast Nat.le_of_lt_succ hn)
        (zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) hi) (by positivity) (by norm_num)).trans ?_
      norm_num
    obtain ⟨w,hr,-,hf,hv⟩ := f32_exact s (by omega) (by omega) hb
    rw [h',hr] at g
    obtain rfl : f = w := by simpa using g
    refine .inl ⟨rfl,hf,?_⟩
    rw [hv,val,h']

/-! ## Clamping -/

/-- `y` held within `±t`. -/
noncomputable def clamp (t y : ℝ) : ℝ := max (-t) (min t y)

theorem clamp_lip (t y p : ℝ) : |clamp t p - clamp t y| ≤ |p - y| := by
  unfold clamp
  refine (abs_max_sub_max_le_max ..).trans ?_
  rw [sub_self,abs_zero,max_eq_right (abs_nonneg _)]
  refine (abs_min_sub_min_le_max ..).trans ?_
  rw [sub_self,abs_zero,max_eq_right (abs_nonneg _)]

theorem clamp_self {t y : ℝ} (h : |y| ≤ t) : clamp t y = y := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp h
  rw [clamp,min_eq_right h₂,max_eq_right h₁]

theorem clamp_neg {t : ℝ} (ht : 0 ≤ t) (y : ℝ) : clamp t (-y) = -clamp t y := by
  rw [clamp,clamp,max_min_distrib_left,max_eq_right (by linarith : -t ≤ t),← min_neg_neg,neg_neg,max_neg_neg]

theorem clamp_top {t y : ℝ} (ht : 0 ≤ t) (h : t ≤ y) : clamp t y = t := by
  rw [clamp,min_eq_left h,max_eq_right (by linarith)]

theorem clamp_near {t y p k d : ℝ} (ht : 0 ≤ t) (hk : 1 ≤ k) (h : |p - y| ≤ max (|y| / k) d) :
    |clamp t p - clamp t y| ≤ max (|clamp t y| / k) d := by
  rcases le_max_iff.mp h with near|h
  · refine le_max_of_le_left ?_
    have pos {y p : ℝ} (hy : t ≤ y) (h : |p - y| ≤ y / k) : |clamp t p - t| ≤ t / k := by
      have low : t - t / k ≤ y - y / k := by
        have := mul_le_mul_of_nonneg_right hy (sub_nonneg.mpr (inv_le_one_of_one_le₀ hk))
        simpa only [mul_sub,mul_one,← div_eq_mul_inv] using this
      have : 0 ≤ t / k := by positivity
      rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (max_le (by linarith) (min_le_left ..))),sub_le_comm]
      exact le_max_of_le_right (le_min (by linarith) (by linarith [(abs_le.mp h).1]))
    rcases le_total |y| t with hy|hy
    · rw [clamp_self hy]
      exact (clamp_self hy ▸ clamp_lip t y p).trans near
    rcases le_total 0 y with s|s
    · rw [abs_of_nonneg s] at hy near
      rw [clamp_top ht hy,abs_of_nonneg ht]
      exact pos hy near
    · rw [abs_of_nonpos s] at hy near
      have near := pos (p := -p) hy (by rwa [neg_sub_neg,abs_sub_comm])
      have low := clamp_neg ht y
      rw [clamp_top ht hy] at low
      rw [show clamp t y = -t by linarith,abs_neg,abs_of_nonneg ht,abs_sub_comm]
      rwa [clamp_neg ht,show -clamp t p - t = -t - clamp t p by ring] at near
  · exact le_max_of_le_right ((clamp_lip ..).trans h)


theorem clamp_signed {t a : ℝ} (ht : 0 ≤ t) (ha : 0 ≤ a) (s : Bool) :
    clamp t ((if s then -1 else 1) * a) = (if s then -1 else 1) * min t a := by
  have : clamp t a = min t a := max_eq_right (by have := le_min ht ha; linarith)
  cases s <;> simp [clamp_neg ht,this]

/-! ## Rounding within `±448` -/

/-- What a number, or an infinity, is within `±448`. -/
noncomputable def clip : Ex → ℝ
  | .nan _ => 0
  | .inf s => (if s then -1 else 1) * 448
  | .num s n d q => clamp 448 (Ex.num s n d q).toRat

theorem clip_fin {e : Ex} (h : e.fin = true) : clip e = clamp 448 e.toRat := by
  cases e <;> first | rfl | contradiction

theorem clip_num (s : Bool) (n d : Nat) (q : ℤ) : clip (.num s n d q) = (if s then -1 else 1) * min 448 ((n:ℝ)/d*2^q) := by
  rw [clip,num_value,clamp_signed (by norm_num) (by positivity)]

set_option maxRecDepth 4096 in
/-- **Rounding to single precision, seen within `±448`**: an overflow changes nothing there. -/
theorem f32_clip (s : Bool) (n : Nat) {d : Nat} (hd : 0 < d) (q : ℤ) : ∃ w, f32.round .rn false false (.num s n d q) = some w ∧
    (∀ c, f32.ex false w ≠ .nan c) ∧
    |clip (f32.ex false w) - clip (.num s n d q)| ≤ max (|clip (.num s n d q)| / 2^24) (1/2^150) := by
  by_cases hb : |((Ex.num s n d q).toRat : ℝ)| ≤ 2^127
  · obtain ⟨w,hr,hf,he,-⟩ := f32_nearest s hd hb
    refine ⟨w,hr,fun c hc => (by rw [hc] at hf; contradiction),?_⟩
    rw [clip_fin hf]
    exact clamp_near (by norm_num) (by norm_num) he
  rw [num_abs,not_le] at hb
  obtain ⟨L,hl,hi,lo,r,hr,hm⟩ := f32.grid_rn s n hd q
  have hL : 127 ≤ L := by
    have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp (show (2:ℝ)^(127:ℤ) < _ from (by exact_mod_cast hb.trans hi))
    omega
  have big : clip (.num s n d q) = (if s then -1 else 1) * 448 := by
    rw [clip_num,min_eq_left (le_trans (by norm_num) hb.le)]
  suffices ∃ w, f32.round .rn false false (.num s n d q) = some w ∧ (∀ c, f32.ex false w ≠ .nan c) ∧
      clip (f32.ex false w) = (if s then -1 else 1) * 448 by
    obtain ⟨w,hw,nn,eq⟩ := this
    exact ⟨w,hw,nn,by rw [eq,big,sub_self,abs_zero]; positivity⟩
  by_cases ht : ((L+f32.exponentBias-1)*2^f32.fracWidth+r).toNat ≤ f32.maxFin
  · have hr' : 2^23 ≤ r := by
      have := mul_le_mul_of_nonneg_right (lo (by change (1:ℤ)-127 < L; omega)) (by positivity : (0:ℝ) ≤ 2^((f32.fracWidth:ℤ)-L))
      rw [← zpow_add₀ two_ne_zero,add_sub_cancel,zpow_natCast] at this
      change (2:ℝ)^23 ≤ _ at this
      by_contra! h
      have : (r:ℝ)+1 ≤ 2^23 := by exact_mod_cast Nat.succ_le_of_lt h
      linarith [(abs_le.mp hr).1]
    obtain ⟨hf,hv⟩ := Fmt.ex_place (.inr (.inr rfl)) s hl (by
      change _ ≤ 2139095039 at ht
      change ((L+127-1)*2^23+r).toNat ≤ _ at ht
      change r ≤ 2*2^23
      omega) (fun _ => hr') ht
    refine ⟨f32.sign s + ((L+f32.exponentBias-1)*2^f32.fracWidth+r).toNat,?_,fun c hc => (by rw [hc] at hf; contradiction),?_⟩
    · rw [Fmt.round,hm,ite_eq_left ht]
      simp [show f32.low = 0 from rfl]
    rw [clip_fin hf,hv,mul_assoc,clamp_signed (by norm_num) (by positivity),min_eq_left]
    refine le_trans ?_ (mul_le_mul (show (2:ℝ)^23 ≤ r by exact_mod_cast hr')
      (zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show (104:ℤ) ≤ L-(f32.fracWidth:ℤ) by change 104 ≤ L-23; omega)) (by positivity) (by positivity))
    norm_num
  · refine ⟨f32.sign s + 0x7f800000,?_,?_⟩
    · rw [Fmt.round,hm,ite_eq_right ht]
      cases s <;> rfl
    · cases s <;> exact ⟨fun c => by rintro ⟨⟩,rfl⟩

private theorem e4m3_code : ∀ s, ∀ i < 15, ∀ r < 17, i = 0 ∨ 8 ≤ r → i*8+r ≤ 126 → e4m3.ex false (e4m3.sign s + (i*8+r)) =
    if r < 16 then .num s r 1 ((i:ℤ)-9) else .num s 8 1 ((i:ℤ)-8) := by decide +kernel

/-- **Rounding to `e4m3` with saturation**: within a 17th, or `2⁻¹⁰` where that is more. -/
theorem e4m3_clip {p : Nat} (hp : ∀ c, f32.ex false p ≠ .nan c) : ∃ w, e4m3.round .rn false true (f32.ex false p) = some w ∧
    (e4m3.ex false w).fin = true ∧
    |val e4m3 w - clip (f32.ex false p)| ≤ max (|clip (f32.ex false p)| / 17) (1/2^10) := by
  have last (s : Bool) : (e4m3.ex false (e4m3.sign s + e4m3.maxFin)).fin = true ∧
      val e4m3 (e4m3.sign s + e4m3.maxFin) = (if s then -1 else 1) * 448 := by
    have : e4m3.ex false (e4m3.sign s + e4m3.maxFin) = .num s 14 1 5 := by revert s; decide +kernel
    rw [val,this,num_value]
    exact ⟨rfl,by norm_num⟩
  suffices ∃ w, e4m3.round .rn false true (f32.ex false p) = some w ∧ (e4m3.ex false w).fin = true ∧
      ∃ (s : Bool) (t a : ℝ), val e4m3 w = (if s then -1 else 1) * t ∧ clip (f32.ex false p) = (if s then -1 else 1) * a ∧
        0 ≤ a ∧ |t-a| ≤ max (a/17) (1/2^10) by
    obtain ⟨w,hr,hf,s,t,a,ht,ha,pos,h⟩ := this
    refine ⟨w,hr,hf,?_⟩
    rw [ht,ha,← mul_sub,abs_mul,abs_mul,show |if s then (-1:ℝ) else 1| = 1 by cases s <;> simp,one_mul,one_mul,abs_of_nonneg pos]
    exact h
  cases h : f32.ex false p with
  | nan c => exact (hp c h).elim
  | inf s => exact ⟨e4m3.sign s + e4m3.maxFin,by cases s <;> rfl,(last s).1,s,448,448,(last s).2,rfl,by norm_num,by norm_num⟩
  | num s n d q =>
    have hd : 0 < d := by
      obtain ⟨_,_,_,h'⟩ := Fmt.ex_fin (f := f32) (x := p) (by rw [h]; rfl)
      rw [h] at h'
      cases h'; decide
    obtain ⟨L,hl,hi,lo,r,hr,hm⟩ := e4m3.grid_rn s n hd q
    have pos : 0 ≤ (n:ℝ)/d*2^q := by positivity
    rw [clip_num]
    generalize (n:ℝ)/d*2^q = a at *
    change -6 ≤ L at hl
    change -6 < L → _ at lo
    change |(r:ℝ) - a*2^(3-L)| ≤ 1/2 at hr
    change _ = ((L+7-1)*8+r).toNat at hm
    -- `z` counts `a` in units `u` of the last place
    obtain ⟨z,u,hu,hz,rfl⟩ : ∃ z u, u = (2:ℝ)^(L-3) ∧ z = a*2^(3-L) ∧ a = z*u :=
      ⟨_,_,rfl,rfl,by rw [mul_assoc,← zpow_add₀ two_ne_zero]; simp⟩
    have up : 0 < u := by rw [hu]; positivity
    rw [← hz] at hr
    have h8 : (2:ℝ)^L = 8*u := by rw [hu,zpow_sub₀ two_ne_zero]; norm_num; ring
    rw [zpow_add₀ two_ne_zero,h8,zpow_one] at hi
    have hz16 : z < 16 := by nlinarith
    have hz8 : -6 < L → 8 ≤ z := fun h => by have := lo h; rw [h8] at this; nlinarith
    obtain ⟨hr₁,hr₂⟩ := abs_le.mp hr
    have r16 : r ≤ 16 := by
      by_contra! h
      have : (17:ℝ) ≤ r := by exact_mod_cast h
      linarith
    have r8 : -6 < L → 8 ≤ r := fun h => by
      by_contra! h'
      have : (r:ℝ)+1 ≤ 8 := by exact_mod_cast h'
      linarith [hz8 h]
    by_cases ht : (L+7-1)*8+r ≤ 126
    · obtain ⟨i,hi'⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ L+6 by omega)
      have code := e4m3_code s i (by omega) r (by omega) (by omega) (by omega)
      refine ⟨e4m3.sign s + (i*8+r),?_,?_,s,r*u,_,?_,rfl,by positivity,?_⟩
      · rw [Fmt.round,hm,show ((L+7-1)*8+r).toNat = i*8+r by omega,ite_eq_left (by change _ ≤ 126; omega)]
        simp [show e4m3.low = 0 from rfl]
      · rw [code]; split <;> rfl
      · rw [val,code,hu,show L-3 = (i:ℤ)-9 by omega]
        split
        · rw [num_value]; simp
        · rw [show r = 16 by omega,num_value,show (i:ℤ)-8 = (i:ℤ)-9+1 by ring,zpow_add₀ two_ne_zero]
          simp only [Nat.cast_ofNat,Nat.cast_one,zpow_one]; ring
      · by_cases over : z*u ≤ 448
        · rw [min_eq_right over,← sub_mul,abs_mul,abs_of_pos up]
          rcases hl.eq_or_lt with h|h
          · refine le_max_of_le_right ((mul_le_mul_of_nonneg_right hr up.le).trans ?_)
            rw [hu,← h]; norm_num
          · refine le_max_of_le_left ?_
            rw [mul_div_right_comm]
            refine mul_le_mul_of_nonneg_right ?_ up.le
            rcases lt_or_ge z (17/2) with h'|h'
            · have : r ≤ 8 := by
                by_contra! h
                have : (9:ℝ) ≤ r := by exact_mod_cast h
                linarith
              rw [show r = 8 by have := r8 h; omega,abs_sub_comm,abs_of_nonneg (by push_cast; linarith [hz8 h])]
              push_cast; linarith
            · linarith
        · rw [not_le] at over
          have hL : L = 8 := by
            by_contra! ne
            have : u ≤ 2^(4:ℤ) := hu ▸ zpow_le_zpow_right₀ (by norm_num) (by omega)
            norm_num at this
            nlinarith
          have hu : u = 32 := by rw [hu,hL]; norm_num
          rw [hu] at over ⊢
          have : r = 14 := by
            have : 13 < r := by
              have : (13:ℝ) < r := by linarith
              exact_mod_cast this
            omega
          rw [min_eq_left over.le,this]
          norm_num
    · refine ⟨_,?_,(last s).1,s,448,_,(last s).2,rfl,by positivity,?_⟩
      · rw [Fmt.round,hm,ite_eq_right (by change ¬ _ ≤ 126; omega)]
        simp [show e4m3.low = 0 from rfl]
      · rw [min_eq_left]
        · norm_num
        rcases (show L = 8 ∧ 15 ≤ r ∨ 9 ≤ L by omega) with ⟨h,h'⟩|h
        · have : (15:ℝ) ≤ r := by exact_mod_cast h'
          have : u = 32 := by rw [hu,h]; norm_num
          nlinarith
        · have : (2:ℝ)^(6:ℤ) ≤ u := hu ▸ zpow_le_zpow_right₀ (by norm_num) (by omega)
          norm_num at this
          nlinarith [hz8 (by omega)]

/-! ## Order -/

theorem level_fin {e : Ex} (h : e.fin = true) : level e = (e.toRat : ℝ) := by
  cases e <;> first | rfl | contradiction

theorem level_abs {e : Ex} (h : e.fin = true) : level (e.withSign false) = (|(e.toRat : ℝ)| : ℝ) := by
  cases e with
  | num s n d q => rw [num_abs,Ex.withSign,level,num_value]; simp
  | _ => contradiction

/-- From +0 to `+∞` a larger word is a larger number. -/
theorem level_mono {a b : Nat} (h : a ≤ b) (hb : b ≤ 0x7f800000) : level (f32.ex false a) ≤ level (f32.ex false b) := by
  rcases hb.eq_or_lt with rfl|hb
  · exact le_top
  let g (b : Nat) : ℝ := ((if b/2^23 = 0 then 0 else 2^23) + b%2^23 : Nat) * 2^((max (b/2^23) 1 : Nat) - (150:ℤ))
  have eq {b : Nat} (hb : b < 0x7f800000) : level (f32.ex false b) = (g b : ℝ) := by
    obtain ⟨s,hs,-,he⟩ := f32_raw (w := b) (b := b) (Nat.mod_eq_of_lt (by omega)) (by omega)
    cases s
    · rw [he,level,num_value]; simp [g]
    · change b % 2^32 = 2^31 + b at hs; omega
  rw [eq hb,eq (h.trans_lt hb),EReal.coe_le_coe_iff]
  refine monotone_nat_of_le_succ (f := g) (fun n => ?_) h
  by_cases carry : (n+1)%2^23 = 0
  · have e₁ : (n+1)/2^23 = n/2^23+1 := by omega
    have e₂ : n%2^23+1 = 2^23 := by omega
    simp only [g,carry,e₁]
    by_cases hz : n/2^23 = 0
    · rw [hz]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      norm_cast; simp; omega
    · rw [show (max (n/2^23+1) 1 : Nat) - (150:ℤ) = 1 + ((max (n/2^23) 1 : Nat) - (150:ℤ)) by omega,zpow_add₀ two_ne_zero,← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      simp only [hz,↓reduceIte,zpow_one]
      norm_cast; simp; omega
  · have e₁ : (n+1)/2^23 = n/2^23 := by omega
    simp only [g,e₁]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    norm_cast; omega

theorem level_nonneg {b : Nat} (hb : b ≤ 0x7f800000) : 0 ≤ level (f32.ex false b) := by
  refine le_trans (le_of_eq ?_) (level_mono (Nat.zero_le b) hb)
  rw [level_fin rfl,f32_zero]
  rfl

/-- `max.f32` of two words is one of them, the higher. -/
private theorem pick_level (x y : Nat) : let p := Ex.pick true false (f32.ex false x) (f32.ex false y)
    (p = f32.ex false x ∨ p = f32.ex false y) ∧ level p = level (f32.ex false x) ⊔ level (f32.ex false y) := by
  have cmp := @f32_cmp x y
  generalize f32.ex false x = a at *
  generalize f32.ex false y = b at *
  suffices (Ex.pick true false a b = a ∧ level b ≤ level a) ∨ (Ex.pick true false a b = b ∧ level a ≤ level b) from
    this.elim (fun ⟨h,le⟩ => ⟨.inl h,by rw [h,sup_eq_left.mpr le]⟩) (fun ⟨h,le⟩ => ⟨.inr h,by rw [h,sup_eq_right.mpr le]⟩)
  cases a with
  | nan => exact .inr ⟨rfl,bot_le⟩
  | inf s => cases b with
    | nan => exact .inl ⟨rfl,bot_le⟩
    | inf t => cases s <;> cases t <;> simp [Ex.pick,Ex.cmp,Ex.isNeg,level]
    | num => cases s <;> simp [Ex.pick,Ex.cmp,level]
  | num s n d q => cases b with
    | nan => exact .inl ⟨rfl,bot_le⟩
    | inf t => cases t <;> simp [Ex.pick,Ex.cmp,level]
    | num t m e k =>
      have cmp := cmp rfl rfl
      rcases lt_trichotomy ((Ex.num s n d q).toRat : ℝ) ((Ex.num t m e k).toRat : ℝ) with h|h|h
      · rw [compare_lt_iff_lt.mpr h] at cmp
        exact .inr ⟨by simp [Ex.pick,cmp],EReal.coe_le_coe h.le⟩
      · rw [compare_eq_iff_eq.mpr h] at cmp
        cases s
        · exact .inl ⟨by simp [Ex.pick,cmp,Ex.isNeg],EReal.coe_le_coe h.ge⟩
        · exact .inr ⟨by simp [Ex.pick,cmp,Ex.isNeg],EReal.coe_le_coe h.le⟩
      · rw [compare_gt_iff_gt.mpr h] at cmp
        exact .inl ⟨by simp [Ex.pick,cmp],EReal.coe_le_coe h.le⟩

end Lachesis.Float

namespace Lachesis.Cast
open Lachesis.Float

/-! ## The cast -/

/-- What the three roundings lose together, on reals: `C` is the exact scaled number within `±448`. -/
private theorem total {V P C W S : ℝ} (hS : 0 < S) (top : S ≤ 2^128) (hv : |V-P| ≤ max (|P| / 17) (1/2^10))
    (hp : |P-C| ≤ max (|C| / 2^24) (1/2^150)) (hw : |W-1/S| ≤ max (|1/S| / 2^24) (1/2^150)) :
    |V*W - C/S| ≤ max (6/100*|C/S|) (1/1000/S) := by
  obtain ⟨T,rfl⟩ : ∃ T, W = T/S := ⟨W*S,by field_simp⟩
  have hT : |T-1| ≤ 1/2^22 := by
    rw [← sub_div,abs_div,abs_of_pos hS,div_le_iff₀ hS] at hw
    refine hw.trans ?_
    rw [abs_of_pos (by positivity : 0 < 1/S),max_mul_of_nonneg _ _ hS.le]
    refine max_le ?_ ?_
    · rw [show 1/S/2^24*S = 1/2^24 by field_simp]; norm_num
    · linarith
  rw [← mul_div_assoc,← sub_div,abs_div,abs_div,abs_of_pos hS,← mul_div_assoc,max_div_div_right hS.le]
  refine div_le_div_of_nonneg_right ?_ hS.le
  have hVT : |V*T-C| ≤ |V-P| + |P-C| + |V| / 2^22 := by
    have : V*T-C = (V-P) + (P-C) + V*(T-1) := by ring
    rw [this]
    refine (abs_add_three ..).trans (add_le_add_right ?_ _)
    rw [abs_mul,div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left hT (abs_nonneg _)
  have h₁ : |V| ≤ |P| + |V-P| := by simpa using abs_add_le P (V-P)
  have h₂ : |P| ≤ |C| + |P-C| := by simpa using abs_add_le C (P-C)
  have h₃ : |P-C| ≤ |C| / 2^24 + 1/2^150 := hp.trans (max_le_add_of_nonneg (by positivity) (by positivity))
  have h₄ := abs_nonneg C
  norm_num at h₃ hVT hv ⊢
  rcases hv with hv|hv <;> rcases le_total |C| (1/61) with h|h
  · right; linarith
  · left; linarith
  · right; linarith
  · left; linarith

set_option maxRecDepth 4096 in
/-- A finite scale's reciprocal. -/
theorem reciprocal_near {y w : Nat} (r : Reciprocal y w) (fy : (f32.ex false y).fin = true) (big : 1/2^120 ≤ val f32 y) :
    (f32.ex false w).fin = true ∧ |val f32 w - 1/val f32 y| ≤ max (|1/val f32 y| / 2^24) (1/2^150) := by
  have pos : 0 < val f32 y := lt_of_lt_of_le (by positivity) big
  have small : |1/val f32 y| ≤ 2^127 := by
    rw [abs_of_pos (by positivity),one_div]
    exact (inv_anti₀ (by positivity) big).trans (by norm_num)
  obtain ⟨s,n,q,hy⟩ := Fmt.ex_fin fy
  have nz : n ≠ 0 := by rintro rfl; simp [val,hy,num_value] at pos
  have div : (f32.ex false one).div (f32.ex false y) = .num s 8388608 n (-23-q) := by
    rw [hy,show f32.ex false one = .num false 8388608 1 (-23) from rfl,Ex.div,ite_eq_right nz]
    simp
  have eq : ((Ex.num s 8388608 n (-23-q)).toRat : ℝ) = 1/val f32 y := by
    rw [val,hy,num_value,num_value,zpow_sub₀ two_ne_zero]
    cases s <;> norm_num <;> ring
  rw [← eq] at small ⊢
  obtain ⟨p,hp,hf,he,-⟩ := f32_nearest s (Nat.pos_of_ne_zero nz) small
  obtain rfl : w = p := f32_scalar r (by rw [← div] at hp; exact hp)
  exact ⟨hf,he⟩

/-- **A stored number, scaled back**: within 6 % of the element, or of `±448/S` beyond it, or `0.001/S` where that is more. -/
theorem cast_close {x y v w : Nat} (c : Converts x y v) (r : Reciprocal y w) (fx : (bf16.ex false x).fin = true)
    (fy : (f32.ex false y).fin = true) (big : 1/2^120 ≤ val f32 y) :
    let S := val f32 y
    let c := max (-(448/S)) (min (448/S) (val bf16 x))
    (e4m3.ex false v).fin = true ∧ (f32.ex false w).fin = true ∧ |val e4m3 v * val f32 w - c| ≤ max (6/100 * |c|) (1/1000 / S) := by
  obtain ⟨f,p,g₁,g₂,g₃⟩ := c
  obtain ⟨fw,hw⟩ := reciprocal_near r fy big
  have pos : 0 < val f32 y := lt_of_lt_of_le (by positivity) big
  obtain ⟨-,ff,eq⟩ | ⟨s,h,-⟩ | ⟨⟨_,h⟩,-⟩ := widen_exact g₁
  rotate_left
  · rw [h] at fx; contradiction
  · rw [h] at fx; contradiction
  obtain ⟨s,n,q,hm,hz⟩ : ∃ s n q, (f32.ex false y).mul (f32.ex false f) = .num s n 1 q ∧
      ((Ex.num s n 1 q).toRat : ℝ) = val f32 y * val bf16 x := by
    obtain ⟨s,n,q,hy⟩ := Fmt.ex_fin fy
    obtain ⟨t,m,k,hf⟩ := Fmt.ex_fin ff
    rw [← eq,val,val,hy,hf]
    refine ⟨_,_,_,rfl,?_⟩
    cases s <;> cases t <;>
      simp [num_value,zpow_add₀ (two_ne_zero : (2:ℝ) ≠ 0)] <;> ring
  obtain ⟨p',hp,nn,near⟩ := f32_clip s n (by decide : 0 < 1) q
  obtain rfl : p = p' := f32_scalar g₂ (by rw [← hm] at hp; exact hp)
  obtain ⟨v',hv,fv,near'⟩ := e4m3_clip nn
  rw [convert_gives,hv] at g₃
  obtain rfl : v = v' := by simpa using g₃
  refine ⟨fv,fw,?_⟩
  have top : val f32 y ≤ 2^128 := (le_abs_self _).trans (f32_bound fy)
  have := total pos top near' near hw
  rwa [clip,hz,show clamp 448 (val f32 y * val bf16 x) / val f32 y = max (-(448/val f32 y)) (min (448/val f32 y) (val bf16 x)) by
    rw [clamp,← max_div_div_right pos.le,← min_div_div_right pos.le,neg_div,mul_div_cancel_left₀ _ pos.ne']] at this

/-- An infinity is stored as the largest number of its sign. -/
theorem cast_inf {x y v : Nat} {s : Bool} (c : Converts x y v) (hx : bf16.ex false x = .inf s) (fy : (f32.ex false y).fin = true)
    (pos : 0 < val f32 y) : (e4m3.ex false v).fin = true ∧ val e4m3 v = if s then -448 else 448 := by
  obtain ⟨f,p,g₁,g₂,g₃⟩ := c
  obtain ⟨h,-⟩ | ⟨t,h,hf⟩ | ⟨⟨_,h⟩,-⟩ := widen_exact g₁ <;> rw [hx] at h
  · contradiction
  · cases h
    have hm : (f32.ex false y).mul (f32.ex false f) = .inf s := by
      obtain ⟨t,n,q,hy⟩ := Fmt.ex_fin fy
      rw [val,hy,num_value] at pos
      rw [hf,hy]
      cases t
      · have : n ≠ 0 := fun h => by simp [h] at pos
        simp [Ex.mul,this]
      · exact (pos.not_ge (by simp; positivity)).elim
    have hp : f32.ex false p = .inf s := by
      cases s <;> (rw [f32_scalar g₂ (by change f32.round _ _ _ (Ex.mul _ _) = _; rw [hm]; rfl)]; rfl)
    rw [convert_gives,hp] at g₃
    cases s
    · obtain rfl : v = 0x7e := beq_iff_eq.mp g₃
      rw [val,show e4m3.ex false 0x7e = .num false 14 1 5 from rfl,num_value]
      exact ⟨rfl,by norm_num⟩
    · obtain rfl : v = 0xfe := beq_iff_eq.mp g₃
      rw [val,show e4m3.ex false 0xfe = .num true 14 1 5 from rfl,num_value]
      exact ⟨rfl,by norm_num⟩
  · contradiction

/-- A NaN is stored as a NaN. -/
theorem cast_nan {x y v : Nat} {b : Bool} (c : Converts x y v) (hx : bf16.ex false x = .nan b) : e4m3.ex false v = .nan false := by
  obtain ⟨f,p,g₁,g₂,g₃⟩ := c
  obtain ⟨h,-⟩ | ⟨t,h,-⟩ | ⟨-,hf⟩ := widen_exact g₁
  · rw [hx] at h; contradiction
  · rw [hx] at h; contradiction
  have hm : (f32.ex false y).mul (f32.ex false f) = .nan false := by rw [hf]; cases f32.ex false y <;> rfl
  have hp := Fmt.ex_nan ((AluOp.gives_flt_none (by change f32.round _ _ _ (Ex.mul _ _) = _; rw [hm]; rfl)).mp g₂).2
  rw [convert_gives,hp] at g₃
  obtain ⟨lt,nan⟩ := Bool.and_eq_true_iff.mp g₃
  rw [Nat.mod_eq_of_lt (of_decide_eq_true lt)] at nan
  exact Fmt.ex_nan nan

/-! ## The maximum -/

/-- **`|x|` is exact**, and a word from +0 to `+∞` unless `x` is a NaN. -/
theorem magnitude_level {x m : Nat} (g : Magnitude x m) : level (f32.ex false m) = level ((bf16.ex false x).withSign false) ∧
    (m ≤ 0x7f800000 ∨ (∃ c, bf16.ex false x = .nan c) ∧ f32.ex false m = .nan false) := by
  obtain ⟨f,g₁,g₂⟩ := g
  obtain ⟨fx,ff,eq⟩ | ⟨s,h,hf⟩ | ⟨⟨c,h⟩,hf⟩ := widen_exact g₁
  · obtain ⟨s,-,-,he⟩ := f32_raw rfl (f32_magnitude ff)
    have hb := f32_magnitude ff
    rw [level_abs fx,← val,← eq,val,he,num_abs,Nat.cast_one,div_one]
    generalize hn : (if f%2^31/2^23 = 0 then 0 else 2^23) + f%2^31%2^23 = n at he ⊢
    generalize hq : ((max (f%2^31/2^23) 1 : Nat) - (150:ℤ)) = q at he ⊢
    have n24 : n < 2^24 := by rw [← hn]; split <;> omega
    obtain ⟨w,hr,le,fw,hw⟩ := f32_exact false n24 (by omega : -149 ≤ q) (mul_le_mul
      (show (n:ℝ) ≤ 2*2^23-1 by rw [le_sub_iff_add_le]; exact_mod_cast n24) (zpow_le_zpow_right₀ (by norm_num) (by omega)) (by positivity) (by norm_num))
    obtain rfl : m = w := f32_scalar g₂ (by rw [← hr]; change f32.round _ _ _ (Ex.withSign _ _) = _; rw [he]; rfl)
    refine ⟨?_,.inl (le.trans (by decide))⟩
    rw [level_fin fw,← val,hw,num_value]
    simp
  · have : m = 0x7f800000 := f32_scalar g₂ (by change f32.round _ _ _ (Ex.withSign _ _) = _; rw [hf]; rfl)
    rw [this,h]
    exact ⟨rfl,.inl le_rfl⟩
  · have := Fmt.ex_nan ((AluOp.gives_flt_none (by change f32.round _ _ _ (Ex.withSign _ _) = _; rw [hf]; rfl)).mp g₂).2
    rw [this,h]
    exact ⟨rfl,.inr ⟨⟨_,rfl⟩,rfl⟩⟩

/-- **The larger of two floats is the higher**, and one of the two unless both are NaNs. -/
theorem larger_level {a b v : Nat} (ha : a < 2^32) (hb : b < 2^32) (g : Larger a b v) :
    level (f32.ex false v) = level (f32.ex false a) ⊔ level (f32.ex false b) ∧ (v = a ∨ v = b ∨ f32.ex false v = .nan false) := by
  have go {a b : Nat} (ha : a < 2^32) (hb : b < 2^32) (g : (AluOp.flt (.pick true false 2) f32 1 .rn false false).gives [a,b] v) :
      level (f32.ex false v) = level (f32.ex false a) ⊔ level (f32.ex false b) ∧ (v = a ∨ v = b ∨ f32.ex false v = .nan false) := by
    obtain ⟨one,eq⟩ := pick_level a b
    obtain ⟨c,hc,which,pick⟩ : ∃ c < 2^32, (c = a ∨ c = b) ∧ Ex.pick true false (f32.ex false a) (f32.ex false b) = f32.ex false c :=
      one.elim (⟨a,ha,.inl rfl,·⟩) (⟨b,hb,.inr rfl,·⟩)
    rw [← eq,pick]
    by_cases nan : ∃ k, f32.ex false c = .nan k
    · obtain ⟨k,hk⟩ := nan
      obtain rfl := Fmt.nan_open hk
      have := Fmt.ex_nan ((AluOp.gives_flt_none (by change f32.round _ _ _ (Ex.pick _ _ _ _) = _; rw [pick,hk]; rfl)).mp g).2
      exact ⟨by rw [this,hk],.inr (.inr this)⟩
    · obtain rfl : v = c := f32_scalar g (by
        change f32.round _ _ _ (Ex.pick _ _ _ _) = _
        rw [pick]; exact f32_round_word hc (not_exists.mp nan))
      exact ⟨rfl,which.imp_right .inl⟩
  rcases g with g|g
  · exact go ha hb g
  · obtain ⟨h,h'⟩ := go hb ha g
    exact ⟨by rw [h,sup_comm],by tauto⟩

/-- A running maximum stays a word from +0 to `+∞`: a NaN gives way to it. -/
theorem larger_le {a b v : Nat} (ha : a ≤ 0x7f800000) (hb : b < 2^32) (g : Larger a b v)
    (nn : b ≤ 0x7f800000 ∨ f32.ex false b = .nan false) : v ≤ 0x7f800000 := by
  obtain ⟨eq,h⟩ := larger_level (by omega) hb g
  have pos : (0:EReal) ≤ level (f32.ex false v) := by
    rw [eq]
    exact le_sup_of_le_left (level_nonneg ha)
  have not : f32.ex false v ≠ .nan false := fun h => by rw [h] at pos; exact absurd pos (by simp [level])
  rcases h with rfl|rfl|h
  · exact ha
  · exact nn.resolve_right not
  · exact (not h).elim

/-- **What a block leaves in `amax`**: the kernel compares the bits as signed integers, and that is the numbers' order. -/
theorem atom_level {o b : Nat} (ho : o < 2^32) (no : ∀ c, f32.ex false o ≠ .nan c) (hb : b ≤ 0x7f800000) :
    let u := AtomOp.apply (.alu (.max 32 true)) o [b]
    u ≤ 0x7f800000 ∧ level (f32.ex false u) = level (f32.ex false o) ⊔ level (f32.ex false b) := by
  have up : AtomOp.apply (.alu (.max 32 true)) o [b] = if o < 2^31 ∧ b ≤ o then o else b := by
    change (if Cmp.on .gt 32 true b o then b % 2^32 else o % 2^32) = _
    simp only [Cmp.on,Cmp.test,↓reduceIte,toInt,Nat.mod_eq_of_lt ho,Nat.mod_eq_of_lt (show b < 2^32 by omega),decide_eq_true_eq]
    split_ifs <;> omega
  dsimp only
  rw [up]
  by_cases neg : o < 2^31
  · have le : o ≤ 0x7f800000 := by
      by_contra! h
      rcases f32_word ho with h'|h'|h'|h'
      · have := f32_magnitude h'; omega
      · omega
      · omega
      · exact no _ h'.1
    split_ifs with h
    · exact ⟨le,(sup_eq_left.mpr (level_mono h.2 le)).symm⟩
    · exact ⟨hb,(sup_eq_right.mpr (level_mono (by omega) hb)).symm⟩
  · rw [ite_eq_right (by omega)]
    refine ⟨hb,(sup_eq_right.mpr (le_trans ?_ (level_nonneg hb))).symm⟩
    rcases f32_word ho with h'|h'|h'|h'
    · obtain ⟨s,hs,-,he⟩ := f32_raw rfl (f32_magnitude h')
      cases s
      · change o % 2^32 = 0 + _ at hs; omega
      rw [he,level,num_value]
      exact_mod_cast (by simp; positivity)
    · omega
    · rw [h']; exact bot_le
    · exact (no _ h'.1).elim

#print axioms cast_close
#print axioms cast_inf
#print axioms cast_nan
#print axioms magnitude_level
#print axioms larger_level
#print axioms larger_le
#print axioms atom_level

end Lachesis.Cast
