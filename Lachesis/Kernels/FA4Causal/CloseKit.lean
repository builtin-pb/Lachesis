import Proofs.Kit.Value.Round.Compare
import Proofs.Kit.Value.Dot
import Tools.ApproxMono

/-! # What the approximate operations and long sums err by, over the reals

Steps between adjacent words, flushing, `ex2`, `rcp` and `lg2` by the model's bounds, and a sum of positive numbers in any order.
-/

set_option linter.unusedSimpArgs false

/-! ## Flushing -/

namespace Lachesis.Float
set_option maxRecDepth 2048
open FloatLib.Floats.Formats.BinaryInterchange


variable {w b : Nat} {s : Bool}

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

private theorem ftz_input {n : Nat} {q : ℤ}
    (he : f32.ex false w = .num s n 1 q) :
    f32.ex true w = .num s (if n < 2^23 then 0 else n) 1 q := by
  cases ht : f32.decode w with
  | none => simp only [Fmt.ex,ht] at he; split at he <;> contradiction
  | some t =>
    have h : t.frac = 23 := (Fmt.decode_place ht).1
    simp only [Fmt.ex,ht,Bool.false_and,Bool.false_eq_true,↓reduceIte,Ex.num.injEq] at he
    obtain ⟨rfl,rfl,-,rfl⟩ := he
    simp [Fmt.ex,ht,h]

private theorem mag_ftz (s : Bool) {n : Nat} (q : ℤ) (hn : 0 < n) (hh : n < 2^24) :
    let l := (n.log2 : ℤ) + q
    let sig := n * 2 ^ (23-n.log2)
    f32.mag .rn s true n 1 q =
      if l < -126 then 0 else ((l+126)*2^23 + sig).toNat := by
  intro l sig
  have h₀ := Nat.log2_self_le hn.ne'
  have h₁ : n.log2 ≤ 23 := by
    by_contra! h
    exact hh.not_ge ((Nat.le_log2 hn.ne').mp h)
  have h₂ : 2^23 ≤ sig ∧ sig < 2^24 := by
    constructor
    · refine le_trans ?_ (Nat.mul_le_mul_right (2^(23-n.log2)) h₀)
      rw [← pow_add, Nat.add_sub_of_le h₁]
    · have hn' : n < 2^(n.log2+1) := Nat.lt_log2_self
      refine lt_of_lt_of_eq (Nat.mul_lt_mul_of_pos_right hn' (Nat.two_pow_pos (23-n.log2))) ?_
      rw [← pow_add,show n.log2+1+(23-n.log2) = 24 by omega]
  have hk : q - ((n.log2:ℤ)+q) + 23 = (23:ℤ) - n.log2 := by omega
  simp only [Fmt.mag,Mode.rint,show f32.fracWidth = 23 from rfl,show f32.exponentBias = 127 from rfl,
    show (1:Nat).log2 = 0 from rfl,pow_zero,mul_one,one_mul,h₀.not_gt,↓reduceIte,
    Nat.cast_zero,sub_zero,Nat.cast_ofNat, hk,show (-((23:ℤ)-n.log2)).toNat = 0 by omega,
    show ((23:ℤ)-n.log2).toNat = 23-n.log2 by omega,Bool.true_and,
    Nat.div_one,Nat.mod_one,bne_self_eq_false,Bool.false_and,Bool.toNat_false,add_zero,
    decide_eq_true_eq]
  change (if ((l+127-1)*2^23 + (↑sig:ℤ)) < 2^23 then 0 else ((l+127-1)*2^23+sig).toNat) = _
  split_ifs <;> omega


/-- At finite words the flush of a result and the flush of an input
agree. An affected value lies strictly below the least normal. -/
theorem f32_flush (hf : (f32.ex false w).fin = true) :
    f32.ex false (f32.flush true w) = f32.ex true w ∧
      (if w % 2^31 < 2^23 then
        (∃ neg, f32.ex true w = .num neg 0 1 (-149)) ∧ |((f32.ex false w).toRat : ℝ)| < 1/2^126
      else f32.ex true w = f32.ex false w) := by
  let b := w % 2^31
  have hb : b < 255*2^23 := f32_magnitude hf
  obtain ⟨s,hw,-,he⟩ := f32_raw (b := b) rfl hb
  have h := ftz_input he
  split
  next hl =>
    change b < 2^23 at hl
    have hl' : b / 2^23 = 0 := Nat.div_eq_of_lt hl
    simp only [hl',max_eq_right (Nat.zero_le 1),↓reduceIte,zero_add,
      Nat.mod_eq_of_lt hl,hl] at h he
    change f32.ex false w = .num s b 1 (-149) at he
    change f32.ex true w = .num s 0 1 (-149) at h
    refine ⟨?_,⟨s,h⟩,?_⟩
    · have hm : (if b = 0 then 0 else f32.mag .rn s true b 1 (-149)) = 0 := by
        split
        · rfl
        next hne =>
          have : b.log2 < 23 := by
            by_contra! e
            exact hl.not_ge ((Nat.le_log2 hne).mp e)
          rw [mag_ftz s _ (Nat.pos_of_ne_zero hne) (by omega),ite_eq_left (by omega)]
      rw [Fmt.flush,ite_eq_left rfl,he]
      simp only [Fmt.round,show f32.low = 0 from rfl,pow_zero,mul_one,Option.map_id']
      rw [hm,ite_eq_left (Nat.zero_le _),Option.getD_some,h]
      cases s <;> rfl
    · rw [he,num_abs]
      have hr : (b:ℝ) < 2^23 := by exact_mod_cast hl
      norm_num
      linarith
  next hl =>
    change ¬b < 2^23 at hl
    have hx : b / 2^23 ≠ 0 := by omega
    let n := 2^23+b%2^23
    have hn : 2^23 ≤ n := by unfold n; omega
    have hh : n < 2^24 := by unfold n; omega
    have hz : n ≠ 0 := by omega
    have hl₂ : n.log2 = 23 := by
      have h₁ := (Nat.le_log2 hz).mpr hn
      have h₂ : ¬24 ≤ n.log2 := fun h => hh.not_ge ((Nat.le_log2 hz).mp h)
      omega
    let q := (max (b/2^23) 1 : Nat) - (150:ℤ)
    have he' : f32.ex false w = .num s n 1 q := by simpa only [ite_eq_right hx] using he
    have h' : f32.ex true w = f32.ex false w := by
      rw [ftz_input he',ite_eq_right hn.not_gt,he']
    refine ⟨?_,h'⟩
    have hm : f32.mag .rn s true n 1 q = b := by
      rw [mag_ftz s q (Nat.pos_of_ne_zero hz) hh,hl₂,show (23:Nat)-23 = 0 from rfl,pow_zero,mul_one]
      dsimp only [q,n]
      split <;> omega
    have hw' : f32.flush true w = w % 2^32 := by
      rw [Fmt.flush,ite_eq_left rfl,he']
      simp only [Fmt.round,show f32.low = 0 from rfl,pow_zero,mul_one,Option.map_id']
      rw [ite_eq_right hz,hm,ite_eq_left (by change b ≤ 2139095039; omega), Option.getD_some,hw]
    rw [h',hw',f32_ex_mod]

theorem f32_flush_error (hf : (f32.ex false w).fin = true) :
    (f32.ex false (f32.flush true w)).fin = true ∧
      |((f32.ex false (f32.flush true w)).toRat : ℝ) - ((f32.ex false w).toRat : ℝ)| ≤ 1/2^126 := by
  obtain ⟨he,h⟩ := f32_flush hf
  rw [he]
  split at h
  · obtain ⟨⟨s,hs⟩,hl⟩ := h
    rw [hs]
    refine ⟨rfl,?_⟩
    simpa [Ex.toRat] using hl.le
  rw [h]
  exact ⟨hf,by rw [sub_self,abs_zero]; positivity⟩

theorem f32_normal (hf : (f32.ex false w).fin = true)
    (hl : 1/2^126 ≤ |((f32.ex false w).toRat : ℝ)|) : f32.ex true w = f32.ex false w := by
  have h := (f32_flush hf).2
  split at h
  · exact absurd h.2 hl.not_gt
  exact h
end Lachesis.Float

/-! ## Rounding a real -/

namespace Lachesis.Float
set_option maxRecDepth 2048
/-- If both endpoints round to one FP32 word, so does any rational between them. -/
theorem f32_round_between {a b x : ℚ} {c : Nat}
    (ha : f32.round .rn false false (ofRat a) = some c)
    (hb : f32.round .rn false false (ofRat b) = some c)
    (hx : a ≤ x) (hy : x ≤ b) : f32.round .rn false false (ofRat x) = some c := by
  let m := fun q : ℚ => min (if q.num.natAbs = 0 then 0 else
    f32.mag .rn (decide (q < 0)) false q.num.natAbs q.den 0) 0x7f800000
  have hm (u v : ℚ) (h : |u| ≤ |v|) : m u ≤ m v :=
    min_le_min_right _ (magq_mono u v _ _ h)
  have hround (q : ℚ) : f32.round .rn false false (ofRat q) =
      some ((if q < 0 then 2^31 else 0) + m q) := by
    unfold m ofRat
    simp only [Fmt.round, show f32.low = 0 from rfl, pow_zero, mul_one, Option.map_id']
    generalize (if q.num.natAbs = 0 then 0 else
      f32.mag .rn (decide (q < 0)) false q.num.natAbs q.den 0) = r
    rw [show f32.maxFin = 0x7f7fffff from rfl]
    rw [show (if q < 0 then 2^31 else 0 : Nat) = f32.sign (decide (q < 0)) by
      simp [Fmt.sign,show f32.signMaskNat = 2^31 from rfl]]
    split
    · rw [min_eq_left (by omega : r ≤ 0x7f800000)]
    · rw [min_eq_right (by omega : 0x7f800000 ≤ r)]
      cases decide (q < 0) <;> rfl
  rw [hround,Option.some.injEq] at ha hb ⊢
  by_cases hn : a < 0
  · have hn' : b < 0 := by
      by_contra h
      rw [ite_eq_left hn] at ha
      rw [ite_eq_right h] at hb
      have : m b ≤ 0x7f800000 := min_le_right ..
      omega
    have hn'' := hy.trans_lt hn'
    rw [ite_eq_left hn] at ha
    rw [ite_eq_left hn'] at hb
    rw [ite_eq_left hn'']
    have := hm b x (by rw [abs_of_neg hn',abs_of_neg hn'']; linarith)
    have := hm x a (by rw [abs_of_neg hn'',abs_of_neg hn]; linarith)
    omega
  · have h₀ := le_of_not_gt hn
    have h₁ := h₀.trans hx
    have h₂ := h₁.trans hy
    rw [ite_eq_right hn] at ha
    rw [ite_eq_right (not_lt.mpr h₂)] at hb
    rw [ite_eq_right (not_lt.mpr h₁)]
    have := hm a x (by rw [abs_of_nonneg h₀,abs_of_nonneg h₁]; exact hx)
    have := hm x b (by rw [abs_of_nonneg h₁,abs_of_nonneg h₂]; exact hy)
    omega

private theorem endpoint {q : ℚ} {c : Nat}
    (hc : f32.round .rn false false (ofRat q) = some c) (hq : |(q:ℝ)| ≤ 2^127) :
    (f32.ex false c).fin = true ∧
      |((f32.ex false c).toRat : ℝ) - q| ≤ |(q:ℝ)| / 2^24 + 1 / 2^150 ∧
      (0 ≤ (q:ℝ) → 0 ≤ ((f32.ex false c).toRat : ℝ)) := by
  have he : (ofRat q).toRat = q := by
    rw [ofRat,Ex.toRat,natAbs_div_den,zpow_zero,mul_one]
    by_cases h : q < 0
    · simp [h,abs_of_neg h]
    · simp [h,abs_of_nonneg (le_of_not_gt h)]
  have hh : |((ofRat q).toRat : ℝ)| ≤ 2^127 := by rw [he]; exact hq
  obtain ⟨w,hw,hf,hr,hs⟩ := f32_nearest (decide (q < 0)) (n:=q.num.natAbs) (q:=0) q.den_pos hh
  have h : w = c := Option.some.inj (hw.symm.trans hc)
  subst w
  unfold ofRat at he
  rw [he] at hr hs
  exact ⟨hf,hr.trans (max_le (le_add_of_nonneg_right (by positivity))
    (le_add_of_nonneg_left (by positivity))),hs⟩

theorem Rounds.nearest {z : ℝ} {c : Nat} (h : Rounds f32 z c) (hb : |z| ≤ 2^40) :
    (f32.ex false c).fin = true ∧
      |((f32.ex false c).toRat : ℝ) - z| ≤ |z| / 2^24 + 1 / 2^150 ∧
      (0 ≤ z → 0 ≤ ((f32.ex false c).toRat : ℝ)) := by
  obtain ⟨a,b,ha,hb',hca,hcb⟩ := h
  obtain ⟨hl,hu⟩ := abs_le.mp hb
  let x := max a (-(2:ℚ)^40)
  let y := min b ((2:ℚ)^40)
  have hx : (x:ℝ) ≤ z := by
    unfold x
    rcases max_choice a (-(2:ℚ)^40) with h|h <;> rw [h]
    · exact ha
    · simpa using hl
  have hy : z ≤ (y:ℝ) := by
    unfold y
    rcases min_choice b ((2:ℚ)^40) with h|h <;> rw [h]
    · exact hb'
    · simpa using hu
  have hxy : x ≤ y := by exact_mod_cast hx.trans hy
  have hx' : -(2:ℝ)^40 ≤ x := by exact_mod_cast (show -(2:ℚ)^40 ≤ x from le_max_right ..)
  have hy' : (y:ℝ) ≤ 2^40 := by exact_mod_cast (show y ≤ (2:ℚ)^40 from min_le_right ..)
  have hax : a ≤ x := le_max_left ..
  have hyb : y ≤ b := min_le_left ..
  obtain ⟨hf,h₁,_⟩ := endpoint (f32_round_between hca hcb hax (hxy.trans hyb))
    ((abs_le.mpr ⟨hx',hx.trans hu⟩).trans (by norm_num))
  obtain ⟨_,h₂,hp⟩ := endpoint (f32_round_between hca hcb (hax.trans hxy) hyb)
    ((abs_le.mpr ⟨hl.trans hy,hy'⟩).trans (by norm_num))
  refine ⟨hf,abs_le.mpr ?_,fun hz => hp (hz.trans hy)⟩
  have h₃ := abs_sub_abs_le_abs_sub (x:ℝ) z
  have h₄ := abs_sub_abs_le_abs_sub (y:ℝ) z
  rw [abs_of_nonpos (sub_nonpos.mpr hx)] at h₃
  rw [abs_of_nonneg (sub_nonneg.mpr hy)] at h₄
  constructor
  · linarith only [(abs_le.mp h₂).1,h₄,hy]
  · linarith only [(abs_le.mp h₁).2,h₃,hx]
end Lachesis.Float

/-! ## The least and the greatest finite numbers -/

namespace Lachesis.Float
set_option maxRecDepth 2048
variable {w : Nat}

/-- Nonzero finite values are at least one least-subnormal step from zero. -/
theorem Fmt.gap {f : Fmt} (hf : (f.ex false w).fin = true) :
    ((f.ex false w).toRat : ℝ) = 0 ∨
    (2:ℝ) ^ (1 - (f.exponentBias : ℤ) - f.fracWidth) ≤ |((f.ex false w).toRat : ℝ)| := by
  obtain ⟨t,ht⟩ := Fmt.decode_fin hf
  obtain ⟨hp,he,_⟩ := Fmt.decode_place ht
  rw [← abs_eq_zero,(Fmt.abs_decode ht).2]
  rcases Nat.eq_zero_or_pos t.sig.natAbs with h|h
  · left; simp [h]
  right
  have hm : (2:ℝ)^(1 - (f.exponentBias : ℤ) - f.fracWidth) ≤ 2^(t.exp-t.frac) :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  have hn : (1:ℝ) ≤ t.sig.natAbs := by exact_mod_cast Nat.succ_le_of_lt h
  exact hm.trans (le_mul_of_one_le_left (by positivity) hn)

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
local notation "v[" x "]" => (Ex.toRat (Fmt.ex f32 false x) : ℝ)

theorem f32_nearest_zero {a : Nat} (hf : (f32.ex false a).fin = true)
    {x : ℝ} (he : |v[a]-x| ≤ max (|x|/2^24) (1/2^150)) (hz : x = 0) : v[a] = 0 := by
  rw [hz,sub_zero,abs_zero] at he
  apply (Fmt.gap hf).resolve_right
  exact not_le.mpr (he.trans_lt (by change max ((0:ℝ)/2^24) (1/2^150) < 2^(-149:ℤ); norm_num))
end Lachesis.Float

/-! ## Steps between words -/

namespace Lachesis.Float
set_option maxRecDepth 2048
local notation "v[" x "]" => (Ex.toRat (Fmt.ex f32 false x) : ℝ)

variable {a b c r k : Nat}

private theorem pos_word (hb : b < 255*2^23) :
    f32.ex false b = .num false ((if b/2^23 = 0 then 0 else 2^23) + b%2^23) 1
        ((max (b/2^23) 1 : Nat) - (150:ℤ)) := by
  obtain ⟨s,hw,-,he⟩ := f32_raw (Nat.mod_eq_of_lt (by omega : b < 2^31)) hb
  have : s = false := by
    cases s
    · rfl
    rw [show f32.sign true = 2^31 from rfl] at hw
    omega
  rwa [this] at he

private theorem pos_value (hb : b < 255*2^23) :
    0 ≤ v[b] ∧ (0 < b → 0 < v[b]) := by
  rw [pos_word hb,num_value]
  simp only [Bool.false_eq_true,↓reduceIte,one_mul,Nat.cast_one,div_one]
  refine ⟨by positivity,fun h => mul_pos ?_ (by positivity)⟩
  apply Nat.cast_pos.mpr
  split <;> omega

private theorem value_parts (hb : r % 2^31 = b) (ht : b < 255*2^23) :
    (f32.ex false r).fin = true ∧ ∃ s : Bool, f32.ord r = (if s then -(b : ℤ) else (b:ℤ)) ∧
      v[r] = (if s then -v[b] else v[b]) := by
  obtain ⟨s,-,h,e⟩ := f32_raw hb ht
  refine ⟨by rw [e]; rfl,s,h,?_⟩
  rw [e,pos_word ht,num_value,num_value]
  cases s <;> simp

private theorem upper_neighbor {L : ℤ} {n : Nat}
    (hl : -126 ≤ L) (hn : n < 2^24) (hlo : -126 < L → 2^23 ≤ n)
    (henc : ((L+127-1)*2^23 + ((n+1:Nat):ℤ)).toNat = b+1) (hb : b+1 < 255*2^23) :
    v[b+1] = ((n:ℝ)+1) * 2^(L-23) := by
  have h := Fmt.ex_place (f := f32) (.inr (.inr rfl)) false (L := L) (r := n+1)
  simp only [show f32.exponentBias = 127 from rfl,show f32.fracWidth = 23 from rfl,
    show f32.maxFin = 2139095039 from rfl,show f32.sign false = 0 by rfl,Nat.cast_ofNat,zero_add,
    Bool.false_eq_true,↓reduceIte,one_mul] at h
  rw [henc,Nat.cast_add (R := ℝ),Nat.cast_one] at h
  exact (h (by omega) (by omega) (by omega) (by omega)).2

private theorem adjacent (hb : b+1 < 255*2^23) :
    v[b] ≤ v[b+1] ∧ v[b+1] - v[b] ≤ v[b] / 2^23 + 1 / 2^149 := by
  let L := (max (b/2^23) 1 : Nat) - (127:ℤ)
  let n := (if b/2^23 = 0 then 0 else 2^23) + b%2^23
  have hl : -126 ≤ L := by unfold L; omega
  have hn : n < 2^24 := by unfold n; split <;> omega
  have hlo : -126 < L → 2^23 ≤ n := by unfold L n; split <;> omega
  have hv : v[b] = (n:ℝ) * 2^(L-23) := by
    rw [pos_word (by omega : b < 255*2^23),num_value]
    simp only [Bool.false_eq_true,↓reduceIte,one_mul,Nat.cast_one,div_one]
    rw [show L-23 = (max (b/2^23) 1 : Nat) - (150:ℤ) by unfold L; omega]
  have henc : ((L+127-1)*2^23 + ((n+1:Nat):ℤ)).toNat = b+1 := by
    unfold L n; split <;> omega
  have hv' := upper_neighbor hl hn hlo henc hb
  rw [hv,hv']
  constructor
  · exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
  rcases hl.eq_or_lt with h|h
  · rw [← h]; norm_num; linarith [Nat.cast_nonneg (α := ℝ) n]
  · have hn' : (2:ℝ)^23 ≤ n := by exact_mod_cast hlo h
    linarith [mul_le_mul_of_nonneg_right hn' (by positivity : (0:ℝ) ≤ 2^(L-23))]

private theorem step_one (ha : a < 255*2^23) (hb : b < 255*2^23)
    (hle : a ≤ b+1) (hge : b ≤ a+1) :
    |v[b] - v[a]| ≤ v[a] / 2^23 + 1 / 2^149 := by
  rcases lt_trichotomy a b with h|rfl|h
  · rw [show b = a+1 by omega] at hb ⊢
    obtain ⟨hl,hu⟩ := adjacent hb
    rwa [abs_of_nonneg (sub_nonneg.mpr hl)]
  · rw [sub_self,abs_zero]
    have := (pos_value ha).1
    positivity
  · rw [show a = b+1 by omega] at ha ⊢
    obtain ⟨hl,hu⟩ := adjacent ha
    rw [abs_of_nonpos (sub_nonpos.mpr hl)]
    linarith

private theorem step_two (ha : a < 255*2^23) (hb : b < 255*2^23)
    (hk : k ≤ 2) (hle : a ≤ b+k) (hge : b ≤ a+k) :
    |v[b] - v[a]| ≤ (k:ℝ) * (2.01/2^24) * v[a] + 1 / 2^147 := by
  have hp := (pos_value ha).1
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · rw [show a = b by omega,sub_self,abs_zero,Nat.cast_zero,zero_mul,zero_mul,zero_add]
    positivity
  · rw [Nat.cast_one]
    linarith [step_one ha hb hle hge]
  let d := (a+b)/2
  have hd : d < 255*2^23 := by unfold d; omega
  have h₁ := step_one ha hd (by unfold d; omega) (by unfold d; omega)
  have h₂ := step_one hd hb (by unfold d; omega) (by unfold d; omega)
  rw [Nat.cast_ofNat]
  exact (abs_sub_le _ v[d] _).trans (by linarith [(abs_le.mp h₁).2])

private theorem upper_mag (hf : (f32.ex false c).fin = true) (hz : |v[c]| ≤ 2^41) :
    c % 2^31 < 254*2^23 := by
  have ht := f32_magnitude hf
  by_contra! h
  obtain ⟨s,-,-,he⟩ := f32_raw rfl ht
  rw [he,num_abs,show c%2^31/2^23 = 254 by omega] at hz
  norm_num at hz
  linarith [show 0 ≤ ((c%2^31%2^23 : Nat) : ℝ) by positivity]

private theorem near_zero (h : r%2^31 ≤ 2) :
    |v[r]| ≤ 2 / 2^149 := by
  obtain ⟨s,-,-,he⟩ := f32_raw rfl (by omega : r%2^31 < 255*2^23)
  rw [he,num_abs,show r%2^31/2^23 = 0 by omega,Nat.mod_eq_of_lt (by omega : r%2^31 < 2^23)]
  have hm : ((r%2^31 : Nat):ℝ) ≤ 2 := by exact_mod_cast h
  norm_num
  rw [show (2:Nat)^31 = 2147483648 by rfl] at hm
  linarith

/-- The only two nonzero step budgets in the model are one and two.
The same inequality includes step budget zero for relative or absolute
error specifications. -/
theorem f32_step_error (hf : (f32.ex false c).fin = true) (hz : |v[c]| ≤ 2^41)
    (hk : k ≤ 2) (hd : |f32.ord r - f32.ord c| ≤ (k : ℤ)) :
    (f32.ex false r).fin = true ∧
    |v[r] - v[c]| ≤ (k:ℝ) * (2.01/2^24) * |v[c]| + 1 / 2^147 ∧
    (0 ≤ v[c] → 0 ≤ v[f32.flush true r]) := by
  let a := c%2^31
  let b := r%2^31
  have hu : a < 254*2^23 := upper_mag hf hz
  have ha : a < 255*2^23 := by omega
  have ⟨h₁,h₂⟩ := abs_le.mp hd
  have hr : a ≤ b+k ∧ b ≤ a+k := by
    dsimp only [a,b]
    simp only [Fmt.ord,show f32.signMaskNat = 2^31 from rfl] at h₁ h₂
    split_ifs at h₁ h₂ <;> omega
  have hb : b < 255*2^23 := by omega
  obtain ⟨_,sc,hc,vc⟩ := value_parts (r := c) (b := a) rfl ha
  obtain ⟨hf',sr,hr',vr⟩ := value_parts (r := r) (b := b) rfl hb
  have hpa := pos_value ha
  have hpb := pos_value hb
  have ha' : |v[c]| = v[a] := by
    rw [vc]
    cases sc <;> simp only [Bool.false_eq_true,↓reduceIte,abs_neg,abs_of_nonneg hpa.1]
  refine ⟨hf',?_,?_⟩
  · by_cases h : sc = sr
    · rw [ha',vc,vr,h]
      have he := step_two ha hb hk hr.1 hr.2
      cases sr
      · exact he
      · change |-v[b] - -v[a]| ≤ _
        rw [neg_sub_neg,abs_sub_comm]
        exact he
    · have hh : a ≤ 2 ∧ b ≤ 2 := by
        cases sc <;> cases sr <;> first | exact absurd rfl h | simp only [↓reduceIte,Bool.false_eq_true] at hc hr'; omega
      refine (abs_sub _ _).trans ?_
      have h₀ : 0 ≤ (k:ℝ) * (2.01 / 2^24) * |v[c]| := by positivity
      linarith only [h₀,near_zero (r := r) hh.2,near_zero (r := c) hh.1]
  · intro hp
    obtain ⟨he,h⟩ := f32_flush hf'
    rw [he]
    split at h
    · obtain ⟨⟨s,hs⟩,-⟩ := h
      simp [hs,Ex.toRat]
    next hlarge =>
      change ¬b < 2^23 at hlarge
      rw [h,vr]
      have hp' := hpa.2 (by omega)
      have hs : sc = false := by
        cases sc
        · rfl
        simp only [↓reduceIte] at vc
        linarith
      have ht : sr = false := by
        rw [hs] at hc
        cases sr <;> simp only [Bool.false_eq_true,↓reduceIte] at hr' hc <;> first | rfl | omega
      rw [ht]
      exact hpb.1


/-- A rounded real followed by a bounded number of steps and a flush.
No width restriction on the word between the steps and the flush. -/
theorem Rounds.step {z : ℝ} (hc : Rounds f32 z c) (hz : |z| ≤ 2^40)
    (hk : k ≤ 2) (hd : |f32.ord r - f32.ord c| ≤ (k : ℤ)) :
    (f32.ex false (f32.flush true r)).fin = true ∧
    |v[f32.flush true r] - z| ≤ (1 + (k:ℝ)*2.011)/2^24 * |z| + 1/2^125 ∧
    (0 ≤ z → 0 ≤ v[f32.flush true r]) := by
  obtain ⟨hf,he,hp⟩ := hc.nearest hz
  have hu : |v[c]| ≤ |z| + (|z| / 2^24 + 1/2^150) := by
    linarith [abs_sub_abs_le_abs_sub v[c] z]
  obtain ⟨hf',he',hp'⟩ := f32_step_error hf (by linarith) hk hd
  obtain ⟨hf'',he''⟩ := f32_flush_error hf'
  refine ⟨hf'',?_,hp' ∘ hp⟩
  have hr := mul_le_mul_of_nonneg_left hu (by positivity : 0 ≤ (k:ℝ)*(2.01/2^24))
  have h₁ : (k : ℝ) ≤ 2 := by exact_mod_cast hk
  have h₂ := mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (abs_nonneg z)
  refine (abs_sub_le _ v[r] _).trans ?_
  linarith only [hr,h₁,h₂,he,he',he'',abs_sub_le v[r] v[c] z]
end Lachesis.Float

/-! ## `ex2`, `rcp`, `lg2` -/

namespace Lachesis.Float
set_option maxRecDepth 2048
local notation "v[" x "]" => (Ex.toRat (Fmt.ex f32 false x) : ℝ)

variable {x w : Nat}


private theorem nonspecial {g : Fn} {e : Err} (h : Holds g true [x] w)
    (hs : g.special [f32.ex true x] = none) (hb : g.bound [f32.ex true x] = some e) :
    ∃ r, f32.flush true r = w ∧ e.Holds f32 (g.real [((f32.ex true x).toRat : ℝ)]) r := by
  simp only [Holds,List.map_cons,List.map_nil,hs] at h
  exact h.2.imp fun _ h => ⟨h.1, h.2 e hb⟩

private theorem steps {k : Nat} {y : ℝ} (hk : k ≤ 2)
    (h : ∃ r, f32.flush true r = w ∧ (Err.mk k 0 0).Holds f32 y r) (hm : |y| ≤ 2^40) :
    (f32.ex false w).fin = true ∧
    |v[w] - y| ≤ (1 + (k:ℝ)*2.011)/2^24 * |y| + 1/2^125 ∧ (0 ≤ y → 0 ≤ v[w]) := by
  obtain ⟨r,rfl,-,z,c,hz,hc,hd⟩ := h
  have : z = y := sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using hz))
  subst z
  exact hc.step hm hk hd

/-- Without a flush a result may lie two steps below zero. -/
theorem Holds.ex2_plain (h : Holds .ex2 false [x] w) (hf : (f32.ex false x).fin = true) (hx : v[x] ≤ 9) :
    (f32.ex false w).fin = true ∧ |v[w] - (2:ℝ)^v[x]| ≤ 6/2^24 * (2:ℝ)^v[x] + 1/2^125 := by
  have hp : (0:ℝ) < 2^v[x] := by positivity
  by_cases hs : Fn.special .ex2 [f32.ex false x] = none
  · simp only [Holds,List.map_cons,List.map_nil,hs] at h
    obtain ⟨-,r,rfl,h⟩ := h
    obtain ⟨-,z,c,hz,hc,hd⟩ := h ⟨2,0,0⟩ rfl
    obtain rfl : z = (2:ℝ)^v[x] := sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa [Fn.real] using hz))
    have hm : |(2:ℝ)^v[x]| ≤ 2^40 := by
      rw [abs_of_pos hp]
      exact (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hx).trans (by norm_num)
    obtain ⟨g1,g2,-⟩ := hc.nearest hm
    have g3 : |v[c]| ≤ 2^v[x] + (2^v[x]/2^24 + 1/2^150) := by
      rw [abs_of_pos hp] at g2
      linarith only [abs_sub_abs_le_abs_sub v[c] ((2:ℝ)^v[x]),abs_of_pos hp,g2]
    rw [abs_of_pos hp] at g2 hm
    obtain ⟨k1,k2,-⟩ := f32_step_error (k := 2) (r := r) g1 (by linarith) (by decide) hd
    change (f32.ex false r).fin = true ∧ |v[r] - _| ≤ _
    refine ⟨k1,(abs_sub_le _ v[c] _).trans ?_⟩
    rw [Nat.cast_ofNat] at k2
    linarith only [g2,g3,k2,hp]
  · cases he : f32.ex false x with
    | num s n d q =>
      cases n with
      | zero =>
        have hv : ((Ex.num s 0 d q).toRat : ℝ) = 0 := by simp [Ex.toRat]
        simp only [Holds,List.map_cons,List.map_nil,he] at h
        have hw : w = 0x3f800000 := h.2
        rw [hv,hw,f32_one,Real.rpow_zero]
        exact ⟨rfl,by norm_num⟩
      | succ n => exact absurd (by rw [he]; rfl) hs
    | _ => rw [he] at hf; cases hf

theorem Holds.ex2_masked' {ftz : Bool} (h : Holds .ex2 ftz [0xff800000] w) : w = 0 := by
  cases ftz <;> exact h.2

theorem Holds.ex2_masked (h : Holds .ex2 true [x] w) (hx : f32.ex false x = .inf true) :
    w = 0 := by
  have he : f32.ex true x = .inf true := by
    unfold Fmt.ex at hx ⊢
    cases hd : f32.decode x
    · rw [hd] at hx; exact hx
    · rw [hd] at hx; contradiction
  simp only [Holds,List.map_cons,List.map_nil,he] at h
  exact h.2

set_option maxRecDepth 4096 in
private theorem ex2_zero {s n d q} (h : Holds .ex2 true [x] w)
    (hx : f32.ex true x = .num s n d q) (hn : n = 0) (ht : |v[x]| ≤ 1/2^126) :
    (f32.ex false w).fin = true ∧ 0 ≤ v[w] ∧
      |v[w] - (2:ℝ)^v[x]| ≤ 6/2^24 * (2:ℝ)^v[x] + 1/2^125 := by
  simp only [Holds,List.map_cons,List.map_nil,hx,hn] at h
  have hw : w = 0x3f800000 := h.2
  rw [hw,show ((f32.ex false 0x3f800000).toRat : ℝ) = 1 by
    norm_num [Ex.toRat,show f32.ex false 0x3f800000 = .num false (2^23) 1 (-23) from rfl]]
  refine ⟨rfl,zero_le_one,?_⟩
  have hl : |Real.log 2| ≤ 1 := by
    rw [abs_of_pos (Real.log_pos (by norm_num))]
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h₀ : |Real.log 2 * v[x]| ≤ 1/2^126 := by
    rw [abs_mul]
    exact (mul_le_mul hl ht (abs_nonneg _) zero_le_one).trans (by rw [one_mul])
  rw [abs_sub_comm,Real.rpow_def_of_pos (by norm_num)]
  linarith [Real.abs_exp_sub_one_le (h₀.trans (by norm_num)),Real.exp_pos (Real.log 2 * v[x])]

/-- Two steps. The absolute term covers both underflow and the FTZ input. -/
theorem Holds.ex2_error (h : Holds .ex2 true [x] w) (hf : (f32.ex false x).fin = true)
    (hx : v[x] ≤ 9) :
    (f32.ex false w).fin = true ∧ 0 ≤ v[w] ∧
      |v[w] - (2:ℝ)^v[x]| ≤ 6/2^24 * (2:ℝ)^v[x] + 1/2^125 := by
  have he := (f32_flush hf).2
  split at he
  · obtain ⟨⟨_,hh⟩,ht⟩ := he
    exact ex2_zero h hh rfl ht.le
  have hs : Fn.special .ex2 [f32.ex true x] = none ∨
      (∃ s d q, f32.ex true x = .num s 0 d q) := by
    rw [he]
    cases h' : f32.ex false x with
    | num s n d q =>
      cases n
      · exact .inr ⟨_,_,_,rfl⟩
      · exact .inl rfl
    | _ => rw [h'] at hf; contradiction
  rcases hs with hs|⟨_,_,_,h₀⟩
  · have hm : |(2:ℝ)^v[x]| ≤ 2^40 := by
      rw [abs_of_pos (by positivity)]
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hx).trans ?_
      norm_num
    have ht := nonspecial (e := ⟨2,0,0⟩) h hs rfl
    rw [he,Fn.real] at ht
    obtain ⟨hw,hw',hp⟩ := steps (k := 2) (by decide) ht hm
    refine ⟨hw,hp (by positivity),?_⟩
    rw [Nat.cast_ofNat,abs_of_pos (by positivity : 0 < (2:ℝ)^v[x])] at hw'
    linarith [show 0 < (2:ℝ)^v[x] by positivity]
  · refine ex2_zero h h₀ rfl ?_
    rw [← he,h₀]
    norm_num [Ex.toRat]



private theorem normal_pos (hf : (f32.ex false x).fin = true) (hl : 1/2 ≤ v[x]) :
    f32.ex true x = f32.ex false x ∧
    ∃ n d q, f32.ex true x = .num false (n+1) d q := by
  have he := f32_normal hf (by linarith [le_abs_self v[x]])
  refine ⟨he,?_⟩
  rw [he]
  cases hx : f32.ex false x with
  | num s n d q =>
    cases n
    · simp [hx,Ex.toRat] at hl; norm_num at hl
    · cases s
      · exact ⟨_,_,_,rfl⟩
      · have h0 : (f32.ex false x).toRat ≤ 0 := by
          rw [hx, Ex.toRat, ite_eq_left rfl, neg_one_mul, neg_mul, neg_nonpos]
          positivity
        have h0' : v[x] ≤ 0 := by exact_mod_cast h0
        linarith
  | _ => rw [hx] at hf; contradiction

/-- One step. On this input interval the flush and underflow error
can be included in the relative coefficient. -/
theorem Holds.rcp_error (h : Holds .rcp true [x] w) (hf : (f32.ex false x).fin = true)
    (hl : 1/2 ≤ v[x]) (hu : v[x] ≤ 2^29) :
    (f32.ex false w).fin = true ∧ 0 < v[w] ∧
      |v[w] - v[x]⁻¹| ≤ 3.1/2^24 * v[x]⁻¹ := by
  obtain ⟨he,n,d,q,h'⟩ := normal_pos hf hl
  have hs : Fn.special .rcp [f32.ex true x] = none := by rw [h']; rfl
  have ht := nonspecial (e := ⟨1,0,0⟩) h hs rfl
  rw [he,Fn.real] at ht
  have hp : 0 < v[x] := by linarith
  have h₀ := (one_div_le_one_div_of_le hp hu)
  have h₁ := one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1/2) hl
  rw [one_div v[x]] at h₀ h₁
  have hm : |v[x]⁻¹| ≤ 2^40 := by rw [abs_of_pos (by positivity)]; linarith
  obtain ⟨hw,hw',-⟩ := steps (k := 1) (by decide) ht hm
  rw [Nat.cast_one,abs_of_pos (by positivity : 0 < v[x]⁻¹)] at hw'
  exact ⟨hw,by linarith [(abs_le.mp hw').1],by linarith⟩

private theorem lg2_bound (h : Holds .lg2 true [x] w) (hf : (f32.ex false x).fin = true)
    (hl : 1/2 ≤ v[x]) :
    ∃ r, f32.flush true r = w ∧ ∃ z c,
      |z - Real.logb 2 v[x]| ≤ max 1 |Real.logb 2 v[x]| / 2^22 ∧
      Rounds f32 z c ∧ |f32.ord r - f32.ord c| ≤ (0:ℤ) := by
  obtain ⟨he,n,d,q,h'⟩ := normal_pos hf hl
  have hs : Fn.special .lg2 [f32.ex true x] = none := by rw [h']; rfl
  have he' : tp (-22) = 1/2^22 := by
    unfold tp
    rw [Real.rpow_neg (by norm_num)]
    norm_num
  by_cases hq : 1/2 < (f32.ex true x).toRat ∧ (f32.ex true x).toRat < 2
  · have ht := nonspecial (e := ⟨0,1/2^22,0⟩) h hs (by simp only [Fn.bound,hq,↓reduceIte,he',and_self])
    rw [he,Fn.real] at ht
    obtain ⟨r,hr,-,z,c,hz,hc,hd⟩ := ht
    refine ⟨r,hr,z,c,?_,hc,hd⟩
    dsimp only at hz
    rw [zero_mul,add_zero] at hz
    exact hz.trans (by gcongr; exact le_max_left _ _)
  · have ht := nonspecial (e := ⟨0,0,1/2^22⟩) h hs (by simp only [Fn.bound,hq,↓reduceIte,he'])
    rw [he,Fn.real] at ht
    obtain ⟨r,hr,-,z,c,hz,hc,hd⟩ := ht
    refine ⟨r,hr,z,c,?_,hc,hd⟩
    dsimp only at hz
    linarith [le_max_right (1:ℝ) |Real.logb 2 v[x]|]

theorem logb_two_abs {a : ℝ} (hl : 1/2 ≤ a) (hu : a ≤ 2^29) : |Real.logb 2 a| ≤ 29 := by
  have ha : 0 < a := by linarith
  rw [abs_le, Real.le_logb_iff_rpow_le (by norm_num : (1:ℝ) < 2) ha,
    Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) ha, Real.rpow_neg (by norm_num)]
  norm_num
  constructor <;> linarith

/-- Both the relative and the absolute specifications of lg2, followed
by rounding and flushing. -/
theorem Holds.lg2_error (h : Holds .lg2 true [x] w) (hf : (f32.ex false x).fin = true)
    (hl : 1/2 ≤ v[x]) (hu : v[x] ≤ 2^29) :
    (f32.ex false w).fin = true ∧ |v[w] - Real.logb 2 v[x]| ≤
      29 * (5/2^24 + 4/2^48) + 1/2^125 := by
  obtain ⟨r,rfl,z,c,hz,hc,hd⟩ := lg2_bound h hf hl
  have hm := logb_two_abs hl hu
  have hz' := hz.trans (div_le_div_of_nonneg_right
    (max_le (by norm_num : (1:ℝ) ≤ 29) hm) (by positivity))
  have hm' : |z| ≤ 29 + 29 / 2^22 := by
    linarith [abs_sub_abs_le_abs_sub z (Real.logb 2 v[x])]
  obtain ⟨hw,hw',-⟩ := hc.step (by linarith) (k := 0) (by decide) hd
  rw [Nat.cast_zero,zero_mul,add_zero] at hw'
  exact ⟨hw,(abs_sub_le _ z _).trans (by linarith)⟩
end Lachesis.Float

