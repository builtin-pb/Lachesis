import Kernels.Adam.Output.Flush

/-! # The BF16 logit path

For a finite logit, the scalar conversion inserts sixteen low zeros.
This includes signed zeros and subnormals. -/

namespace Lachesis.Router.Numeric
open Lachesis.Float

private theorem expand (s : Bool) {e r : Nat} (hr : r < 2^7) :
    let n := (if e = 0 then 0 else 2^7) + r
    let q : ℤ := (max e 1 : Nat) - (127 : ℤ) - 7
    (if n = 0 then 0 else f32.mag .rn s false n 1 q) = (e*2^7 + r)*65536 := by
  intro n q
  by_cases hn : n = 0
  · rw [ite_eq_left hn]
    unfold n at hn
    split at hn <;> omega
  have hl := Nat.log2_self_le hn
  have hu : n.log2 < 8 := by
    by_contra! h
    have ht := (Nat.le_log2 hn).mp h
    unfold n at ht
    split at ht <;> omega
  have hlead : max ((n.log2 : ℤ) + q) (-126) = q + 7 := by
    by_cases he : e = 0
    · unfold q; omega
    have : 7 ≤ n.log2 := (Nat.le_log2 hn).mpr (by unfold n; rw [ite_eq_right he]; omega)
    unfold q; omega
  have hk : q - (q + 7) + 23 = 16 := by omega
  simp only [hn,↓reduceIte,Fmt.mag,Mode.rint,show f32.fracWidth = 23 from rfl,
    show f32.exponentBias = 127 from rfl,show (1 : Nat).log2 = 0 from rfl,
    Nat.cast_ofNat,Nat.cast_zero,pow_zero,mul_one,one_mul,hl.not_gt,sub_zero,
    Bool.false_eq_true,Bool.false_and,show (1 : ℤ) - 127 = -126 from rfl,hlead,hk,
    show (16:ℤ).toNat = 16 from rfl,show (-16:ℤ).toNat = 0 from rfl,Nat.div_one,Nat.mod_one,
    bne_self_eq_false,Bool.toNat_false,add_zero]
  unfold q n
  split <;> omega

theorem widen_bits {x y : Nat} (hx : x < 2^16) (hf : (f32.ex false (x*65536)).fin = true)
    (h : (AluOp.fcvt (.flt bf16) f32 1 1 .rn false false false).gives [x] y) :
    y = x*65536 := by
  have hm := f32_magnitude hf
  let e := x%2^15/2^7
  let r := x%2^7
  let s := decide (x ≥ 2^15)
  have hr : r < 2^7 := by unfold r; omega
  have hx' : x = (if s then 2^15 else 0) + (e*2^7 + r) := by
    simp only [s,e,r,decide_eq_true_eq]
    split <;> omega
  have he : e < 255 := by unfold e; omega
  have hbf := Fmt.ex_fields (f:=bf16) (x:=x) (e:=e) (r:=r) (s:=s) (.inr (.inl rfl)) he hr
    (by rw [show bf16.bits = 16 from rfl,Nat.mod_eq_of_lt hx]; exact hx')
  have hmag : (e*2^7+r)*65536 ≤ f32.maxFin := by change _ ≤ 2139095039; omega
  have hall : f32.sign s + (e*2^7 + r)*65536 = x*65536 := by
    change (if s then 2^31 else 0) + _ = _
    split_ifs at hx' ⊢ <;> omega
  have ht : f32.round .rn false false (bf16.ex false x) = some (x*65536) := by
    rw [hbf]
    simp only [show bf16.fracWidth = 7 from rfl,show bf16.exponentBias = 127 from rfl,
      Nat.cast_ofNat,Fmt.round,expand (e:=e) s hr,hmag,↓reduceIte,hall,
      show f32.low = 0 from rfl,pow_zero,mul_one,Option.map_id']
  simpa [AluOp.gives,AluOp.apply,AluOp.unspec,AluOp.lanes,CvtSrc.ex,cvtFtz,ht] using h

end Lachesis.Router.Numeric
