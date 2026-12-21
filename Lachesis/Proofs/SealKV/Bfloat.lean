import Proofs.SealKV.Pack
import Proofs.Kit.Value.Packed
import Proofs.Kit.Value.Round.Arithmetic

/-! The BF16 epilogue uses round-to-nearest with gradual underflow. -/

namespace Lachesis.SealKV

open Lachesis.Float
open FloatLib.Floats.Formats.BinaryInterchange

private theorem bf16_word (s : Bool) {b : Nat} (hb : b < 32640) :
    bf16.ex false (bf16.sign s + b) = .num s ((if b/128 = 0 then 0 else 128) + b%128) 1
      ((max (b/128) 1 : Nat) - (134 : ℤ)) := by
  let v := bf16.model (bf16.sign s + b)
  have hs : bf16.sign s = if s then 32768 else 0 := by cases s <;> rfl
  have hbits : v.toNatBits = bf16.sign s + b := by
    change (bf16.sign s+b)/2^bf16.low % 2^bf16.bitWidth = _
    rw [show bf16.low = 0 from rfl,show bf16.bitWidth = 16 from rfl,pow_zero,Nat.div_one,Nat.mod_eq_of_lt]
    rw [hs]; split <;> omega
  have hsign : v.signBit = s := by
    have h := Model.signBit_eq_true_iff_signMaskNat_le v
    rw [hbits,hs] at h
    change (v.signBit = true ↔ 32768 ≤ _) at h
    cases s
    · simp only [Bool.false_eq_true,ite_false,zero_add] at h
      exact Bool.eq_false_iff.mpr (fun he => by have := h.mp he; omega)
    · simp only [ite_true] at h
      exact h.mpr (by omega)
  have hfields : v.expField = b/128 ∧ v.fracField = b%128 := by
    rw [Model.expField_eq_internal_apply,Model.fracField_eq_internal_apply,
      Model.Internal.expField,Model.Internal.fracField,hbits,hs,Nat.shiftRight_eq_div_pow]
    change (((if s then 32768 else 0) + b) / 2^7 &&& (2^8-1)) = b/128 ∧
      (((if s then 32768 else 0) + b) &&& (2^7-1)) = b%128
    rw [Nat.and_two_pow_sub_one_eq_mod,Nat.and_two_pow_sub_one_eq_mod]
    split <;> omega
  have hf : (v.isNaN || v.isInfinite) = false := by
    change (((v.expField == 255) && (v.fracField != 0)) ||
      ((v.expField == 255) && (v.fracField == 0))) = false
    simp [hfields.1,show b/128 ≠ 255 by omega]
  change (match bf16.decode (bf16.sign s+b) with
    | some t => Ex.num v.signBit t.sig.natAbs 1 (t.exp-t.frac)
    | none => _) = _
  simp only [Fmt.decode,show bf16.model (bf16.sign s+b) = v from rfl,hf,hsign,
    hfields.1,hfields.2,Bool.false_eq_true,↓reduceIte,beq_iff_eq,Ex.num.injEq,true_and,
    show bf16.exponentBias = 127 from rfl, show bf16.fracWidth = 7 from rfl, Nat.cast_ofNat]
  split_ifs <;> (try simp only [Int.natAbs_neg]) <;> omega

private theorem bf16_place (s : Bool) {L : ℤ} {r : Nat}
    (hl : -126 ≤ L) (hh : L ≤ 20) (hr : r ≤ 256) (hn : -126 < L → 128 ≤ r) :
    let b := ((L+126)*128+r).toNat
    let w := bf16.sign s+b
    (bf16.ex false w).fin = true ∧ ((bf16.ex false w).toRat : ℝ) =
      (if s then -1 else 1)*(r:ℝ)*2^(L-7) := by
  let b := ((L+126)*128+r).toNat
  have hb : b < 32640 := by dsimp [b]; omega
  let d : ℤ := if r = 256 then 1 else 0
  have hm : ((if b/128 = 0 then 0 else 128)+b%128 : Nat)*2^d.toNat = r ∧
      (max (b/128) 1 : Nat) - (134:ℤ) = L-7+d := by
    dsimp [b,d]
    split_ifs <;> norm_num <;> omega
  change (bf16.ex false (bf16.sign s+b)).fin = true ∧ _
  rw [bf16_word s hb]
  refine ⟨rfl,?_⟩
  rw [num_value,hm.2,zpow_add₀ two_ne_zero]
  have hd : (d.toNat : ℤ) = d := Int.toNat_of_nonneg (by dsimp [d]; split <;> decide)
  rw [← hd,zpow_natCast,← hm.1]
  push_cast
  ring

/-- BF16 nearest rounding in the finite range needed by the merge. -/
theorem bfloat_round {x : Nat} (hx : (f32.ex false x).fin = true)
    (hb : |((f32.ex false x).toRat : ℝ)| ≤ 2^20) :
    let a := ((f32.ex false x).toRat : ℝ)
    ∃ w, bf16.round .rn false false (f32.ex false x) = some w ∧ (bf16.ex false w).fin = true ∧
      |((bf16.ex false w).toRat : ℝ)-a| ≤ max (|a|/2^8) (1/2^134) := by
  obtain ⟨t,ht⟩ := Fmt.decode_fin hx
  rw [Fmt.ex,ht] at hb ⊢
  let s := (f32.model x).signBit
  let n := t.sig.natAbs
  let q := t.exp-t.frac
  let a : ℝ := n*2^q
  change |((Ex.num s n 1 q).toRat : ℝ)| ≤ 2^20 at hb
  rw [num_abs,Nat.cast_one,div_one] at hb
  change a ≤ 2^20 at hb
  obtain ⟨L,hL,hi,lo,r,hr,hgrid⟩ := bf16.grid_rn s n (by decide : 0 < 1) q
  simp only [show bf16.exponentBias = 127 from rfl,show bf16.fracWidth = 7 from rfl,
    Nat.cast_one,div_one] at hL hi lo hr hgrid
  change -126 ≤ L at hL
  change a < 2^(L+1) at hi
  change -126 < L → (2:ℝ)^L ≤ a at lo
  change |(r:ℝ) - a*2^(7-L)| ≤ 1/2 at hr
  have htop : L ≤ 20 := by
    by_contra! h
    have h₂ := zpow_le_zpow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show (21:ℤ) ≤ L by omega)
    have hh := h₂.trans ((lo (by omega)).trans hb)
    norm_num at hh
  have hmul := mul_lt_mul_of_pos_right hi (by positivity : (0:ℝ) < 2^((7:ℤ)-L))
  rw [← zpow_add₀ two_ne_zero,show L+1+(7-L) = 8 by ring] at hmul
  norm_num at hmul
  have hu : r ≤ 256 := by
    by_contra! hg
    have hh : (257:ℝ) ≤ r := by exact_mod_cast hg
    linarith [(abs_le.mp hr).2]
  have hlow : -126 < L → 128 ≤ r := by
    intro hh
    have hm := mul_le_mul_of_nonneg_right (lo hh) (by positivity : (0:ℝ) ≤ 2^((7:ℤ)-L))
    rw [← zpow_add₀ two_ne_zero,show L+(7-L) = 7 by ring] at hm
    norm_num at hm
    by_contra! hh
    have hval : (r:ℝ) ≤ 127 := by exact_mod_cast (show r ≤ 127 by omega)
    linarith [(abs_le.mp hr).1]
  let b := ((L+126)*128+r).toNat
  have hb' : b ≤ bf16.maxFin := by change b ≤ 32639; unfold b; omega
  have hgrid' : (if n = 0 then 0 else bf16.mag .rn s false n 1 q) = b := by
    change (if n = 0 then 0 else bf16.mag .rn s false n 1 q) = ((L+127-1)*128+r).toNat at hgrid
    rw [show L+(127:ℤ)-1 = L+126 by ring] at hgrid
    exact hgrid
  have ⟨hfin,hval⟩ := bf16_place s hL htop hu hlow
  have herr : |(r:ℝ)*2^(L-7)-a| ≤ max (a/2^8) (1/2^134) := by
    have h := mul_le_mul_of_nonneg_right hr (by positivity : (0:ℝ) ≤ 2^(L-7))
    rw [← abs_of_pos (by positivity : (0:ℝ) < 2^(L-7)),← abs_mul,sub_mul,mul_assoc,
      ← zpow_add₀ two_ne_zero, show 7-L+(L-7) = 0 by ring,zpow_zero,mul_one,
      abs_of_pos (by positivity : (0:ℝ) < 2^(L-7))] at h
    refine h.trans ?_
    rw [show (1:ℝ)/2*2^(L-7) = (2:ℝ)^(L-8) by
      rw [show L-8 = L-7-1 by ring,zpow_sub₀ two_ne_zero (L-7) 1,zpow_one]; ring]
    rcases hL.eq_or_lt with hL|hL
    · rw [← hL]; norm_num
    · refine le_trans ?_ (le_max_left ..)
      rw [zpow_sub₀ two_ne_zero,zpow_ofNat]
      exact div_le_div_of_nonneg_right (lo hL) (by positivity)
  refine ⟨bf16.sign s+b,?_ ,hfin,?_⟩
  · change bf16.round .rn false false (.num s n 1 q) = _
    rw [Fmt.round,hgrid',ite_eq_left hb'] <;> simp [show bf16.low = 0 from rfl]
  · change |((bf16.ex false (bf16.sign s+b)).toRat : ℝ) - ((Ex.num s n 1 q).toRat : ℝ)| ≤ _
    rw [hval,num_abs,Nat.cast_one,div_one,num_value,Nat.cast_one,div_one]
    change |(if s then -1 else 1)*(r:ℝ)*2^(L-7)-(if s then -1 else 1)*a| ≤ _
    rw [mul_assoc,← mul_sub,abs_mul,show |if s then (-1:ℝ) else 1| = 1 by cases s <;> simp,one_mul]
    exact herr

/-- Projection of the chosen half of the actual packed conversion. -/
theorem packed_round {hi lo z w : Nat} (j : Fin 2) (h : outCvt.gives [hi,lo] z)
    (hr : bf16.round .rn false false (f32.ex false (if j = 0 then lo else hi)) = some w) :
    z < 2^32 ∧ bits z (16*j.val) 16 = w := by
  let a := bf16.round .rn false false (f32.ex false lo)
  let b := bf16.round .rn false false (f32.ex false hi)
  let es := [a,b]
  have hlanes : (AluOp.fcvt (.flt f32) bf16 2 1 .rn false false false).lanes [hi,lo] =
      some (bf16,es) := by
    simp [AluOp.lanes,CvtSrc.bits,CvtSrc.ex,cvtFtz,a,b,es,-Nat.reducePow]
  have hfield : es[j.val]? = some (some w) := by
    fin_cases j <;> exact congrArg some hr
  unfold outCvt at h
  simp only [AluOp.gives,AluOp.apply,AluOp.unspec,hlanes,show bf16.bits = 16 from rfl] at h
  by_cases hall : es.all Option.isSome = true
  · rw [ite_eq_left hall] at h
    obtain ⟨u,hu⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp hall a (List.Mem.head _))
    obtain ⟨v,hv⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp hall b (List.Mem.tail _ (List.Mem.head _)))
    have h₀ := roundBF_lt hu
    have h₁ := roundBF_lt hv
    have hz : z = cat 16 v u := by
      simpa [es,hu,hv,cat,Nat.mod_eq_of_lt h₀,Nat.mod_eq_of_lt h₁,-Nat.reducePow] using beq_iff_eq.mp h
    rw [hz]
    refine ⟨by unfold cat; omega,?_⟩
    rw [bits_cat j.isLt h₀ h₁]
    fin_cases j <;> simpa [es,hu,hv] using hfield
  · rw [ite_eq_right hall] at h
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
    refine ⟨by simpa [es] using h.1,?_⟩
    have hv := h.2 (some w,j.val) (List.mem_zipIdx_iff_getElem?.mpr hfield)
    simpa [Nat.mul_comm] using hv

#print axioms bfloat_round
#print axioms packed_round

end Lachesis.SealKV
