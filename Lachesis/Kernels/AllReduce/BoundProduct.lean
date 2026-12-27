import Kernels.AllReduce.BoundRound

/-! # A tighter absolute bound before multiplication by the inverse root

That scale may approach a thousand. Below the first normal, use the
magnitudes of the actual product and its rounded word directly. -/

namespace Lachesis.AllReduce.Bound
open Lachesis.Float Lachesis.Adam
set_option maxRecDepth 4096

private theorem grid (s : Bool) {n : ℕ} {q : ℤ} (hn : n ≠ 0) :
    f32.mag .rn s true n 1 q = f32.mag .rn s false n 1 q ∨
    f32.mag .rn s true n 1 q ≤ 2^23 ∧ (n:ℝ)*2^q ≤ 1/2^126 := by
  have hlo : 2^n.log2 ≤ n := Nat.log2_self_le hn
  have hhi : n < 2^(n.log2+1) := Nat.lt_log2_self
  let L : ℤ := n.log2 + q
  let k := q-L+23
  have mag (ftz : Bool) : f32.mag .rn s ftz n 1 q =
      let M := if ftz then L else max L (-126)
      let v : ℤ := (M+127-1) * 2^23 + Mode.rn.rint s n 1 (q-M+23)
      if ftz && decide (v < 2^23) then 0 else v.toNat := by
    simp only [Fmt.mag,show Nat.log2 1 = 0 from rfl,Nat.cast_zero,sub_zero,pow_zero,
      mul_one,one_mul,ite_eq_right hlo.not_gt,show f32.fracWidth = 23 from rfl]
    rfl
  rw [mag true,mag false]
  dsimp only
  simp only [↓reduceIte,Bool.true_and,Bool.false_and,Bool.false_eq_true,decide_eq_true_eq]
  by_cases hl : -126 ≤ L
  · left
    rw [max_eq_left hl]
    have hsig : 2^23 ≤ Mode.rn.rint s n 1 k := by
      unfold Mode.rint
      refine le_trans ?_ (Nat.le_add_right _ _)
      apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      rw [one_mul,← pow_add,show (23:ℕ) + (-k).toNat = n.log2 + k.toNat by unfold k L; omega,
        pow_add]
      exact Nat.mul_le_mul_right _ hlo
    rw [ite_eq_right (show ¬ (L+127-1)*2^23 + (Mode.rn.rint s n 1 k:ℤ) < 2^23 by omega)]
  right
  have hsig : Mode.rn.rint s n 1 k ≤ 2^24 := by
    unfold Mode.rint
    refine le_trans (Nat.add_le_add_left (Bool.toNat_le _) _) ?_
    apply Nat.div_lt_of_lt_mul
    rw [one_mul,mul_comm (2^(-k).toNat),← pow_add,
      show (24:ℕ) + (-k).toNat = n.log2+1+k.toNat by unfold k L; omega,pow_add]
    exact Nat.mul_lt_mul_of_pos_right hhi (by positivity)
  constructor
  · unfold k at hsig
    split <;> omega
  · have hh := mul_le_mul_of_nonneg_right (show (n:ℝ) ≤ 2^(n.log2+1) by exact_mod_cast hhi.le)
      (by positivity : (0:ℝ) ≤ 2^q)
    rw [← zpow_natCast,← zpow_add₀ two_ne_zero] at hh
    exact (hh.trans (zpow_le_zpow_right₀ (by norm_num)
      (show ((n.log2+1:ℕ):ℤ)+q ≤ -126 by unfold L at hl; omega))).trans (by norm_num)

private theorem rounded (s : Bool) (n : ℕ) (q : ℤ)
    (hb : |((Ex.num s n 1 q).toRat:ℝ)| ≤ 2^120) :
    ∃ w, f32.round .rn true false (.num s n 1 q) = some w ∧
      |real32 w - ((Ex.num s n 1 q).toRat:ℝ)| ≤ |((Ex.num s n 1 q).toRat:ℝ)|/2^24 + 2/2^126 := by
  have normal (h : f32.round .rn true false (.num s n 1 q) = f32.round .rn false false (.num s n 1 q)) :
      ∃ w, f32.round .rn true false (.num s n 1 q) = some w ∧
        |real32 w - ((Ex.num s n 1 q).toRat:ℝ)| ≤ |((Ex.num s n 1 q).toRat:ℝ)|/2^24 + 2/2^126 := by
    obtain ⟨w,hw,_,he,-⟩ := f32_nearest s (by decide) (hb.trans (by norm_num : (2:ℝ)^120 ≤ 2^127))
    refine ⟨w,h.trans hw,he.trans (max_le (le_add_of_nonneg_right (by positivity)) ?_)⟩
    exact (show (1:ℝ)/2^150 ≤ 2/2^126 by norm_num).trans (le_add_of_nonneg_left (by positivity))
  by_cases hn : n = 0
  · apply normal; simp only [Fmt.round,hn,↓reduceIte]
  rcases grid s (q:=q) hn with h|⟨ht,he⟩
  · apply normal; simp only [Fmt.round,h]
  let a := f32.mag .rn s true n 1 q
  let w := f32.sign s + a
  have hw : f32.round .rn true false (.num s n 1 q) = some w := by
    simp only [Fmt.round,hn,↓reduceIte,w,a,show f32.low = 0 from rfl,pow_zero,mul_one,Option.map_id']
    rw [ite_eq_left (ht.trans (by decide : 2^23 ≤ f32.maxFin))]
  have hm : w % 2^31 = a := by
    unfold w
    cases s <;> simp [Fmt.sign,show f32.signMaskNat = 2^31 from rfl] <;> unfold a <;> omega
  have ha : a ≤ 2^23 := ht
  obtain ⟨_,_,_,ew⟩ := f32_raw hm (by omega : a < 255*2^23)
  have h : |real32 w| ≤ 1/2^126 := by
    rw [real32,ew,num_abs,show max (a/2^23) 1 = 1 by omega]
    rw [show (if a/2^23 = 0 then 0 else 2^23) + a%2^23 = a by split <;> omega]
    norm_num
    linarith only [show (a:ℝ) ≤ 2^23 by exact_mod_cast ha]
  refine ⟨w,hw,(abs_sub _ _).trans ?_⟩
  rw [num_abs,Nat.cast_one,div_one]
  linarith only [h,he,show (0:ℝ) ≤ (n:ℝ)*2^q by positivity]

theorem product {x y z : ℕ} (h : Times x y z)
    (hx : (f32.ex false x).fin = true) (hy : (f32.ex false y).fin = true)
    (hb : |ftz32 x * ftz32 y| ≤ 2^120) :
    (f32.ex false z).fin = true ∧
    |ftz32 z - ftz32 x * ftz32 y| ≤ |ftz32 x * ftz32 y| / 2^24 + 3/2^126 := by
  obtain ⟨hf,-⟩ := mul_ftz h hx hy hb
  have parts {w : ℕ} (hw : (f32.ex false w).fin = true) :
      ∃ s n q, f32.ex true w = .num s n 1 q := by
    obtain ⟨u,hu⟩ := Fmt.decode_fin hw
    rw [Fmt.ex,hu]
    exact ⟨_,_,_,rfl⟩
  have dy : ∃ s n q, Arith.mul.eval .rn ([x,y].map (f32.ex true)) = .num s n 1 q ∧
      ((Ex.num s n 1 q).toRat:ℝ) = ftz32 x * ftz32 y := by
    obtain ⟨s,n,q,ex⟩ := parts hx
    obtain ⟨t,m,p,ey⟩ := parts hy
    rw [List.map_cons,List.map_cons,List.map_nil,ftz32,ftz32,ex,ey,Arith.eval]
    refine ⟨_,_,_,rfl,?_⟩
    cases s <;> cases t <;> simp [num_value,zpow_add₀ (two_ne_zero : (2:ℝ) ≠ 0)] <;> ring
  obtain ⟨s,n,q,he,eq⟩ := dy
  obtain ⟨w,hw,ew⟩ := rounded s n q (by rwa [eq])
  have hz : z = w := (AluOp.gives_flt_some (by simpa only [Bool.false_eq_true,↓reduceIte,he] using hw)).mp h
  rw [eq,← hz] at ew
  exact ⟨hf,(abs_sub_le _ (real32 z) _).trans (by linarith only [ew,(ftz_input_error hf).2])⟩

end Lachesis.AllReduce.Bound
