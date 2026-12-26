import Kernels.MegaMoeEightGpus.Layer
import Proofs.Kit.Value.Dot.Decode

/-! # The bound: what the tensor cores' window and rounding lose

One step cuts its terms to 25 bits below the largest place and its sum to single precision (`fused`, `roundD`). These lemmas were the Kit's (`Proofs/Kit/Value/Dot`) until the finished kernels' proofs left the tree; they belong there. -/

namespace Lachesis.MegaMoeEightGpus.Near
open Lachesis.Numerics
open Lachesis.Float (Fmt Ex Term f16 f32)

set_option maxRecDepth 2048

theorem floor_shift (n : Nat) (k : ℤ) :
    (if 0 ≤ k then n * 2 ^ k.toNat else n / 2 ^ (-k).toNat) = ⌊(n : ℝ) * 2 ^ k⌋₊ := by
  split
  next h =>
    have hp : (2 : ℝ) ^ k = ((2 ^ k.toNat : Nat) : ℝ) := by
      rw [Nat.cast_pow,Nat.cast_ofNat,← zpow_natCast,Int.toNat_of_nonneg h]
    rw [hp,← Nat.cast_mul,Nat.floor_natCast]
  next h =>
    have hp : (2 : ℝ) ^ k = (((2 ^ (-k).toNat : Nat) : ℝ))⁻¹ := by
      rw [Nat.cast_pow,Nat.cast_ofNat,← zpow_natCast,Int.toNat_of_nonneg (by omega),← zpow_neg,neg_neg]
    rw [hp,← div_eq_mul_inv,Nat.floor_div_natCast,Nat.floor_natCast]

theorem term_shift (n : ℤ) (k : ℤ) :
    ((n * 2 ^ k.toNat).tdiv (2 ^ (-k).toNat)).natAbs =
      ⌊(n.natAbs : ℝ) * 2 ^ k⌋₊ := by
  rw [← floor_shift,Int.natAbs_tdiv,Int.natAbs_mul,Int.natAbs_pow,Int.natAbs_pow]
  change n.natAbs * 2 ^ k.toNat / 2 ^ (-k).toNat = _
  split
  next h => simp [show (-k).toNat = 0 by omega]
  next h => simp [show k.toNat = 0 by omega]

private theorem trunc_sum (q : ℤ) (ts : List Term) (s : ℤ) :
    ((ts.foldl (fun s t =>
      let k := t.exp - t.frac - q
      s + (t.sig * 2 ^ k.toNat).tdiv (2 ^ (-k).toNat)) s).natAbs : ℝ) * 2 ^ q ≤
      (s.natAbs : ℝ) * 2 ^ q + (ts.map fun t => (t.sig.natAbs : ℝ) * 2 ^ (t.exp - t.frac : ℤ)).sum := by
  induction ts generalizing s with
  | nil => simp
  | cons t ts ih =>
    simp only [List.foldl_cons,List.map_cons,List.sum_cons]
    refine (ih _).trans ?_
    rw [← add_assoc]
    refine add_le_add_left ?_ _
    let k := t.exp - t.frac - q
    let y := (t.sig * 2 ^ k.toNat).tdiv (2 ^ (-k).toNat)
    have h : ((s+y).natAbs : ℝ) ≤ (s.natAbs : ℝ) + y.natAbs := by exact_mod_cast Int.natAbs_add_le s y
    refine (mul_le_mul_of_nonneg_right h (by positivity : (0 : ℝ) ≤ 2 ^ q)).trans ?_
    rw [add_mul]
    refine add_le_add_right ?_ _
    unfold y
    rw [term_shift]
    refine (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) (by positivity)).trans_eq ?_
    rw [mul_assoc,← zpow_add₀ two_ne_zero,show k+q = t.exp - t.frac by unfold k; omega]

theorem fused_abs (F : Nat) (floor : ℤ) (ts : List Term) :
    let (s,q) := fused F floor ts
    (s.natAbs : ℝ) * 2 ^ q ≤ (ts.map fun t => (t.sig.natAbs : ℝ) * 2 ^ (t.exp - t.frac : ℤ)).sum := by
  simp only [fused]
  exact (trunc_sum _ _ 0).trans_eq (by simp)

private theorem align_error (n k q : ℤ) :
    let z := (n * 2 ^ k.toNat).tdiv (2 ^ (-k).toNat)
    |(z : ℝ) * 2 ^ q - n * 2 ^ (k + q)| ≤ 2 ^ q ∧
      (0 ≤ k → (z : ℝ) * 2 ^ q = n * 2 ^ (k + q)) := by
  dsimp only
  by_cases hk : 0 ≤ k
  · simp only [show (-k).toNat = 0 by omega, pow_zero, Int.tdiv_one]
    rw [Int.cast_mul,Int.cast_pow,Int.cast_ofNat,← zpow_natCast,Int.toNat_of_nonneg hk,
      zpow_add₀ two_ne_zero,mul_assoc,sub_self,abs_zero]
    exact ⟨by positivity,fun _ => rfl⟩
  · simp only [show k.toNat = 0 by omega, pow_zero, mul_one]
    refine ⟨?_,fun h => (hk h).elim⟩
    let d := (2 : ℤ) ^ (-k).toNat
    have hd : 0 < d := by unfold d; positivity
    have hm : |(n.tmod d : ℝ)| ≤ d := by
      have h₁ := Int.tmod_lt_of_pos n hd
      have h₂ := Int.tmod_lt_of_pos (-n) hd
      rw [Int.neg_tmod] at h₂
      exact_mod_cast (abs_le.mpr (show -d ≤ n.tmod d ∧ n.tmod d ≤ d by omega))
    have he : ((n.tdiv d : ℤ) : ℝ) * d = n - (n.tmod d : ℝ) := by
      exact_mod_cast Int.tdiv_mul_self n d
    have hx : (d : ℝ) * 2 ^ (k + q) = 2 ^ q := by
      unfold d
      rw [Int.cast_pow,Int.cast_ofNat,← zpow_natCast,Int.toNat_of_nonneg (by omega),
        ← zpow_add₀ two_ne_zero,neg_add_cancel_left]
    rw [← hx,← mul_assoc,he,← sub_mul,sub_right_comm,sub_self,zero_sub,abs_mul,abs_neg,
      abs_of_pos (by positivity : (0:ℝ) < 2 ^ (k+q))]
    exact mul_le_mul_of_nonneg_right hm (by positivity)

private theorem window (ts : List Term) (lo : ℤ) :
    let e := ts.foldl (fun e t => if t.sig == 0 then e else max e t.exp) lo
    lo ≤ e ∧ (∀ t ∈ ts, t.sig ≠ 0 → t.exp ≤ e) ∧
      (lo < e → ∃ t ∈ ts, t.sig ≠ 0 ∧ e = t.exp) := by
  induction ts generalizing lo with
  | nil => simp
  | cons t ts ih =>
    dsimp only [List.foldl_cons]
    let l := if t.sig == 0 then lo else max lo t.exp
    obtain ⟨hh,hu,hm⟩ := ih l
    have h : lo ≤ l := by unfold l; split <;> omega
    refine ⟨h.trans hh,?_,?_⟩
    · intro u hr hz
      rcases List.mem_cons.mp hr with rfl | hr
      · exact le_trans (by simp [l,hz]) hh
      · exact hu _ hr hz
    · intro h'
      rcases lt_or_eq_of_le hh with hi|he
      · obtain ⟨u,hu,h₁,h₂⟩ := hm hi
        exact ⟨u,List.mem_cons_of_mem _ hu,h₁,h₂⟩
      · rw [← he] at h' ⊢
        refine ⟨t,List.mem_cons_self ..,?_⟩
        unfold l at *
        split at h'
        · omega
        next hn => exact ⟨by simpa using hn,by rw [ite_eq_right hn]; omega⟩

private theorem trunc_error (q : ℤ) (ts : List Term) (s : ℤ) :
    let z := ts.foldl (fun s t =>
      let k := t.exp - t.frac - q
      s + (t.sig * 2 ^ k.toNat).tdiv (2 ^ (-k).toNat)) s
    let err := |(z : ℝ) * 2 ^ q - (s * 2 ^ q +
      (ts.map (fun t => (t.sig : ℝ) * 2 ^ (t.exp - t.frac : ℤ))).sum)|
    err ≤ ts.length * 2 ^ q ∧
      ((∃ t ∈ ts, q ≤ t.exp - t.frac) → err + 2 ^ q ≤ ts.length * 2 ^ q) := by
  induction ts generalizing s with
  | nil => simp
  | cons t ts ih =>
    let k := t.exp - t.frac - q
    let y := (t.sig * 2 ^ k.toNat).tdiv (2 ^ (-k).toNat)
    let z := ts.foldl (fun s t =>
      let k := t.exp - t.frac - q
      s + (t.sig * 2 ^ k.toNat).tdiv (2 ^ (-k).toNat)) (s+y)
    let x := (t.sig : ℝ) * 2 ^ (t.exp - t.frac : ℤ)
    let u := (ts.map (fun t => (t.sig : ℝ) * 2 ^ (t.exp - t.frac : ℤ))).sum
    have ha : |(y : ℝ) * 2 ^ q - x| ≤ 2 ^ q ∧ (0 ≤ k → (y : ℝ) * 2 ^ q = x) := by
      unfold x; simpa only [k,sub_add_cancel] using align_error t.sig k q
    have ht : |(z : ℝ) * 2 ^ q - (s * 2 ^ q + (x + u))| ≤
        |(z : ℝ) * 2 ^ q - ((↑(s+y) : ℝ) * 2 ^ q + u)| + |(y : ℝ) * 2 ^ q - x| := by
      refine le_trans ?_ (abs_add_le ..)
      apply le_of_eq; congr 1; rw [Int.cast_add]; ring
    obtain ⟨hb,hc⟩ := ih (s+y)
    simp only [List.foldl_cons,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    refine ⟨ht.trans ((add_le_add hb ha.1).trans_eq (by ring)),?_⟩
    rintro ⟨v,hv,hq⟩
    refine le_trans (add_le_add_left ht _) ?_
    rw [add_mul,one_mul]
    rcases List.mem_cons.mp hv with rfl|hv
    · rw [ha.2 (by unfold k;omega),sub_self,abs_zero,add_zero]
      exact add_le_add_left hb _
    · rw [add_right_comm]
      exact add_le_add (hc ⟨v,hv,hq⟩) ha.1

/-- The maximum place is bounded by B. Where no active term reaches the
architecture floor, all terms together cost at most half a step each
at that budget. This case matters for bf16 products. -/
theorem fused_error {F : Nat} {lo : ℤ} {ts : List Term} {B : ℝ}
    (hf : ∀ t ∈ ts, t.frac ≤ F)
    (hplace : ∀ t ∈ ts, t.sig ≠ 0 → (2 : ℝ) ^ t.exp ≤ B)
    (hl : 2 * (2:ℝ) ^ lo ≤ B) (hn : 2 ≤ ts.length) :
    let (s,q) := fused F lo ts
    |(s : ℝ) * 2 ^ q - (ts.map (fun t => (t.sig : ℝ) * 2 ^ (t.exp - t.frac : ℤ))).sum| ≤
      ((ts.length : ℝ) - 1) * B / 2 ^ F := by
  let e := ts.foldl (fun e t => if t.sig == 0 then e else max e t.exp) lo
  obtain ⟨he,_,hm⟩ := window ts lo
  have hn' : (2:ℝ) ≤ ts.length := by exact_mod_cast hn
  have hr := trunc_error (e-F) ts 0
  simp only [Int.cast_zero,zero_mul,zero_add] at hr
  rcases lt_or_eq_of_le he with ha|ha
  · obtain ⟨t,ht,hz,eq⟩ := hm ha
    have hb : (2 : ℝ) ^ e ≤ B := by unfold e; rw [eq]; exact hplace _ ht hz
    have hq : e - F ≤ t.exp - t.frac := by
      have := hf t ht
      unfold e; omega
    refine le_trans ?_ (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hb (by linarith : (0:ℝ) ≤ ts.length - 1)) (by positivity))
    rw [mul_div_assoc,← zpow_natCast,← zpow_sub₀ two_ne_zero,sub_mul,one_mul]
    exact le_sub_iff_add_le.mpr (hr.2 ⟨t,ht,hq⟩)
  · refine hr.1.trans ?_
    change lo = e at ha
    rw [← ha,zpow_sub₀ two_ne_zero,zpow_natCast,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (by positivity)
    linarith only [mul_le_mul_of_nonneg_left hl (by linarith : (0:ℝ) ≤ ts.length - 1),
      mul_le_mul_of_nonneg_right hn' (by positivity : (0:ℝ) ≤ 2^lo)]

/-- With only the incoming term active, alignment has no effect. -/
theorem fused_zero {F : Nat} {lo : ℤ} {t : Term} {ps : List Term}
    (hf : t.frac ≤ F) (hl : lo ≤ t.exp) (hz : ∀ u ∈ ps, u.sig = 0) :
    let (s,q) := fused F lo (t::ps)
    (s : ℝ) * 2 ^ q = (t.sig : ℝ) * 2 ^ (t.exp - t.frac : ℤ) := by
  induction ps with
  | nil =>
    simp only [fused,List.foldl_cons,List.foldl_nil,zero_add,beq_iff_eq,max_eq_right hl]
    by_cases h : t.sig = 0
    · simp [h]
    rw [ite_eq_right h]
    let k : ℤ := t.exp - t.frac - (t.exp - F)
    simpa only [k,sub_add_cancel] using
      (align_error t.sig k (t.exp - F)).2 (by unfold k; omega)
  | cons u ps ih =>
    have h : fused F lo (t::u::ps) = fused F lo (t::ps) := by
      simp [fused,hz u (List.mem_cons_self ..)]
    rw [h]
    exact ih fun v hv => hz v (List.mem_cons_of_mem _ hv)

private theorem mag_rz (neg : Bool) {n : Nat} {q : ℤ} (hn : 0 < n)
    (hsize : (n : ℝ) * 2 ^ q < 2 ^ 127) :
    ∃ (L : ℤ) (r : Nat), -126 ≤ L ∧ L ≤ 127 ∧ r < 2^24 ∧ (-126 < L → 2^23 ≤ r) ∧
      f32.mag .rz neg false n 1 q = ((L+126)*2^23 + r).toNat ∧
      (r : ℝ) * 2 ^ (L-23) ≤ (n : ℝ) * 2 ^ q ∧
      (∀ R : ℝ, n * 2 ^ q ≤ R →
        (2 ^ (-126:ℤ) ≤ R ∨ ∃ v : Nat, (n : ℝ) * 2 ^ q = v * 2 ^ (-149:ℤ)) →
        (n : ℝ) * 2 ^ q - r * 2 ^ (L-23) ≤ R / 2^23) := by
  let e := (n.log2 : ℤ) + q
  let L := max e (-126)
  let k := q - L + 23
  let r := ⌊(n : ℝ) * 2 ^ k⌋₊
  have h₀ : (2 : ℝ) ^ n.log2 ≤ n := by exact_mod_cast Nat.log2_self_le hn.ne'
  have h₁ : (n : ℝ) < 2 ^ (n.log2 + 1) := by exact_mod_cast Nat.lt_log2_self
  have he : e < 127 := by
    apply (zpow_lt_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
    rw [show e = (n.log2 : ℤ)+q from rfl,zpow_add₀ two_ne_zero,zpow_natCast]
    exact (mul_le_mul_of_nonneg_right h₀ (by positivity)).trans_lt (by simpa using hsize)
  refine ⟨L,r,le_max_right ..,max_le (by omega) (by decide),?_,?_,?_,?_,?_⟩
  · apply (Nat.floor_lt (by positivity)).mpr
    refine (mul_lt_mul_of_pos_right h₁ (by positivity : (0 : ℝ) < 2 ^ k)).trans_le ?_
    rw [← zpow_natCast,← zpow_add₀ two_ne_zero,Nat.cast_pow,Nat.cast_ofNat,← zpow_natCast]
    apply zpow_le_zpow_right₀ (by norm_num)
    unfold k L e; omega
  · intro h
    apply Nat.le_floor
    refine le_trans ?_ (mul_le_mul_of_nonneg_right h₀ (by positivity : (0 : ℝ) ≤ 2 ^ k))
    rw [Nat.cast_pow,Nat.cast_ofNat,← zpow_natCast,← zpow_natCast (n := n.log2),← zpow_add₀ two_ne_zero]
    have : L = e := by unfold L at *; omega
    rw [show (n.log2 : ℤ) + k = (23 : ℤ) by unfold k e at *; omega]
    exact le_rfl
  · have hn' := Nat.log2_self_le hn.ne'
    have hf : f32.fracWidth = 23 := rfl
    have hb : f32.exponentBias = 127 := rfl
    simp only [Fmt.mag,Float.Mode.rint,hf,hb,show (1 : Nat).log2 = 0 from rfl,pow_zero,mul_one,one_mul,hn'.not_gt,
      ↓reduceIte,Nat.cast_zero,sub_zero,Nat.cast_ofNat,Bool.false_eq_true,Bool.false_and,Bool.and_false,
      Bool.toNat_false,add_zero,show (1:ℤ)-127 = -126 from rfl]
    unfold r
    rw [← floor_shift]
    split <;> rename_i hk
    · rw [show (-k).toNat = 0 by omega, pow_zero, Nat.div_one]
      unfold k L e
      omega
    · rw [show k.toNat = 0 by omega, pow_zero, mul_one]
      unfold k L e
      omega
  · exact (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity : (0:ℝ) ≤ n*2^k))
      (by positivity : (0 : ℝ) ≤ 2 ^ (L-23))).trans_eq
      (by rw [mul_assoc,← zpow_add₀ two_ne_zero,show k+(L-23) = q by unfold k; omega])

  · intro R hR hlat
    have he₀ : (2 : ℝ) ^ e ≤ n * 2 ^ q := by
      unfold e
      rw [zpow_add₀ two_ne_zero,zpow_natCast]
      exact mul_le_mul_of_nonneg_right h₀ (by positivity)
    have hx : (n:ℝ) * 2 ^ k * 2 ^ (L-23) = n * 2 ^ q := by
      rw [mul_assoc,← zpow_add₀ two_ne_zero,show k+(L-23) = q by unfold k; omega]
    by_cases hs : R < 2 ^ (-126:ℤ)
    · have hl : L = -126 := by
        have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp ((he₀.trans hR).trans_lt hs)
        unfold L; omega
      obtain ⟨v,hv⟩ := hlat.resolve_left hs.not_ge
      have hv' : (n:ℝ) * 2 ^ k = v := by
        apply mul_right_cancel₀ (show (2 : ℝ) ^ (L-23) ≠ 0 by positivity)
        rw [hx,hv,hl]
        rfl
      have hr : r = v := by unfold r; rw [hv',Nat.floor_natCast]
      rw [hr,← hv',hx,sub_self]
      exact div_nonneg (le_trans (by positivity) hR) (by positivity)
    · have hl : (2 : ℝ) ^ L ≤ R := by
        unfold L; rcases max_choice e (-126) with h|h <;> rw [h]
        · exact he₀.trans hR
        · exact le_of_not_gt hs
      have ht := mul_le_mul_of_nonneg_right
        (Nat.lt_floor_add_one ((n:ℝ) * 2 ^ k)).le (by positivity : (0:ℝ) ≤ 2 ^ (L-23))
      rw [hx,add_mul,one_mul] at ht
      refine le_trans (sub_le_iff_le_add'.mpr ht) ?_
      rw [zpow_sub₀ two_ne_zero,show (2:ℝ) ^ (23:ℤ) = 2^23 by norm_num]
      exact div_le_div_of_nonneg_right hl (by positivity)

/-- Rounding toward zero loses at most one ulp at the given magnitude
budget. A subnormal below the budget floor may instead be exact. -/
theorem roundD_error {s q : ℤ} (h : (s.natAbs : ℝ) * 2 ^ q < 2 ^ 127) :
    ∃ w, roundD false f32 s q = some w ∧ (f32.ex false w).fin = true ∧
      |((f32.ex false w).toRat : ℝ)| ≤ (s.natAbs : ℝ) * 2 ^ q ∧
      (∀ R : ℝ, s.natAbs * 2 ^ q ≤ R →
        (2 ^ (-126:ℤ) ≤ R ∨ ∃ v : Nat, (s.natAbs : ℝ) * 2 ^ q = v * 2 ^ (-149:ℤ)) →
        |((f32.ex false w).toRat : ℝ) - s * 2 ^ q| ≤ R / 2^23) := by
  by_cases hs : s = 0
  · subst s
    refine ⟨0,rfl,rfl,?_⟩
    rw [show f32.ex false 0 = Ex.num false 0 1 (-149) from rfl]
    simp [Ex.toRat]
    intros; positivity
  obtain ⟨L,r,hl,hu,hr,hn,hm,hv,ht⟩ := mag_rz (decide (s < 0)) (Int.natAbs_pos.mpr hs) h
  let b := ((L+126)*2^23 + r).toNat
  have hb : b ≤ f32.maxFin := by
    change b ≤ 2139095039
    unfold b; omega
  let neg := if b = 0 then false else decide (s < 0)
  obtain ⟨hf,ha⟩ := Float.f32_signed_place neg hl hu hr hn
  refine ⟨f32.sign neg + b,?_,hf,?_⟩
  · unfold b at hb
    simp only [roundD,hs,↓reduceIte,show mode f32 = .rz from rfl,hm,ite_eq_left hb]
    change some (if b = 0 then 0 else f32.sign (decide (s < 0)) + b) = _
    unfold neg
    split
    next hz => rw [hz]; rfl
    rfl
  let a : ℝ := if s < 0 then -1 else 1
  have ha' : |a| = 1 := by unfold a; split <;> norm_num
  have he : (s : ℝ) = a * s.natAbs := by
    have hs' : s = (if s < 0 then (-1:ℤ) else 1) * s.natAbs := by split <;> omega
    simpa [a] using congrArg (fun n : ℤ => (n:ℝ)) hs'
  have hw : ((f32.ex false (f32.sign neg + b)).toRat : ℝ) = a * (r * 2 ^ (L-23)) := by
    rw [ha]
    by_cases hb' : b = 0
    · have : r = 0 := by unfold b at hb'; omega
      simp [this]
    · simp [a,neg,hb']
  rw [hw,abs_mul,ha',one_mul,abs_of_nonneg (by positivity : (0:ℝ) ≤ r * 2 ^ (L-23))]
  refine ⟨hv,fun R hR hlat => ?_⟩
  rw [he,mul_assoc a (s.natAbs : ℝ),← mul_sub,abs_mul,ha',one_mul,abs_sub_comm,
    abs_of_nonneg (sub_nonneg.mpr hv)]
  exact ht R hR hlat

private theorem on_grid (s : ℤ) {q : ℤ} (h : -149 ≤ q) :
    ∃ v : Nat, (s.natAbs : ℝ) * 2 ^ q = v * 2 ^ (-149:ℤ) := by
  refine ⟨s.natAbs * 2 ^ (q+149).toNat,?_⟩
  rw [Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_assoc,← zpow_natCast,
    Int.toNat_of_nonneg (by omega),← zpow_add₀ two_ne_zero,show q+149+-149=q by omega]

theorem product_align {c : Nat} {t : Term} {ps : List Term} {S B : ℝ}
    (ht : f32.decode c = some t)
    (hc : |((f32.ex false c).toRat : ℝ)| ≤ B)
    (le : S ≤ B)
    (hp : ∀ u ∈ ps, u.frac ≤ 25 ∧ (u.sig ≠ 0 → (2:ℝ) ^ (-126:ℤ) ≤ S ∧ (2:ℝ) ^ u.exp ≤ B)) :
    let (s,q) := fused 25 (-133) (t::ps)
    ((2:ℝ) ^ (-126:ℤ) ≤ S ∨ ∃ v : Nat, (s.natAbs : ℝ) * 2 ^ q = v * 2 ^ (-149:ℤ)) ∧
    |(s : ℝ) * 2 ^ q - (((f32.ex false c).toRat : ℝ) +
      (ps.map (fun u => (u.sig : ℝ) * 2 ^ (u.exp - u.frac : ℤ))).sum)| ≤
      ps.length * B / 2^25 := by
  obtain ⟨hf,hl,hb⟩ := Fmt.decode_place ht
  change t.frac = 23 at hf
  change -126 ≤ t.exp at hl
  change (2:ℝ)^t.exp ≤ max |((f32.ex false c).toRat : ℝ)| (2 ^ (-126:ℤ)) at hb
  by_cases h : ∃ u ∈ ps, u.sig ≠ 0
  · obtain ⟨u,hu,hz⟩ := h
    have hS := ((hp u hu).2 hz).1
    have h₀ := hS.trans le
    have hh := fused_error (F:=25) (ts:=t::ps) (B:=B) (lo := -133)
      (fun v hv => by
        rcases List.mem_cons.mp hv with rfl | hv
        · omega
        · exact (hp v hv).1)
      (fun v hv => by
        rcases List.mem_cons.mp hv with rfl | hv
        · exact fun _ => hb.trans (max_le hc h₀)
        · exact fun hn => ((hp v hv).2 hn).2)
      (le_trans (by norm_num) h₀) (by have := List.length_pos_of_mem hu; simp only [List.length_cons]; omega)
    generalize fused 25 (-133) (t::ps) = z at hh ⊢
    obtain ⟨s,q⟩ := z
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one,
      add_sub_cancel_right,← Fmt.signed_decode ht] at hh
    exact ⟨.inl hS,hh⟩
  · have hz : ∀ u ∈ ps, u.sig = 0 := by
      intro u hu
      exact by_contra fun hn => h ⟨u,hu,hn⟩
    have he := fused_zero (F:=25) (lo := -133) (t:=t) (by omega) (by omega) hz
    generalize fused 25 (-133) (t::ps) = z at he ⊢
    obtain ⟨s,q⟩ := z
    change (s:ℝ) * 2 ^ q = _ at he
    constructor
    · have hmag : (s.natAbs:ℝ) * 2 ^ q = t.sig.natAbs * (2:ℝ) ^ (t.exp - t.frac : ℤ) := by
        simpa [abs_mul,abs_of_pos (by positivity : (0:ℝ) < 2 ^ q),
          abs_of_pos (by positivity : (0:ℝ) < 2 ^ (t.exp - t.frac : ℤ))] using congrArg abs he
      rw [hmag]
      exact .inr (on_grid _ (by omega))
    · rw [he,Fmt.signed_decode ht,List.sum_eq_zero,add_zero,sub_self,abs_zero]
      · have := (abs_nonneg _).trans hc
        positivity
      · intro x hx
        obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hx
        simp [hz u hu]

end Lachesis.MegaMoeEightGpus.Near
