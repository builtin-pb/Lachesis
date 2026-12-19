import Proofs.Kit.Value.Dot.Fused

/-! # Accuracy of D15's alignment

The term setting the raw exponent fits the window exactly. Each other
term loses less than one grid step, regardless of sign. The bound below
also covers a window fixed by the architectural floor, even when
all active products lie below it.
-/

namespace Lachesis.Numerics

open Lachesis.Float (Term)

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

#print axioms fused_error
#print axioms fused_zero

end Lachesis.Numerics
