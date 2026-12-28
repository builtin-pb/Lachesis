import Kernels.SpeculativeTree.FPBase

/-! # Two error estimates for sums

All finite words lie on the subnormal lattice, so adding two of them
never pays the absolute underflow allowance. Below 2 the last place
has size at most 2⁻²³. The endpoint 2 itself is exact. -/

namespace Lachesis.SpeculativeTree
open Lachesis.Float

set_option maxRecDepth 4096

variable {a b : Nat}

private theorem lattice (ha : (f32.ex false a).fin) : ∃ k : ℤ, value a = k / (2:ℝ)^149 := by
  obtain ⟨s,L,r,hL,-,-,-,he⟩ := f32_finite_word (Nat.mod_lt a (by decide : 0 < 2^32))
    (by rw [f32_ex_mod]; exact ha)
  rw [f32_ex_mod] at he
  refine ⟨(if s then -1 else 1) * (r:ℤ) * 2^(L+126).toNat, ?_⟩
  rw [value, he, eq_div_iff (by positivity : (2:ℝ)^149 ≠ 0), mul_assoc _ ((2:ℝ)^(L-23)),
    ← zpow_natCast, ← zpow_add₀ two_ne_zero, show L-23+(149:Nat) = ((L+126).toNat:ℤ) by omega,
    zpow_natCast]
  cases s <;> simp

theorem fp_add_rel (ha : (f32.ex false a).fin ∧ 0 ≤ value a)
    (hb : (f32.ex false b).fin ∧ 0 ≤ value b) (h : value a + value b ≤ 2^120) :
    let s := fp .add a b
    (f32.ex false s).fin ∧ 0 ≤ value s ∧
      |value s - (value a + value b)| ≤ (value a + value b)/2^24 := by
  have hz := add_nonneg ha.2 hb.2
  have h' : |value a + value b| ≤ 2^120 := by rwa [abs_of_nonneg hz]
  obtain ⟨hf,he,hp⟩ := f32_add (AluOp.gives_f32_apply _ .rn false false _) ha.1 hb.1 h'
  refine ⟨hf,hp hz,?_⟩
  change |value (fp .add a b) - (value a + value b)| ≤
      max (|value a + value b|/2^24) (1/2^150) at he
  rw [abs_of_nonneg hz] at he
  rcases le_total (1/2^150 : ℝ) ((value a + value b)/2^24) with h₁|h₁
  · rwa [max_eq_left h₁] at he
  rw [max_eq_right h₁] at he
  obtain ⟨x,hx⟩ := lattice ha.1
  obtain ⟨y,hy⟩ := lattice hb.1
  obtain ⟨z,hz'⟩ := lattice (a := fp .add a b) hf
  rw [hx, hy, hz', ← add_div, ← sub_div, abs_div, abs_of_pos (by positivity : (0:ℝ)<2^149),
    div_le_iff₀ (by positivity : (0:ℝ)<2^149), abs_le] at he
  have H : |z - (x+y)| < 1 := by
    have h' : |((z:ℝ) - (x+y))| < 1 := by rw [abs_lt]; constructor <;> linarith
    exact_mod_cast h'
  have heq : z = x+y := by rw [abs_lt] at H; omega
  rw [hx,hy,hz',heq,Int.cast_add,add_div,sub_self,abs_zero]
  exact div_nonneg (add_nonneg (hx ▸ ha.2) (hy ▸ hb.2)) (by positivity)

theorem sum_num (ha : (f32.ex false a).fin) (hb : (f32.ex false b).fin) :
    ∃ s n e, (f32.ex false a).add .rn (f32.ex false b) = .num s n 1 e ∧
      ((Ex.num s n 1 e).toRat : ℝ) = value a + value b := by
  obtain ⟨s,n,q,hx⟩ := ex_num ha
  obtain ⟨t,r,p,hy⟩ := ex_num hb
  rw [value, value, hx, hy]
  refine ⟨_,_,_,rfl,?_⟩
  rw [over_rat s n (min_le_left q p),over_rat t r (min_le_right q p), ← add_mul, ← Int.cast_add]
  simp only [num_value, Nat.cast_one,div_one]
  generalize Ex.over s n 1 (q-min q p) + Ex.over t r 1 (p-min q p) = z
  rw [← mul_assoc]
  congr 1
  by_cases hz : z = 0
  · simp [hz]
  simp only [hz,↓reduceIte,decide_eq_true_eq]
  split
  · rw [neg_one_mul,← Int.cast_natCast,← Int.cast_neg]
    congr 1; omega
  · rw [one_mul,← Int.cast_natCast]
    congr 1; omega

theorem fp_add_abs (ha : (f32.ex false a).fin ∧ 0 ≤ value a)
    (hb : (f32.ex false b).fin ∧ 0 ≤ value b) (h : value a + value b ≤ 2) :
    let s := fp .add a b
    (f32.ex false s).fin ∧ 0 ≤ value s ∧ |value s - (value a + value b)| ≤ 1/2^24 ∧
    value (fp .div s 0x3f800000) = value s := by
  obtain ⟨hf,hp,he⟩ := fp_add_rel ha hb (h.trans (by norm_num))
  refine ⟨hf,hp,?_,div_one_value hf⟩
  rcases le_or_gt (value a + value b) 1 with h₁|h₁
  · exact he.trans (div_le_div_of_nonneg_right h₁ (by positivity))
  obtain ⟨s,n,e,hs,hv⟩ := sum_num ha.1 hb.1
  have hpos : 0 < ((Ex.num s n 1 e).toRat : ℝ) := (zero_lt_one.trans h₁).trans_le hv.ge
  have hs' : s = false := by
    cases s
    · rfl
    rw [num_value] at hpos
    norm_num at hpos
    exact (not_lt.mpr (by positivity) hpos).elim
  subst s
  simp only [num_value, Bool.false_eq_true,↓reduceIte,one_mul] at hv
  obtain ⟨L,hl,hi,lo,r,hr,hm⟩ := f32.grid_rn false n (by decide : 0 < 1) e
  have hL : 0 ≤ L ∧ L ≤ 1 := by
    constructor
    · by_contra! hh
      have hb : (2:ℝ)^(L+1) ≤ 2^(0:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
      rw [zpow_zero] at hb
      exact (hi.trans_le hb).not_ge (h₁.le.trans hv.ge)
    · by_contra! hh
      have hl' := lo (by change (1:ℤ)-127 < L; omega)
      have hb : (2:ℝ)^(2:ℤ) ≤ 2^L := zpow_le_zpow_right₀ (by norm_num) (by omega)
      norm_num at hb
      linarith
  obtain ⟨hu,hn,ht⟩ := Fmt.rn_fits (.inr (.inr rfl)) (hv.le.trans h |>.trans (by
    change (2:ℝ) ≤ (2*2^23-1) * 2^(104:ℤ)
    norm_num)) hl hi lo hr
  have hw : fp .add a b =
      f32.sign false + ((L+f32.exponentBias-1)*2^f32.fracWidth+r).toNat := by
    apply fp_round
    change f32.round .rn false false ((f32.ex false a).add .rn (f32.ex false b)) = _
    rw [hs,Fmt.round,hm,ite_eq_left ht]
    simp [show f32.low = 0 from rfl]
  obtain ⟨_,hres⟩ := Fmt.ex_place (.inr (.inr rfl)) false hl hu hn ht
  rw [hw, value, hres]
  rw [hv] at hr
  obtain ⟨hl₁,hl₂⟩ := hL
  interval_cases L
  · norm_num [show f32.fracWidth = 23 from rfl] at hr ⊢
    rw [abs_le] at hr ⊢
    constructor <;> linarith
  · have heq := lo (by decide)
    norm_num [show f32.fracWidth = 23 from rfl] at heq hr ⊢
    have hh : value a + value b = 2 := by norm_num at hv; linarith
    have h' : |(r:ℝ) - 8388608| ≤ 1/2 := by rw [hh] at hr; linarith
    have : |(r:ℤ) - 8388608| < 1 := by
      exact_mod_cast (show |(r:ℝ) - 8388608| < 1 from h'.trans_lt (by norm_num))
    rw [abs_lt] at this
    rw [hh,show r = 8388608 by omega]
    norm_num

theorem Sampling.prob_le {x : Batch} {b K : Nat} {δ : ℝ} {p z : Nat}
    (h : Sampling x b K δ) (hp : p < x.nodes) (hz : z < x.vocab) :
    value ((x.tree b).prob p z) ≤ 2 := by
  have hs : value ((x.tree b).prob p z) ≤ mass (x.tree b) x.vocab p :=
    Finset.single_le_sum (fun i hi => (h.probabilities p hp i (Finset.mem_range.mp hi)).2)
      (Finset.mem_range.mpr hz)
  linarith [(abs_le.mp (h.normalized p hp)).2,h.small]

end Lachesis.SpeculativeTree
