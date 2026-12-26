import Kernels.FA4Causal.CloseMove

/-! # One row, block by block, over the reals

`Steps`: what holds of the numbers of `z` blocks, the keys from `b` on; `n` keys are kept, `s` are their exponents, `r` the exponent that belongs to the running maximum. `W`, `N` and `U` sum the computed weights, the weights times the values, and times their magnitudes, exactly; the row's own sums stay close to them, and they to the exact ones.
-/

namespace Lachesis.FA4Causal.Near
open Finset (range)

variable {n b : Nat} {s v P p : Nat → ℝ} {r κ M D ρ : ℝ}

structure Probabilities (n b : Nat) (s : Nat → ℝ) (r κ : ℝ) (P p : Nat → ℝ) : Prop where
  nonneg : ∀ k < 128, 0 ≤ P k
  columns : ∀ k < 128, if b+k < n then
      ∃ x : ℝ, x ≤ 8.001 ∧ |x - (s (b+k)-r)| ≤ (83*κ+1)/2^24 ∧
        |P k - (2:ℝ)^x| ≤ 6/2^24 * (2:ℝ)^x + 1/2^125
    else P k = 0 ∧ p k = 0
  rounding : ∀ k < 128, |p k-P k| ≤ 1/2^8*P k + (1/2^134)

noncomputable def mass (n : Nat) (s : Nat → ℝ) (r : ℝ) (j : Nat) : ℝ :=
  if j < n then (2:ℝ)^(s j-r) else 0

/-- Sum a per-key relative error plus a floor against any test function.
Both weights vanish outside the active keys, where V needs no bound. -/
private theorem weighted {f g : Nat → ℝ} {ε δ : ℝ}
    (hd : 0 ≤ δ) (hm : 0 ≤ M) (hv : ∀ j < n, |v j| ≤ M)
    (h : ∀ k < 128, if b+k < n then |f k-g k| ≤ ε*g k + δ else f k = 0 ∧ g k = 0) :
    |(∑ k ∈ range 128, f k*v (b+k)) - ∑ k ∈ range 128, g k*v (b+k)| ≤
      ε*(∑ k ∈ range 128, g k*|v (b+k)|) + 128*δ*M := by
  have hb (k : Nat) (hk : k ∈ range 128) :
      |f k*v (b+k)-g k*v (b+k)| ≤ ε*(g k*|v (b+k)|) + δ*M := by
    have hc := h k (Finset.mem_range.mp hk)
    split at hc
    next hj =>
      rw [← sub_mul,abs_mul]
      linarith only [mul_le_mul_of_nonneg_right hc (abs_nonneg (v (b+k))),
        mul_le_mul_of_nonneg_left (hv _ hj) hd]
    · rw [hc.1,hc.2,sub_self,abs_zero,zero_mul,mul_zero,zero_add]
      exact mul_nonneg hd hm
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hb).trans_eq ?_)
  rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  push_cast
  ring

namespace Probabilities

variable (h : Probabilities n b s r κ P p)
include h

theorem weighted_rounding (hm : 0 ≤ M) (hv : ∀ j < n, |v j| ≤ M) :
    |(∑ k ∈ range 128, p k*v (b+k)) - ∑ k ∈ range 128, P k*v (b+k)| ≤
      1/2^8*(∑ k ∈ range 128, P k*|v (b+k)|) + 128*(1/2^134)*M := by
  refine weighted (f := p) (g := P) (b := b) (ε := 1/2^8) (δ := 1/2^134) (by norm_num) hm hv ?_
  intro k hk
  have hc := h.columns _ hk
  split at hc
  next hj =>
    rw [ite_eq_left hj]
    linarith only [h.rounding k hk]
  next hj =>
    rw [ite_eq_right hj]
    exact hc.symm

theorem total :
    0 ≤ ∑ k ∈ range 128, P k ∧ (∑ k ∈ range 128, P k) ≤ 257*128 := by
  have ub (k : Nat) (hk : k ∈ range 128) : P k ≤ 257 := by
    have hc := h.columns k (Finset.mem_range.mp hk)
    split at hc
    · obtain ⟨x,hx,-,hp⟩ := hc
      exact p_le hx hp
    · rw [hc.1]; norm_num
  refine ⟨Finset.sum_nonneg fun k hk => h.nonneg _ (Finset.mem_range.mp hk),
    (Finset.sum_le_sum ub).trans (by norm_num)⟩

theorem magnitude (hm : 0 ≤ M) (hv : ∀ j < n, |v j| ≤ M) :
    let u := ∑ k ∈ range 128, P k*|v (b+k)|
    (0 ≤ u ∧ u ≤ (∑ k ∈ range 128, P k)*M) ∧
    (∑ k ∈ range 128, p k*|v (b+k)|) ≤ (1+1/2^8)*u + 64/2^24*M := by
  dsimp only
  refine ⟨⟨Finset.sum_nonneg fun k hk =>
    mul_nonneg (h.nonneg _ (Finset.mem_range.mp hk)) (abs_nonneg _),?_⟩,?_⟩
  · rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun k hk => ?_
    have hk' := Finset.mem_range.mp hk
    by_cases hj : b+k < n
    · exact mul_le_mul_of_nonneg_left (hv _ hj) (h.nonneg _ hk')
    have hc := h.columns _ hk'
    rw [ite_eq_right hj] at hc
    rw [hc.1,zero_mul,zero_mul]
  · have hx := h.weighted_rounding (v := fun j => |v j|) hm (by simpa only [abs_abs] using hv)
    simp only [abs_abs] at hx
    linarith only [(abs_le.mp hx).2,hm]

/-- Compare transported weights with exact shifted weights. The same
estimate applies to the denominator, numerator and absolute product sum. -/
theorem compare (hk : 0 ≤ κ) (hu : κ ≤ 2^10) (ht : Transport D ρ)
    (hm : 0 ≤ M) (hv : ∀ j < n, |v j| ≤ M) :
    |ρ*(∑ k ∈ range 128, P k*v (b+k)) -
        ∑ k ∈ range 128, mass n s (r+D) (b+k)*v (b+k)| ≤
      (0.000106+0.0000035*κ)*(∑ k ∈ range 128, mass n s (r+D) (b+k)*|v (b+k)|) + 128/2^50*M := by
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc ρ]
  refine (weighted (f := fun k => ρ*P k) (g := fun k => mass n s (r+D) (b+k)) (b := b)
    (ε := 0.000106+0.0000035*κ) (δ := 1/2^50)
    (by norm_num) hm hv ?_).trans_eq (by ring)
  intro k hk'
  have hc := h.columns k hk'
  unfold mass
  split at hc
  next hj =>
    obtain ⟨x,hx,hs,hp⟩ := hc
    rw [ite_eq_left hj,ite_eq_left hj,← sub_sub]
    exact ht.weight hk hu hx hs hp
  next hj =>
    simp only [ite_eq_right hj,hc.1,mul_zero,and_self]

end Probabilities

/-! ## The row's own sums -/

section
variable {z M W N U l o a w n u t m x l' o' C : ℝ}

/-- After `z` blocks: `l` is the sum of the weights, `o` that of the products. The counts are the longest ways through the sums, 20 for `l`, and eight products and one rescale for `o`. -/
structure Acc (z M W N U l o : ℝ) : Prop where
  weight : 0 ≤ W
  mass : 0 ≤ U ∧ U ≤ W*M
  nonneg : 0 ≤ l
  sum : |l-W| ≤ 22*z/2^24*W + z/2^78
  size : |o| ≤ (1 + 1/2^8 + 2*z/2^24)*U + 65*z/2^24*M + z/2^149
  output : |o-N| ≤ (1/2^8 + 90*z/2^24)*U + (8/2^24 + 128/2^134)*z*M + z/2^140

theorem Acc.zero (hz : 0 ≤ z) (hm : 0 ≤ M) : Acc z M 0 0 0 0 0 := by
  constructor <;> try simp only [mul_zero,sub_self,abs_zero,zero_add]
  all_goals
    first | positivity | exact ⟨le_rfl,by simp⟩

private theorem sum_step (h : Acc z M W N U l o) (hz : 0 ≤ z) (hu : z+1 ≤ 8192)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hw : 0 ≤ w)
    (hl : |l'-(a*l+w)| ≤ 21/2^24*(a*l+w) + 1/2^80) :
    |l'-(a*W+w)| ≤ 22*(z+1)/2^24*(a*W+w) + (z+1)/2^78 := by
  have h₀ := mul_le_mul_of_nonneg_left h.sum ha
  have h₁ : |a*l-a*W| ≤ 22*z/2^24*(a*W) + z/2^78 := by
    rw [← mul_sub,abs_mul,abs_of_nonneg ha]
    linarith only [h₀,mul_le_of_le_one_left hz ha']
  have hw' := mul_nonneg ha h.weight
  have h₂ := mul_le_mul_of_nonneg_right hu hw'
  have h₃ := mul_nonneg hz hw
  have h₄ := abs_sub_le l' (a*l+w) (a*W+w)
  rw [add_sub_add_right_eq_sub] at h₄
  linarith only [h₁,h₂,h₃,h₄,hl,(abs_le.mp h₁).2,hu,hw,hw']

/-- The rescale is rounded before the block is added. -/
private theorem rescaled (h : Acc z M W N U l o) (hz : 0 ≤ z) (hu : z+1 ≤ 8192)
    (hM : 0 ≤ M) (ha : 0 ≤ a) (ha' : a ≤ 1) (hu' : 0 ≤ u)
    (hx : x ≤ (1+1/2^8)*u + 64/2^24*M)
    (hc : |C-a*o| ≤ |a*o|/2^24 + 1/2^150 + 1/2^90*M) :
    |C|+x ≤ (1+1/2^8+2*(z+1)/2^24)*(a*U+u) + 65*(z+1)/2^24*M + (z+1)/2^149 ∧
    |a*o| ≤ 1.005*(a*U) + 65/2^24*8192*M + 8192/2^149 := by
  have h₀ : |a*o| ≤ (1+1/2^8+2*z/2^24)*(a*U) + 65*z/2^24*M + z/2^149 := by
    rw [abs_mul,abs_of_nonneg ha]
    linarith only [mul_le_mul_of_nonneg_left h.size ha,mul_le_of_le_one_left hz ha',
      mul_le_of_le_one_left (mul_nonneg hz hM) ha']
  have hv := mul_nonneg ha h.mass.1
  have h₁ : |a*o| ≤ 1.005*(a*U) + 65/2^24*8192*M + 8192/2^149 := by
    linarith only [h₀,hv,hu,hM,mul_le_mul_of_nonneg_right hu hv,mul_le_mul_of_nonneg_right hu hM]
  refine ⟨?_,h₁⟩
  linarith only [h₀,h₁,hv,hM,hu',mul_nonneg hz hu',hc,abs_sub_abs_le_abs_sub C (a*o),hx]

private theorem output_step (h : Acc z M W N U l o) (hz : 0 ≤ z)
    (hM : 0 ≤ M) (ha : 0 ≤ a) (ha' : a ≤ 1) (hu : 0 ≤ u)
    (hn : |m-n| ≤ 1/2^8*u + 128*(1/2^134)*M)
    (hc : |C-a*o| ≤ |a*o|/2^24 + 1/2^150 + 1/2^90*M)
    (hp : |o'-(C+m)| ≤ 80/2^24*(|C|+x) + 8/2^25*M)
    (hs : |C|+x ≤ 1.005*(a*U+u) + 65/2^24*8192*M + 8192/2^149)
    (ho : |a*o| ≤ 1.005*(a*U) + 65/2^24*8192*M + 8192/2^149) :
    |o'-(a*N+n)| ≤ (1/2^8+90*(z+1)/2^24)*(a*U+u) + (8/2^24 + 128/2^134)*(z+1)*M + (z+1)/2^140 := by
  have h₀ : |a*o-a*N| ≤ (1/2^8+90*z/2^24)*(a*U) + (8/2^24 + 128/2^134)*z*M + z/2^140 := by
    rw [← mul_sub,abs_mul,abs_of_nonneg ha]
    linarith only [mul_le_mul_of_nonneg_left h.output ha,mul_le_of_le_one_left hz ha',
      mul_le_of_le_one_left (mul_nonneg hz hM) ha']
  have h₁ : |o'-(a*N+n)| ≤ |o'-(C+m)| + |C-a*o| + |a*o-a*N| + |m-n| := by
    rw [show o'-(a*N+n) = (o'-(C+m))+(C-a*o)+(a*o-a*N)+(m-n) by ring]
    exact le_trans (abs_add_le _ _) (by
      gcongr
      exact le_trans (abs_add_le _ _) (add_le_add_left (abs_add_le _ _) _))
  linarith only [h₀,h₁,mul_nonneg ha h.mass.1,hu,mul_nonneg hz hu,hM,hn,hc,hp,hs,ho]

theorem Acc.step (h : Acc z M W N U l o) (hz : 0 ≤ z) (hu : z+1 ≤ 8192)
    (hM : 0 ≤ M) (ha : 0 ≤ a) (ha' : a ≤ 1) (hw : 0 ≤ w) (hv : 0 ≤ u ∧ u ≤ w*M)
    (hx : x ≤ (1+1/2^8)*u + 64/2^24*M)
    (hn : |m-n| ≤ 1/2^8*u + 128*(1/2^134)*M)
    (hl' : 0 ≤ l') (hl : |l'-(a*l+w)| ≤ 21/2^24*(a*l+w) + 1/2^80)
    (hc : |C-a*o| ≤ |a*o|/2^24 + 1/2^150 + 1/2^90*M) (hm : |o'| ≤ |C|+x)
    (hp : |o'-(C+m)| ≤ 80/2^24*(|C|+x) + 8/2^25*M) :
    Acc (z+1) M (a*W+w) (a*N+n) (a*U+u) l' o' := by
  have hw' := add_nonneg (mul_nonneg ha h.weight) hw
  have hv' := add_nonneg (mul_nonneg ha h.mass.1) hv.1
  obtain ⟨hs,ho⟩ := rescaled h hz hu hM ha ha' hv.1 hx hc
  refine ⟨hw',⟨hv',?_⟩,hl',sum_step h hz hu ha ha' hw hl,hm.trans hs,
    output_step h hz hM ha ha' hv.1 hn hc hp ?_ ho⟩
  · linarith only [hv.2,mul_le_mul_of_nonneg_left h.mass.2 ha]
  · linarith only [hs,hv',hu,mul_le_mul_of_nonneg_right hu hv',mul_le_mul_of_nonneg_right hu hM]
end

/-! ## Block by block -/

/-- What the words give (`CloseWords`). -/
inductive Steps (n : Nat) (s v : Nat → ℝ) (κ M : ℝ) : Nat → Nat → ℝ → ℝ → ℝ → Prop
  /-- No key is kept so far, so any exponent does for the next move. -/
  | empty {z b : Nat} (hn : n ≤ b) (r : ℝ) : Steps n s v κ M z b r 0 0
  | step {z b : Nat} {r l o r' l' o' a C : ℝ} {P p : Nat → ℝ}
      (prev : Steps n s v κ M z (b+128) r l o)
      (move : Move (r'-r) a) (prob : Probabilities n b s r' κ P p)
      (nonneg : 0 ≤ l')
      (sum : |l'-(a*l+∑ k ∈ range 128, P k)| ≤ 21/2^24*(a*l+∑ k ∈ range 128, P k) + 1/2^80)
      (rescale : |C-a*o| ≤ |a*o|/2^24 + 1/2^150 + 1/2^90*M)
      (size : |o'| ≤ |C|+∑ k ∈ range 128, p k*|v (b+k)|)
      (pv : |o'-(C+∑ k ∈ range 128, p k*v (b+k))| ≤ 80/2^24*(|C|+∑ k ∈ range 128, p k*|v (b+k)|) + 8/2^25*M) :
      Steps n s v κ M (z+1) b r' l' o'

variable {z n b : Nat} {s v P p : Nat → ℝ} {r r' κ M W N U a l o : ℝ}

/-- Error at the final reference after a further advance D with
rescale product ρ. The additive tail is charged once per input. -/
def Compared (n : Nat) (s v : Nat → ℝ) (κ M : ℝ) (z b : Nat) (r W N U : ℝ) : Prop :=
  ∀ {D ρ}, Transport D ρ →
    let Z := ∑ k ∈ range (128*z), mass n s (r+D) (b+k)
    let X := ∑ k ∈ range (128*z), mass n s (r+D) (b+k)*|v (b+k)|
    let ε := 0.000106+0.0000035*κ
    |ρ*W - Z| ≤ ε*Z + (128*z:ℝ)/2^50 ∧
    |ρ*N - ∑ k ∈ range (128*z), mass n s (r+D) (b+k)*v (b+k)| ≤ ε*X + (128*z:ℝ)/2^50*M ∧
    |ρ*U - X| ≤ ε*X + (128*z:ℝ)/2^50*M

private theorem Compared.step (h : Compared n s v κ M z (b+128) r W N U)
    (hk : 0 ≤ κ) (hu : κ ≤ 2^10) (hm : 0 ≤ M) (hv : ∀ j < n, |v j| ≤ M)
    (g : Move (r'-r) a) (hp : Probabilities n b s r' κ P p) :
    Compared n s v κ M (z+1) b r' (a*W+∑ k ∈ range 128, P k)
      (a*N+∑ k ∈ range 128, P k*v (b+k)) (a*U+∑ k ∈ range 128, P k*|v (b+k)|) := by
  intro D ρ ht
  obtain ⟨hW,hN,hU⟩ := h (ht.prepend g)
  rw [show r+(r'-r+D) = r'+D by ring] at hW hN hU
  have hP := hp.compare hk hu ht (v := fun _ => 1) zero_le_one (by simp)
  have hV := hp.compare hk hu ht hm hv
  have hX := hp.compare hk hu ht hm (v := fun j => |v j|) (by simpa only [abs_abs] using hv)
  simp only [abs_one,mul_one] at hP
  simp only [abs_abs] at hX
  dsimp only
  rw [show 128*(z+1) = 128+128*z by omega]
  simp only [Finset.sum_range_add,← Nat.add_assoc,Nat.cast_add,Nat.cast_one]
  refine ⟨?_,?_,?_⟩
  · rw [abs_le] at hW hP ⊢
    constructor <;> linarith only [hW.1,hW.2,hP.1,hP.2]
  · rw [abs_le] at hN hV ⊢
    constructor <;> linarith only [hN.1,hN.2,hV.1,hV.2]
  · rw [abs_le] at hU hX ⊢
    constructor <;> linarith only [hU.1,hU.2,hX.1,hX.2]

theorem Steps.invariant (h : Steps n s v κ M z b r l o) (hz : z ≤ 8192)
    (hk : 0 ≤ κ) (hu : κ ≤ 2^10) (hm : 0 ≤ M) (hv : ∀ j < n, |v j| ≤ M) :
    ∃ W N U, Acc z M W N U l o ∧ W ≤ 257*128*z ∧ Compared n s v κ M z b r W N U := by
  induction h with
  | @empty z b hn r =>
    refine ⟨0,0,0,Acc.zero (Nat.cast_nonneg _) hm,by positivity,?_⟩
    intro D ρ _
    have hzero (k : Nat) : mass n s (r+D) (b+k) = 0 := ite_eq_right (by omega)
    simp only [hzero,mul_zero,zero_mul,Finset.sum_const_zero,sub_self,abs_zero,zero_add]
    exact ⟨by positivity,by positivity,by positivity⟩
  | @step z b r l o r' l' o' a C P p _ g hp hl' hl hc hs hq ih =>
    obtain ⟨W,N,U,hh,hw,h⟩ := ih (by omega)
    obtain ⟨hp₀,hp₁⟩ := hp.total
    obtain ⟨hv₀,hx⟩ := hp.magnitude hm hv
    rw [Nat.cast_add,Nat.cast_one]
    have hz' : (z:ℝ)+1 ≤ 8192 := by exact_mod_cast hz
    refine ⟨_,_,_,hh.step (Nat.cast_nonneg _) hz' hm g.nonneg g.le hp₀ hv₀ hx
      (hp.weighted_rounding hm hv) hl' hl hc hs hq,?_,h.step hk hu hm hv g hp⟩
    linarith only [hw,hp₁,mul_le_of_le_one_left hh.weight g.le]

/-- Sufficient range to apply all single-precision operations of the
next block, including the PV accumulator rescale. -/
theorem Steps.bounds (h : Steps n s v κ M z b r l o) (hz : z ≤ 8192)
    (hk : 0 ≤ κ) (hu : κ ≤ 2^10) (hm : 0 ≤ M) (hm' : M ≤ 2^15)
    (hv : ∀ j < n, |v j| ≤ M) :
    0 ≤ l ∧ l ≤ 2^29 ∧ |o| ≤ 2^45 := by
  obtain ⟨W,N,U,hh,hw,-⟩ := h.invariant hz hk hu hm hv
  have hz' : (z:ℝ) ≤ 8192 := by exact_mod_cast hz
  have hw' : W ≤ 257*2^20 := by linarith only [hz',hw]
  have hW := hh.weight
  refine ⟨hh.nonneg,?_,?_⟩
  · linarith only [(abs_le.mp hh.sum).2,hw',hz',mul_le_mul_of_nonneg_right hz' hW]
  · have hU := hh.mass.2.trans (mul_le_mul hw' hm' hm (by positivity))
    have hu := hh.mass.1
    refine hh.size.trans (le_trans ?_
      (by norm_num : (1+1/2^8+2*8192/2^24)*(257*2^20*(2:ℝ)^15) +
        65*8192/2^24*2^15 + 8192/2^149 ≤ 2^45))
    gcongr

theorem Steps.out_le (h : Steps n s v κ M z b r l o) (hz : z ≤ 8192)
    (hk : 0 ≤ κ) (hu : κ ≤ 2^10) (hm : 1/2^104 ≤ M) (hv : ∀ j < n, |v j| ≤ M) : |o| ≤ 2^30*M := by
  have hm' : 0 ≤ M := by linarith only [hm]
  obtain ⟨W,N,U,hh,hw,-⟩ := h.invariant hz hk hu hm' hv
  have hz' : (z:ℝ) ≤ 8192 := by exact_mod_cast hz
  have hU := hh.mass.2.trans (mul_le_mul_of_nonneg_right (by linarith only [hz',hw] : W ≤ 257*2^20) hm')
  linarith only [hh.size,hU,hh.mass.1,hz',hm,mul_le_mul_of_nonneg_right hz' hh.mass.1,mul_le_mul_of_nonneg_right hz' hm']
end Lachesis.FA4Causal.Near
