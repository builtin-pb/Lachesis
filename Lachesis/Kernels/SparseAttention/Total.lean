import Kernels.SparseAttention.Online
import Proofs.Kit.Value.Round.Compare

/-!
# The online denominator

Charge each rounded addition against the exact mass it has seen.
An absolute remainder carries possible subnormal errors even while the
mass is zero. The two warps rescale separately until the last addition.
-/

namespace Lachesis.SparseAttention
open Lachesis.Float (f32)
open Finset (range)

local notation "v[" x "]" => value f32 x

private theorem sum_error {x y X Y E R S : ℝ} {w : Nat}
    (h₀ : 0 ≤ X+Y) (hm : X+Y ≤ 2^20) (hE : E ≤ 0.02) (hr : R+S ≤ 1)
    (hx : |x-X| ≤ E*X + R) (hy : |y-Y| ≤ E*Y + S)
    (round : |x+y| ≤ 2^120 → (f32.ex false w).fin = true ∧
      |v[w]-(x+y)| ≤ max (|x+y|/2^24) (1/2^150)) :
    (f32.ex false w).fin = true ∧
      |v[w]-(X+Y)| ≤ (E+1/2^23)*(X+Y) + (1+1/2^24)*(R+S) + 1/2^150 := by
  have he : |x+y-(X+Y)| ≤ E*(X+Y) + (R+S) := by
    rw [add_sub_add_comm]
    refine (abs_add_le ..).trans ?_
    linarith only [hx, hy]
  have hd := abs_sub_abs_le_abs_sub (x+y) (X+Y)
  rw [abs_of_nonneg h₀] at hd
  have h := mul_le_mul_of_nonneg_right hE h₀
  obtain ⟨hf, hw⟩ := round (by linarith only [hd, he, h, hm, hr])
  refine ⟨hf, (abs_sub_le _ (x+y) _).trans ?_⟩
  have hg := hw.trans (max_le_add_of_nonneg (by positivity) (by positivity))
  linarith only [hg, hd, he, h, h₀]

private theorem strand {p : Nat → Nat} {Z : Nat → ℝ} {E : ℝ} {w : Nat}
    (h : Fold .add 0 p w) (hE : E ≤ 0.011)
    (hp : ∀ i < 16, 0 ≤ Z i ∧ Z i ≤ 100 ∧ (f32.ex false (p i)).fin = true ∧
      |v[p i] - Z i| ≤ E * Z i + 1/2^145) :
    let M := ∑ i ∈ range 16, Z i
    0 ≤ M ∧ M ≤ 1600 ∧ (f32.ex false w).fin = true ∧
      |v[w]-M| ≤ (E+16/2^23)*M + 16/2^143 := by
  obtain ⟨r, h₀, rfl, hr⟩ := h
  let M := fun j => ∑ i ∈ range j, Z i
  have go (j : Nat) (hj : j ≤ 16) :
      0 ≤ M j ∧ M j ≤ 100*j ∧ (f32.ex false (r j)).fin = true ∧
      |v[r j]-M j| ≤ (E+(j:ℝ)/2^23)*M j + (j:ℝ)/2^143 := by
    induction j with
    | zero =>
      rw [h₀]
      have hf : (f32.ex false 0).fin = true := rfl
      simp [M, hf, show v[0] = 0 from Float.f32_zero]
    | succ j ih =>
      have hj' : (j : ℝ) ≤ 16 := by exact_mod_cast (by omega : j ≤ 16)
      obtain ⟨ha, hb, fx, hx⟩ := ih (by omega)
      obtain ⟨hc, hd, fy, hy⟩ := hp j (by omega)
      have he : |v[p j] - Z j| ≤ (E+(j:ℝ)/2^23)*Z j + 1/2^145 := by
        linarith only [hy, mul_nonneg (Nat.cast_nonneg (α := ℝ) j) hc]
      obtain ⟨hf, hw⟩ := sum_error (w := r (j+1)) (add_nonneg ha hc)
        (by linarith only [hb, hd, hj']) (by linarith only [hE, hj'])
        (by linarith only [hj']) hx he (fun bound => by
          obtain ⟨ff, hh, -⟩ := Float.f32_add (hr j (by omega)) fx fy bound
          exact ⟨ff, hh⟩)
      rw [show M (j+1) = M j + Z j from Finset.sum_range_succ Z j, Nat.cast_succ]
      exact ⟨add_nonneg ha hc, by linarith only [hb, hd], hf, by linarith only [hw, hj']⟩
  simpa only [Nat.cast_ofNat, show (100 : ℝ)*16 = 1600 by norm_num] using go 16 le_rfl

private theorem pair_sum (Z : Nat → ℝ) (n : Nat) :
    (∑ i ∈ range n, Z (2*i)) + (∑ i ∈ range n, Z (2*i+1)) =
      ∑ i ∈ range (2*n), Z i := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Nat.mul_succ,
      show 2*n+2 = (2*n+1)+1 from rfl, Finset.sum_range_succ, Finset.sum_range_succ, ← ih]
    ring

private theorem Total.strands {p : Nat → Nat} {Z : Nat → ℝ} {T : ℝ} {old f w : Nat}
    (h : Total p old f w) (hT : T ≤ 1024)
    (hp : ∀ i < 32, 0 ≤ Z i ∧ Z i ≤ 100 ∧ (f32.ex false (p i)).fin = true ∧
      |v[p i] - Z i| ≤ (0.000010*T + 0.0000015)*Z i + 1/2^145) :
    let M := ∑ i ∈ range 32, Z i
    0 ≤ M ∧ M ≤ 3200 ∧ ∃ c, G .fma [old,f,c] w ∧ (f32.ex false c).fin = true ∧
      |v[c]-M| ≤ (0.000010*T + 0.000005)*M + 1/2^130 := by
  obtain ⟨a,b,c,ha,hb,hc,hf⟩ := h
  have he : 0.000010*T + 0.0000015 ≤ 0.011 := by linarith only [hT]
  obtain ⟨xa,ya,fa,ea⟩ := strand (Z := fun i => Z (2*i)) ha he (fun i hi => hp _ (by omega))
  obtain ⟨xb,yb,fb,eb⟩ := strand (Z := fun i => Z (2*i+1)) hb he (fun i hi => hp _ (by omega))
  have hm := add_nonneg xa xb
  obtain ⟨fc,ec⟩ := sum_error (w := c) hm (by linarith only [ya, yb])
    (by linarith only [he]) (by norm_num) ea eb (fun bound => by
      obtain ⟨ff,hh,-⟩ := Float.f32_add hc fa fb bound
      exact ⟨ff,hh⟩)
  dsimp only
  rw [show 32 = 2*16 from rfl, ← pair_sum]
  exact ⟨hm, by linarith only [ya, yb], c, hf, fc, by linarith only [ec, hm]⟩

private theorem rescale_error {x f X α E ρ R : ℝ}
    (hX : 0 ≤ X) (hm : X ≤ 2^20) (ha : 0 ≤ α)
    (h₀ : 0 ≤ E) (hE : E ≤ 0.02) (hr : 0 ≤ R)
    (hx : |x-X| ≤ E*X + R) (hf : |f| ≤ 1.001)
    (he : X ≠ 0 → |f-α| ≤ ρ*α + 1/2^145) :
    |x*f-X*α| ≤ (E + 1.02*ρ)*(X*α) + (1.001*R + 1/2^120) := by
  have hd : X*|f-α| ≤ ρ*(X*α) + 1/2^125 := by
    by_cases hz : X = 0
    · rw [hz]; norm_num
    linarith only [mul_le_mul_of_nonneg_left (he hz) hX, hm]
  have hb : X*|f| ≤ X*α + X*|f-α| := by
    have h := abs_sub_abs_le_abs_sub f α
    rw [abs_of_nonneg ha] at h
    linarith only [mul_le_mul_of_nonneg_left h hX]
  refine (abs_sub_le _ (X*f) _).trans ?_
  rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hX]
  linarith only [mul_le_mul_of_nonneg_right hx (abs_nonneg f),
    mul_le_mul_of_nonneg_left hf hr, mul_le_mul_of_nonneg_left hb h₀,
    mul_le_mul_of_nonneg_right hE (mul_nonneg hX (abs_nonneg (f-α))), hd]

private noncomputable def budget (t T : ℝ) :=
  0.000010*T + 0.000005 + t*(0.0000002*T + 0.000002)

private theorem budget_bound {t T : ℝ} (ht : t ≤ 32) (h₀ : 0 ≤ T) (hT : T ≤ 1024) :
    budget t T ≤ 0.017 := by
  unfold budget
  linarith only [hT, mul_le_mul_of_nonneg_right ht
    (by positivity : 0 ≤ 0.0000002*T + 0.000002)]

private theorem update_error {t T X α Y : ℝ} {x f y w : Nat}
    (h₀ : 0 ≤ t) (ht : t ≤ 32) (h₁ : 0 ≤ T) (hT : T ≤ 1024)
    (hX : 0 ≤ X) (hm : X ≤ t*3200) (ha : 0 ≤ α) (hb : α ≤ 1)
    (hY : 0 ≤ Y) (hn : Y ≤ 3200)
    (fx : (f32.ex false x).fin = true) (hx : |v[x]-X| ≤ budget t T*X + t/2^110)
    (ff : (f32.ex false f).fin = true) (hf : |v[f]| ≤ 1.001)
    (he : X ≠ 0 → |v[f]-α| ≤ (0.0000001*T + 0.000001)*α + 1/2^145)
    (hg : G .fma [x,f,y] w) (fy : (f32.ex false y).fin = true)
    (hy : |v[y]-Y| ≤ (0.000010*T + 0.000005)*Y + 1/2^130) :
    0 ≤ X*α+Y ∧ X*α+Y ≤ (t+1)*3200 ∧ (f32.ex false w).fin = true ∧
    |v[w]-(X*α+Y)| ≤ budget (t+1) T*(X*α+Y) + (t+1)/2^110 := by
  have hl := add_nonneg (mul_nonneg hX ha) hY
  have hu : X*α+Y ≤ (t+1)*3200 := by
    linarith only [hm, hn, mul_le_mul_of_nonneg_left hb hX]
  have hE := budget_bound ht h₁ hT
  have hp := rescale_error hX (by linarith only [hm, ht]) ha
    (by unfold budget; positivity) (by linarith only [hE]) (by positivity) hx hf he
  have hi : |v[y]-Y| ≤ (budget t T + 1.02*(0.0000001*T + 0.000001))*Y + 1/2^130 := by
    refine hy.trans (add_le_add ?_ le_rfl)
    apply mul_le_mul_of_nonneg_right _ hY
    unfold budget
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  obtain ⟨fw, hw⟩ := sum_error (w := w) hl (by linarith only [hu,ht])
    (by linarith only [hE, hT]) (by linarith only [ht]) hp hi
    (fun bound => Float.f32_fma hg fx ff fy bound)
  refine ⟨hl, hu, fw, ?_⟩
  unfold budget at hw ⊢
  linarith only [hw, ht, hl, mul_nonneg h₁ hl]

private theorem warp_order {b : Nat} (hb : b < 2) (X : Nat → ℝ) :
    X b + X (1-b) = X 0 + X 1 := by
  rcases (by omega : b = 0 ∨ b = 1) with rfl|rfl
  · rfl
  · exact add_comm _ _

variable {w : Row} {n h : Nat} {T : ℝ} {z : Nat → Nat → ℝ} {shift : Nat → ℝ}

private theorem Online.totals (o : Online w n h T z shift)
    (ht : ∀ t < n, ∀ b < 2, let x := w.lane t b h
      Total x.power (if t = 0 then 0 else (w.lane (t-1) b h).total) x.factor x.total)
    (t : Nat) (hn : t ≤ n) :
    ∃ X : Nat → ℝ, X 0 + X 1 = running z t * shift (t-1) ∧
      ∀ b < 2, let x := if t = 0 then 0 else (w.lane (t-1) b h).total
      0 ≤ X b ∧ X b ≤ t*3200 ∧ (f32.ex false x).fin = true ∧
        |v[x]-X b| ≤ budget t T*X b + (t:ℝ)/2^110 := by
  induction t with
  | zero =>
    have hf : (f32.ex false 0).fin = true := rfl
    exact ⟨fun _ => 0, by simp [running], fun _ _ => by
      simp [hf, show v[0] = 0 from Float.f32_zero]⟩
  | succ t ih =>
    obtain ⟨X, hs, hX⟩ := ih (by omega)
    have hi : t < n := hn
    have hu : (t : ℝ) ≤ 32 := by exact_mod_cast (Nat.le_of_lt (hi.trans_le o.tiles.2))
    have hp := o.positive (t-1) (by omega)
    let α := shift t / shift (t-1)
    have ha : 0 ≤ α := (div_pos (o.positive t hi) hp).le
    have hb : α ≤ 1 := by
      apply (div_le_one hp).mpr
      by_cases h₀ : t = 0
      · simp [h₀]
      exact ((o.factor t hi 0 (by decide)).2.2.2 (Nat.pos_of_ne_zero h₀)).1
    let Y := fun b => ∑ i ∈ range 32, z t (32*b+i)*shift t
    refine ⟨fun b => X b * α + Y b, ?_, ?_⟩
    · have move : running z t * shift (t-1) * α = running z t * shift t := by
        unfold α
        field_simp
      have pair : Y 0 + Y 1 = (∑ i ∈ range 64, z t i)*shift t := by
        rw [show 64 = 32+32 from rfl, Finset.sum_range_add, add_mul, Finset.sum_mul, Finset.sum_mul]
        simp only [Y, Nat.mul_zero, Nat.mul_one, Nat.zero_add]
      change X 0 * α + Y 0 + (X 1 * α + Y 1) = running z (t+1) * shift t
      rw [add_add_add_comm, ← add_mul, hs, move, pair]
      unfold running
      rw [Finset.sum_range_succ _ t, add_mul]
    intro b hlt
    obtain ⟨hl, hm, fx, ex⟩ := hX b hlt
    obtain ⟨ff, hf, _, hfactor⟩ := o.factor t hi b hlt
    have he : X b ≠ 0 → |v[(w.lane t b h).factor]-α| ≤
        (0.0000001*T + 0.000001)*α + 1/2^145 := by
      intro hne
      have hrun : running z t ≠ 0 := by
        intro hz
        have hr := (warp_order hlt X).trans hs
        rw [hz, zero_mul] at hr
        exact hne (by linarith only [hr, hl, (hX (1-b) (by omega)).1])
      have h₀ : 0 < t := Nat.pos_of_ne_zero fun hz => hrun (by simp [hz, running])
      exact (hfactor h₀).2 hrun
    obtain ⟨hY, hmax, y, hg, fy, ey⟩ :=
      Total.strands (Z := fun i => z t (32*b+i)*shift t) (ht t hi b hlt) o.size.2 (by
        intro i hj
        have hk : 32*b+i < 64 := by omega
        obtain ⟨hz, hz'⟩ := o.weight t hi _ hk
        have hw := o.power t hi _ hk
        rw [show (32*b+i)/32 = b by omega, show (32*b+i)%32 = i by omega] at hw
        exact ⟨mul_nonneg hz (o.positive t hi).le, hz', hw.1, hw.2.2⟩)
    have step := update_error (Nat.cast_nonneg _) hu o.size.1 o.size.2
      hl hm ha hb hY hmax fx ex ff hf he hg fy ey
    simpa only [Nat.cast_succ, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, Y] using step

/-- At the last addition the true shifted mass is at least 0.95.
Absorb the accumulated absolute errors of both warps into a relative one. -/
theorem Online.denominator (o : Online w n h T z shift)
    (ht : ∀ t < n, ∀ b < 2, let x := w.lane t b h
      Total x.power (if t = 0 then 0 else (w.lane (t-1) b h).total) x.factor x.total)
    (hle : ∀ b < 2, (w.lane (n-1) b h).top ≠ negInf)
    (ha : ∀ b < 2, G .add [(w.lane (n-1) b h).sum, (w.lane (n-1) (1-b) h).sum]
      (w.denominator b h)) :
    ∀ b < 2, let u := w.denominator b h
      let Z := running z n * shift (n-1)
      (f32.ex false u).fin = true ∧ 1/2 ≤ v[u] ∧ v[u] ≤ 2^20 ∧
        |v[u]-Z| ≤ (T/40000 + 1/8192)*Z := by
  obtain ⟨X, hs, hX⟩ := o.totals ht n le_rfl
  have hn : (n : ℝ) ≤ 32 := by exact_mod_cast o.tiles.2
  have hn₀ : n ≠ 0 := by have := o.tiles.1; omega
  have hE := budget_bound hn o.size.1 o.size.2
  intro b hb u Z
  have hother : 1-b < 2 := by omega
  have hxy : X b + X (1-b) = Z := (warp_order hb X).trans hs
  have low := hX b hb
  have high := hX (1-b) hother
  have hg := ha b hb
  simp only [hn₀, ↓reduceIte] at low high
  simp only [Lane.sum, hle b hb, hle _ hother, ↓reduceIte] at hg
  obtain ⟨hl, hm, fx, ex⟩ := low
  obtain ⟨hr, hk, fy, ey⟩ := high
  obtain ⟨fu, eu⟩ := sum_error (w := u) (add_nonneg hl hr)
    (by linarith only [hm, hk, hn]) (by linarith only [hE]) (by linarith only [hn]) ex ey
    (fun bound => by
      obtain ⟨ff, hh, -⟩ := Float.f32_add hg fx fy bound
      exact ⟨ff, hh⟩)
  rw [hxy] at eu
  have hZ : 0.95 ≤ Z := o.base
  have hz : 0 ≤ Z := by linarith only [hZ]
  have hu : Z ≤ 204800 := by linarith only [hxy, hm, hk, hn]
  have he : |v[u]-Z| ≤ 0.018*Z := by
    linarith only [eu, mul_le_mul_of_nonneg_right hE hz, hn, hZ]
  refine ⟨fu, by linarith only [(abs_le.mp he).1, hZ],
    by linarith only [(abs_le.mp he).2, hu], ?_⟩
  have hb' : budget n T ≤ T/40000 + 0.00007 := by
    have ht₀ := o.size.1
    unfold budget
    linarith only [ht₀, mul_le_mul_of_nonneg_right hn
      (by positivity : 0 ≤ 0.0000002*T + 0.000002)]
  linarith only [eu, mul_le_mul_of_nonneg_right hb' hz, hn, hZ]

end Lachesis.SparseAttention
