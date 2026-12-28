import Kernels.MegaMhc.ScaleGain
import Kernels.MegaMhc.ScaleNear

/-! # Accuracy: the sixteen weights against the exact iteration

With epsilon and the logits in the range of `Accurate`, every number of the scaling is a positive normal one, so each instruction is off by a factor (`near_seed`, `near_line`). A line's four divisors are the same word, since the exchanges only swap the operands of the same sums (`same_total`). So each division is one of `Close.divide`, and after `n` passes the weights and their sums are as near the exact ones as `radius` says (`Pass`). `gain_of` and `accurate_of` are the two claims about `Sinkhorn`. -/

namespace Lachesis.MegaMhc.Scaling
open Lachesis.Float Lachesis.MegaMoeEightGpus.Near

set_option maxRecDepth 4096
local notation "V" => mag f32

/-! ## The seed -/

theorem near_seed {eps : ℕ} {x y : ℕ → ℕ} (h : FirstRow eps x y) (hf : (f32.ex false eps).fin = true) (e1 : 1 / 2^21 ≤ value eps) (e2 : value eps ≤ 1 / 2^18)
    (hx : ∀ i < 4, (f32.ex false (x i)).fin = true) {D : ℝ} (hD : D ≤ 65) (hs : ∀ i < 4, ∀ j < 4, |value (x i) - value (x j)| ≤ D) :
    ∀ i < 4, y i < top ∧ 1 / 2^22 ≤ V (y i) ∧ V (y i) ≤ 1.01 ∧
      Off ((1.1 + 0.3 * D) / 10^6) (V (y i)) (Real.exp (value (x i)) / (∑ k ∈ Finset.range 4, Real.exp (value (x k))) + value eps) := by
  obtain ⟨P, low, ⟨m, m1, m2, m3⟩, e, r, he, hr⟩ := (first_row h).resolve_left fun h => h.2 hx
  have D0 : 0 ≤ D := (abs_nonneg _).trans (hs m m1 m m1)
  have hX : ∀ i < 4, value (x i) - P ≤ 0 ∧ -D ≤ value (x i) - P := fun i hi => by
    have a := abs_le.1 (hs i hi m m1)
    rw [m3] at a
    refine ⟨?_, a.1⟩
    rcases low i hi with h | h
    · linarith [h.2]
    · have := hx i hi; rw [h] at this; cases this
  set η := (0.3595 + 0.1335 * D) / 10^6 with hη
  have ee : ∀ i < 4, Off η (value (e i)) (Real.exp (value (x i) - P)) := fun i hi => by
    obtain ⟨X1, X2⟩ := hX i hi
    obtain ⟨W, w1, w2⟩ := (he i hi).2.2.2.2 (hx i hi) (by linarith)
    have lo : 5.8 / 10^29 ≤ Real.exp W := by
      refine le_trans ?_ ((exp_low 65).trans (Real.exp_le_exp.2 ?_))
      · norm_num
      · have := abs_le.1 w1; norm_num at *; linarith
    have a : Off (0.359 / 10^6) (value (e i)) (Real.exp W) := by
      refine .of_abs (δ := 0.3581 / 10^6) (Real.exp_pos _).le (w2.trans ?_) (by norm_num) (by norm_num) (by norm_num)
      norm_num at *; linarith
    have b : Off (0.1335 / 10^6 * D + 1 / 2^140) (Real.exp W) (Real.exp (value (x i) - P)) :=
      off_exp (w1.trans (by norm_num at *; linarith))
    exact (a.trans b).mono (Real.exp_pos _).le (by rw [hη]; norm_num at *; linarith)
  have ss := Off.sum ee
  have A0 : 0 < ∑ i ∈ Finset.range 4, Real.exp (value (x i) - P) := Finset.sum_pos (fun _ _ => Real.exp_pos _) ⟨0, by simp⟩
  have S0 := ss.pos A0
  intro i hi
  obtain ⟨r1, r2, r3⟩ := hr i hi
  have share : Real.exp (value (x i)) / (∑ k ∈ Finset.range 4, Real.exp (value (x k))) = Real.exp (value (x i) - P) / ∑ k ∈ Finset.range 4, Real.exp (value (x k) - P) := by
    simp only [Real.exp_sub, ← Finset.sum_div]
    rw [div_div_div_cancel_right₀ (Real.exp_pos P).ne']
  rw [share]
  have w1 : Real.exp (value (x i) - P) / (∑ k ∈ Finset.range 4, Real.exp (value (x k) - P)) ≤ 1 :=
    (div_le_one A0).2 (Finset.single_le_sum (f := fun k => Real.exp (value (x k) - P)) (fun _ _ => (Real.exp_pos _).le) (Finset.mem_range.2 hi))
  have w0 : 0 < Real.exp (value (x i) - P) / (∑ k ∈ Finset.range 4, Real.exp (value (x k) - P)) := div_pos (Real.exp_pos _) A0
  have q : Off (2 * η + 0.3108 / 10^6) (value (e i) * value (r i)) (Real.exp (value (x i) - P) / ∑ k ∈ Finset.range 4, Real.exp (value (x k) - P)) := by
    have a : Off (0.3108 / 10^6) (value (r i) * ∑ i ∈ Finset.range 4, value (e i)) 1 :=
      .of_abs (δ := 0.31 / 10^6) zero_le_one (r2.trans (by norm_num)) (by norm_num) (by norm_num) (by norm_num)
    have b := ((ee i hi).div ss (Real.exp_pos _) A0).mul a w0 one_pos
    rw [mul_one, show value (e i) / (∑ i ∈ Finset.range 4, value (e i)) * (value (r i) * ∑ i ∈ Finset.range 4, value (e i)) = value (e i) * value (r i) by field_simp] at b
    rwa [← two_mul] at b
  generalize Real.exp (value (x i) - P) / (∑ k ∈ Finset.range 4, Real.exp (value (x k) - P)) = w at *
  have q0 := q.pos w0
  have η0 : 0 ≤ 2 * η + 0.3108 / 10^6 := by rw [hη]; positivity
  have eo : Off (2 * η + 0.3108 / 10^6) (value eps) (value eps) :=
    Off.mono (le_trans (by positivity) e1) (E := 0) (by constructor <;> simp) η0
  have qe := q.add eo
  obtain ⟨c1, c2, c3⟩ := fma_code r3 (he i hi).1 r1 hf (by linarith [show (0:ℝ) < 1/2^21 by positivity])
  have up : value (e i) * value (r i) + value eps ≤ 1.0001 := by
    have := abs_le.1 (qe.abs (δ := 0.00003) (by linarith [show (0:ℝ) < 1/2^21 by positivity]) η0 (by rw [hη]; norm_num at *; linarith) (by rw [hη]; norm_num at *; linarith))
    norm_num at *; linarith
  have Q1 : 1 / 2^21 ≤ value (e i) * value (r i) + value eps := by linarith
  generalize value (e i) * value (r i) + value eps = Q at *
  have hh := half_le (X := Q) le_rfl (by norm_num at *; linarith)
  have ht : y i ≠ top := fun h => by have := c2 h; norm_num at *; linarith
  have c3 := (c3 ht).trans hh
  have k := abs_le.1 c3
  have n0 : 0 ≤ w + value eps := add_nonneg w0.le (le_trans (by positivity) e1)
  refine ⟨lt_of_le_of_ne c1 ht, by norm_num at *; linarith, by norm_num at *; linarith, ?_⟩
  refine ((Off.of_abs (δ := 0.0597 / 10^6) (E := 0.06 / 10^6) (by linarith [show (0:ℝ) < 1/2^21 by positivity]) (c3.trans ?_) (by norm_num) (by norm_num) (by norm_num)).trans qe).mono n0 ?_
  · norm_num at *; linarith
  · rw [hη]; norm_num at *; linarith

/-! ## A line -/

/-- The word that two equal exact results round to is one. -/
theorem same_word {o : Arith} {xs xs' : List ℕ} {w w' : ℕ} (g : FP o xs w) (g' : FP o xs' w') {s : Bool} {n : ℕ} {q : ℤ}
    (h : o.eval .rn (xs.map (f32.ex false)) = .num s n 1 q) (h' : o.eval .rn (xs'.map (f32.ex false)) = .num s n 1 q) : w = w' := by
  obtain ⟨c, hc⟩ : ∃ c, f32.round .rn false false (.num s n 1 q) = some c := by
    unfold Fmt.round; dsimp only
    generalize (if n = 0 then 0 else f32.mag .rn s false n 1 q) = r
    split
    · exact ⟨_, rfl⟩
    · cases s <;> exact ⟨_, rfl⟩
  exact (flt_word (by rw [h]; exact hc) g).trans (flt_word (by rw [h']; exact hc) g').symm

theorem add_swap {a b w w' : ℕ} (g : FP .add [a,b] w) (g' : FP .add [b,a] w') (ha : a < top) (hb : b < top) : w = w' := by
  obtain ⟨u, m, k, e, -⟩ := add_num false false (sig f32.fracWidth a) (sig f32.fracWidth b) (last f32.exponentBias f32.fracWidth a) (last f32.exponentBias f32.fracWidth b)
  refine same_word g g' (s := u) (n := m) (q := k) ?_ ?_ <;> simp only [List.map_cons, List.map_nil, Arith.eval, ex_fin ha, ex_fin hb]
  · exact e
  · rw [← e]
    simp only [coded, Ex.add, min_comm (last f32.exponentBias f32.fracWidth b), Int.add_comm (Ex.over false (sig f32.fracWidth b) 1 _)]

/-- **A line's four totals are the same word.** -/
theorem same_total {a b : ℕ} (hm : Masks a b) {x t : ℕ → ℕ} (h : Butterfly 4 [a,b] .add x t) (hx : ∀ i < 4, x i < top) (hu : ∀ i < 4, V (x i) ≤ 1.01) :
    ∀ l < 4, t l = t 0 := by
  obtain ⟨u, h1, h2⟩ := fly h
  have fin : ∀ l < 4, u l < top := fun l hl => by
    have m1 := (hm.lt hl).1
    obtain ⟨p0, -, p2⟩ := add_code (h1 l hl) (hx _ hl).le (hx _ m1).le
    refine lt_of_le_of_ne p0 fun h => ?_
    have := p2 h; have a1 := hu _ hl; have a2 := hu _ m1
    have := half_le (X := V (x l) + V (x (l ^^^ a))) (K := 3) (by norm_num at *; linarith) (by norm_num)
    norm_num at *; linarith
  have ua : ∀ l < 4, ∀ m < 4, m = l ^^^ a → l = m ^^^ a → u l = u m := fun l hl m hm' e e' => by
    have g := h1 l hl; have g' := h1 m hm'
    rw [← e] at g; rw [← e'] at g'
    exact add_swap g g' (hx _ hl) (hx _ hm')
  have tb : ∀ l < 4, ∀ m < 4, m = l ^^^ b → l = m ^^^ b → t l = t m := fun l hl m hm' e e' => by
    have g := h2 l hl; have g' := h2 m hm'
    rw [← e] at g; rw [← e'] at g'
    exact add_swap g g' (fin _ hl) (fin _ hm')
  have ta : ∀ l < 4, ∀ m < 4, ∀ l' < 4, ∀ m' < 4, u l = u m → u m' = u l' → l' = l ^^^ b → m' = m ^^^ b → t l = t m := fun l hl m hm' l' hl' m' hm'' e1 e2 e3 e4 => by
    have g := h2 l hl; have g' := h2 m hm'
    rw [← e3, e1, ← e2] at g; rw [← e4] at g'
    obtain ⟨v, n, k, e, -⟩ := add_num false false (sig f32.fracWidth (u m)) (sig f32.fracWidth (u m')) (last f32.exponentBias f32.fracWidth (u m)) (last f32.exponentBias f32.fracWidth (u m'))
    refine same_word g g' (s := v) (n := n) (q := k) ?_ ?_ <;> (simp only [List.map_cons, List.map_nil, Arith.eval, ex_fin (fin _ hm'), ex_fin (fin _ hm'')]; exact e)
  rcases hm with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have a1 := ua 1 (by decide) 0 (by decide) rfl rfl
    have a2 := ua 2 (by decide) 3 (by decide) rfl rfl
    have b1 := ta 1 (by decide) 0 (by decide) 3 (by decide) 2 (by decide) a1 a2 rfl rfl
    have b2 := tb 2 (by decide) 0 (by decide) rfl rfl
    have b3 := tb 3 (by decide) 1 (by decide) rfl rfl
    intro l hl; interval_cases l <;> [rfl; exact b1; exact b2; exact b3.trans b1]
  · have a1 := ua 2 (by decide) 0 (by decide) rfl rfl
    have a2 := ua 1 (by decide) 3 (by decide) rfl rfl
    have b1 := ta 2 (by decide) 0 (by decide) 3 (by decide) 1 (by decide) a1 a2 rfl rfl
    have b2 := tb 1 (by decide) 0 (by decide) rfl rfl
    have b3 := tb 3 (by decide) 2 (by decide) rfl rfl
    intro l hl; interval_cases l <;> [rfl; exact b2; exact b1; exact b3.trans b1]

/-- **One division of a line of normal entries**, by one divisor. -/
theorem near_line {a b eps : ℕ} (hm : Masks a b) {x y : ℕ → ℕ} (h : Rescale eps [a,b] x y) (hf : (f32.ex false eps).fin = true)
    (e1 : 1 / 2^21 ≤ value eps) (e2 : value eps ≤ 1 / 2^18) (hx : ∀ i < 4, x i < top) (hn : ∀ i < 4, 1 / 2^123 ≤ V (x i)) (hu : ∀ i < 4, V (x i) ≤ 1.01) :
    ∃ D, Off (0.19 / 10^6) D (value eps + ∑ i ∈ Finset.range 4, V (x i)) ∧
      ∀ i < 4, y i < top ∧ V (x i) / 6 ≤ V (y i) ∧ V (y i) ≤ 1.01 ∧ Off (0.25 / 10^6) (V (y i)) (V (x i) / D) := by
  obtain ⟨t, h1, h2⟩ := h
  have st := same_total hm h1 hx hu
  have E0 : 0 < value eps := lt_of_lt_of_le (by positivity) e1
  have S4 : ∑ i ∈ Finset.range 4, V (x i) ≤ 4.04 := by
    have a1 := hu 0 (by decide); have a2 := hu 1 (by decide); have a3 := hu 2 (by decide); have a4 := hu 3 (by decide)
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    norm_num at *; linarith
  have xS : ∀ i < 4, V (x i) ≤ ∑ i ∈ Finset.range 4, V (x i) := fun i hi => Finset.single_le_sum (f := fun i => V (x i)) (fun _ _ => V_nonneg _) (Finset.mem_range.2 hi)
  have dv := fun l (hl : l < 4) (d : ℕ) (g : FP .add [eps, t l] d) => divisor hm h1 hx hl hf E0.le g rfl (.inl (le_trans (by norm_num) e1))
  generalize hS : ∑ i ∈ Finset.range 4, V (x i) = S at *
  have S0 : 0 < S := lt_of_lt_of_le (by positivity) ((hn 0 (by decide)).trans (xS 0 (by decide)))
  have T5 : value eps + S ≤ 4.05 := by norm_num at *; linarith
  have T0 : 0 < value eps + S := by linarith
  choose! d r k1 k2 k3 using h2
  have near : ∀ i < 4, d i < top ∧ |V (d i) - (value eps + S)| ≤ 0.179 / 10^6 * (value eps + S) := fun i hi => by
    obtain ⟨a1, a2, a3, -, a4⟩ := dv i hi _ (k1 i hi)
    have ht : d i < top := lt_of_le_of_ne a1 fun h => by have := a3 h; norm_num at *; linarith
    exact ⟨ht, (a4 ht fun i hi => le_trans (by norm_num) (hn i hi)).trans (by norm_num at *; linarith)⟩
  have sd : ∀ i < 4, d i = d 0 := fun i hi => by
    have g := k1 i hi; have g' := k1 0 (by decide)
    rw [st i hi] at g
    have tt : t 0 < top := by
      obtain ⟨b1, b2, -⟩ := total_code hm h1 hx (show 0 < 4 by decide)
      refine lt_of_le_of_ne b1 fun h => ?_
      have := b2 h; rw [hS] at this; norm_num at *; linarith
    obtain ⟨s, n, q, he⟩ := numbered hf
    obtain ⟨v, m, k, e, -⟩ := add_num s false n (sig f32.fracWidth (t 0)) q (last f32.exponentBias f32.fracWidth (t 0))
    refine same_word g g' (s := v) (n := m) (q := k) ?_ ?_ <;> (simp only [List.map_cons, List.map_nil, Arith.eval, he, ex_fin tt]; exact e)
  have D0 : Off (0.19 / 10^6) (V (d 0)) (value eps + S) := .of_abs T0.le (near 0 (by decide)).2 (by norm_num) (by norm_num) (by norm_num)
  have Dp := D0.pos T0
  refine ⟨V (d 0), D0, fun i hi => ?_⟩
  have nd := (near i hi).1
  have g2 := k2 i hi
  obtain ⟨c1, -, c3⟩ := rcp_code g2 nd.le (dv i hi _ (k1 i hi)).2.1
  obtain ⟨c4, c5⟩ := c3 nd
  rw [sd i hi] at c4 c5
  have Du := abs_le.1 (near 0 (by decide)).2
  have c5 := c5 (by norm_num at *; linarith)
  have x0 : 0 < V (x i) := lt_of_lt_of_le (by positivity) (hn i hi)
  have R : Off (0.181 / 10^6) (V (r i)) (V (d 0))⁻¹ := by
    refine .of_abs (δ := 0.18 / 10^6) (by positivity) (abs_le.2 ?_) (by norm_num) (by norm_num) (by norm_num)
    have : 0 < (V (d 0))⁻¹ := by positivity
    constructor <;> norm_num at * <;> linarith
  have X0 : Off (0.181 / 10^6) (V (x i) * V (r i)) (V (x i) / V (d 0)) := by
    have := (Off.mono x0.le (E := 0) (F := 0) (a := V (x i)) (b := V (x i)) (by constructor <;> simp) le_rfl).mul R x0 (by positivity)
    rwa [zero_add, ← div_eq_mul_inv] at this
  have xD : 0 < V (x i) / V (d 0) := by positivity
  have qd : V (x i) / 4.06 ≤ V (x i) / V (d 0) := div_le_div_of_nonneg_left x0.le Dp (by norm_num at *; linarith)
  have qu : V (x i) / V (d 0) ≤ 1.001 := by
    rw [div_le_iff₀ Dp]; have := xS i hi; norm_num at *; linarith
  have Xa := abs_le.1 (X0.abs (δ := 0.2 / 10^6) xD.le (by norm_num) (by norm_num) (by norm_num))
  obtain ⟨y1, y2, -⟩ := mul_code (k3 i hi) (hx i hi) c1 (by norm_num at *; linarith)
  have lo := hn i hi
  have y3 := y2.trans (half_le (X := V (x i) * V (r i)) le_rfl (by norm_num at *; linarith))
  have y4 := abs_le.1 y3
  refine ⟨y1, by norm_num at *; linarith, by norm_num at *; linarith, ?_⟩
  refine ((Off.of_abs (δ := 0.0597 / 10^6) (E := 0.06 / 10^6) (X0.pos xD).le (y3.trans ?_) (by norm_num) (by norm_num) (by norm_num)).trans X0).mono xD.le (by norm_num)
  have := X0.pos xD
  norm_num at *; linarith

/-! ## The passes -/

theorem code_pos {c : ℕ} (h : c < top) (h0 : 0 < V c) : (f32.ex false c).pos = true := by
  have hs : sig 23 c ≠ 0 := fun e => by unfold mag at h0; rw [show sig f32.fracWidth c = 0 from e] at h0; simp at h0
  obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hs
  rw [ex_fin h, coded, show sig f32.fracWidth c = n + 1 from hn]; rfl

/-- The entries' own factor and the lines' after `r` divisions, in millionths. -/
noncomputable def cell (D r : ℝ) : ℝ := (1.1 + 0.3 * D + r / 4) / 10^6
noncomputable def cross (D r : ℝ) : ℝ := (r * (1.1 + 0.3 * D) + 0.19 * r + r * (r - 1) / 8) / 10^6

/-- The matrix after `r` divisions, `z` in the kernel's words and `w` in exact numbers. -/
structure Pass (D : ℝ) (r : ℕ) (z : ℕ → ℕ → ℕ) (w : ℕ → ℕ → ℝ) : Prop where
  code : ∀ i < 4, ∀ j < 4, z i j < top
  low : ∀ i < 4, ∀ j < 4, 1 / (2^22 * 6^r) ≤ V (z i j)
  high : ∀ i < 4, ∀ j < 4, V (z i j) ≤ 1.01
  pos : ∀ i < 4, ∀ j < 4, 0 < w i j
  close : Close (cell D r) (cross D r) (fun i j => V (z i j)) w

theorem Pass.flip {D : ℝ} {r : ℕ} {z : ℕ → ℕ → ℕ} {w : ℕ → ℕ → ℝ} (h : Pass D r z w) : Pass D r (fun i j => z j i) fun i j => w j i :=
  ⟨fun i hi j hj => h.code j hj i hi, fun i hi j hj => h.low j hj i hi, fun i hi j hj => h.high j hj i hi, fun i hi j hj => h.pos j hj i hi, h.close.flip⟩

/-- The exact columns' division. -/
noncomputable def cols (e : ℝ) (w : ℕ → ℕ → ℝ) (i j : ℕ) : ℝ := w i j / ((∑ k ∈ Finset.range 4, w k j) + e)

/-- What `Accurate` says of the weights and of the columns, for `t` divisions. -/
def Near (D t : ℝ) (z : ℕ → ℕ → ℕ) (w : ℕ → ℕ → ℝ) : Prop :=
  (∀ i < 4, ∀ j < 4, |V (z i j) - w i j| ≤ w i j * (0.5 + 2.01 * (t * (1.3 + 0.3 * D + (t - 1) / 8)) * (1 - w i j)) / 10^6) ∧
    ∀ j < 4, |(∑ i ∈ Finset.range 4, V (z i j)) - 1| ≤ 1.002 * |(∑ i ∈ Finset.range 4, w i j) - 1| + 0.5 / 10^6

/-- **One more division of the columns.** -/
theorem Pass.columns {D : ℝ} {r eps a b : ℕ} (hm : Masks a b) {x y : ℕ → ℕ → ℕ} {w : ℕ → ℕ → ℝ} (h : Pass D r x w) (hD : 0 ≤ D) (hD' : D ≤ 65) (hr : r ≤ 38)
    (hy : ∀ j < 4, Rescale eps [a,b] (fun i => x i j) fun i => y i j) (hf : (f32.ex false eps).fin = true)
    (e1 : 1 / 2^21 ≤ value eps) (e2 : value eps ≤ 1 / 2^18) : Pass D (r + 1) y (cols (value eps) w) ∧ Near D (r + 1) y (cols (value eps) w) := by
  have E0 : 0 < value eps := lt_of_lt_of_le (by positivity) e1
  have small : (1:ℝ) / 2^123 ≤ 1 / (2^22 * 6^r) := by
    refine one_div_le_one_div_of_le (by positivity) ?_
    have : (6:ℝ)^r ≤ 6^38 := pow_le_pow_right₀ (by norm_num) hr
    refine (mul_le_mul_of_nonneg_left this (by positivity)).trans (by norm_num)
  have l := fun j (hj : j < 4) => near_line hm (hy j hj) hf e1 e2 (fun i hi => h.code i hi j hj) (fun i hi => small.trans (h.low i hi j hj)) fun i hi => h.high i hi j hj
  choose! d l1 l2 using l
  have r0 : (0:ℝ) ≤ r := Nat.cast_nonneg r
  have r1 : (r:ℝ) ≤ 38 := by exact_mod_cast hr
  have f0 : 0 ≤ cell D r := by unfold cell; positivity
  have S0 : ∀ j < 4, 0 < ∑ i ∈ Finset.range 4, w i j := fun j hj => Finset.sum_pos (fun i hi => h.pos i (Finset.mem_range.1 hi) j hj) ⟨0, by simp⟩
  constructor
  · refine ⟨fun i hi j hj => (l2 j hj i hi).1, fun i hi j hj => ?_, fun i hi j hj => (l2 j hj i hi).2.2.1,
      fun i hi j hj => div_pos (h.pos i hi j hj) (by linarith [S0 j hj]), ?_⟩
    · refine le_trans (le_of_eq ?_) ((div_le_div_of_nonneg_right (h.low i hi j hj) (by norm_num)).trans (l2 j hj i hi).2.1)
      rw [div_div, mul_assoc, ← pow_succ]
    · have := h.close.divide h.pos f0 (by norm_num) E0 l1 fun i hi j hj => (l2 j hj i hi).2.2.2
      have a1 : cell D r + 0.25 / 10^6 = cell D ((r + 1 : ℕ) : ℝ) := by unfold cell; push_cast; ring
      have a2 : cell D r + cross D r + 0.19 / 10^6 = cross D ((r + 1 : ℕ) : ℝ) := by unfold cell cross; push_cast; ring
      rw [a1, a2] at this
      exact this
  -- the factors between a rounded and an exact share
  set t : ℝ := r + 1 with ht
  set H := cell D r + cross D r with hH
  have H1 : H ≤ t * (1.3 + 0.3 * D + (t - 1) / 8) / 10^6 := by
    rw [hH, ht]; unfold cell cross
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ (by norm_num)
    nlinarith
  have H2 : t * (1.3 + 0.3 * D + (t - 1) / 8) ≤ 996.45 := by
    have : t * (1.3 + 0.3 * D + (t - 1) / 8) ≤ 39 * 25.55 := mul_le_mul (by linarith) (by linarith) (by rw [ht]; linarith) (by norm_num)
    linarith
  have H0 : 0 ≤ H := by
    rw [hH]; unfold cell cross
    rcases Nat.eq_zero_or_pos r with h0 | h0
    · rw [h0]; norm_num; positivity
    · have : (1:ℝ) ≤ r := by exact_mod_cast h0
      have : 0 ≤ (r:ℝ) * (r - 1) := mul_nonneg r0 (by linarith)
      positivity
  unfold Near
  generalize t * (1.3 + 0.3 * D + (t - 1) / 8) = hh at *
  have q1 : 1 ≤ Real.exp (2 * H) := Real.one_le_exp (by linarith)
  have q2 : Real.exp (2 * H) - 1 ≤ 2.0045 * H := by
    have a := Real.add_one_le_exp (-(2 * H))
    rw [Real.exp_neg, le_inv_comm₀ (by linarith) (Real.exp_pos _)] at a
    have : (-(2 * H) + 1)⁻¹ ≤ 1 + 2.0045 * H := by
      rw [inv_le_iff_one_le_mul₀ (by linarith)]; nlinarith
    linarith
  have q3 : Real.exp (2 * H) ≤ 1.002 := by linarith
  generalize hq : Real.exp (2 * H) = q at *
  -- one column
  have col : ∀ j < 4, ∃ s : ℕ → ℝ, (∀ i < 4, 0 < s i ∧ |V (y i j) - s i| ≤ 0.45 / 10^6 * s i ∧ |s i - cols (value eps) w i j| ≤ cols (value eps) w i j * (1 - cols (value eps) w i j) * (q - 1)) ∧
      0 ≤ 1 - ∑ i ∈ Finset.range 4, s i ∧ 1 - ∑ i ∈ Finset.range 4, s i ≤ q * (1 - ∑ i ∈ Finset.range 4, cols (value eps) w i j) := fun j hj => by
    obtain ⟨c, c0, c1, c2⟩ := h.close.column h.pos f0 E0 hj
    rw [← hH] at c1 c2
    have A0 : ∀ i < 4, 0 < V (x i j) * c := fun i hi => (c2 i hi).pos (h.pos i hi j hj)
    have B0 := c1.pos E0
    have cS := Off.sum c2
    have X0 := cS.pos (S0 j hj)
    have N0 : 0 < (∑ i ∈ Finset.range 4, V (x i j) * c) + value eps * c := by linarith
    refine ⟨fun i => V (x i j) * c / ((∑ i ∈ Finset.range 4, V (x i j) * c) + value eps * c), fun i hi => ⟨div_pos (A0 i hi) N0, ?_, ?_⟩, ?_, ?_⟩
    · have T0 : 0 < value eps + ∑ i ∈ Finset.range 4, V (x i j) := by
        have := Finset.sum_nonneg fun i (_ : i ∈ Finset.range 4) => V_nonneg (x i j); linarith
      have x0 : 0 < V (x i j) := pos_of_mul_pos_left (A0 i hi) c0.le
      have e : V (x i j) * c / ((∑ i ∈ Finset.range 4, V (x i j) * c) + value eps * c) = V (x i j) / (value eps + ∑ i ∈ Finset.range 4, V (x i j)) := by
        rw [← Finset.sum_mul, ← add_mul, mul_div_mul_right _ _ c0.ne', add_comm]
      dsimp only
      rw [e]
      have k := (l2 j hj i hi).2.2.2.trans (Off.div (Off.mono x0.le (E := 0) (F := 0) (by constructor <;> simp) le_rfl) (l1 j hj) x0 T0)
      exact k.abs (by positivity) (by norm_num) (by norm_num) (by norm_num)
    · -- the rest of the column with epsilon
      have rest : ∀ f : ℕ → ℝ, ∑ k ∈ Finset.range 4, f k = f i + ∑ k ∈ (Finset.range 4).erase i, f k := fun f => (Finset.add_sum_erase _ _ (Finset.mem_range.2 hi)).symm
      have R0 : 0 < (∑ k ∈ (Finset.range 4).erase i, w k j) + value eps := add_pos_of_nonneg_of_pos (Finset.sum_nonneg fun k hk => (h.pos k (Finset.mem_range.1 (Finset.mem_of_mem_erase hk)) j hj).le) E0
      have B : Off H ((∑ k ∈ (Finset.range 4).erase i, V (x k j) * c) + value eps * c) ((∑ k ∈ (Finset.range 4).erase i, w k j) + value eps) := by
        refine Off.add ?_ c1
        constructor <;> rw [Finset.sum_mul] <;> refine Finset.sum_le_sum fun k hk => ?_
        · exact (c2 k (Finset.mem_range.1 (Finset.mem_of_mem_erase hk))).1
        · exact (c2 k (Finset.mem_range.1 (Finset.mem_of_mem_erase hk))).2
      have w0 := h.pos i hi j hj
      have g1 := Off.across (c2 i hi) B w0 R0
      have g2 := Off.across B (c2 i hi) R0 w0
      rw [hq] at g1 g2
      have := share_gap (A0 i hi) (B.pos R0) w0 R0 q1 g1 g2
      unfold cols
      rw [rest fun k => V (x k j) * c, rest fun k => w k j, add_assoc, add_assoc]
      exact this
    · rw [← Finset.sum_div, sub_nonneg, div_le_one N0]; linarith
    · unfold cols
      rw [← Finset.sum_div, ← Finset.sum_div]
      have W0 := S0 j hj
      have g := Off.across c1 cS E0 W0
      rw [hq] at g
      generalize ∑ i ∈ Finset.range 4, V (x i j) * c = X at *
      generalize ∑ i ∈ Finset.range 4, w i j = W at *
      rw [one_sub_div N0.ne', one_sub_div (by linarith : W + value eps ≠ 0), add_sub_cancel_left, add_sub_cancel_left, ← mul_div_assoc, div_le_div_iff₀ N0 (by linarith)]
      linarith [mul_nonneg (sub_nonneg.2 q1) (mul_pos E0 B0).le]
  constructor
  · intro i hi j hj
    obtain ⟨s, s1, -, -⟩ := col j hj
    obtain ⟨k0, k1, k2⟩ := s1 i hi
    have w0 : 0 < cols (value eps) w i j := div_pos (h.pos i hi j hj) (by linarith [S0 j hj])
    have w1 : cols (value eps) w i j ≤ 1 := (div_le_one (by linarith [S0 j hj])).2
      ((Finset.single_le_sum (f := fun i => w i j) (fun k hk => (h.pos k (Finset.mem_range.1 hk) j hj).le) (Finset.mem_range.2 hi)).trans (by linarith))
    generalize cols (value eps) w i j = u at *
    generalize s i = v at *
    have p : 0 ≤ u * (1 - u) := mul_nonneg w0.le (by linarith)
    have a1 : u * (1 - u) * (q - 1) ≤ u * (1 - u) * (2.01 * hh / 10^6) := mul_le_mul_of_nonneg_left (by linarith) p
    have a2 : u * (1 - u) * (q - 1) ≤ u * 0.002 := by nlinarith
    have k3 := abs_le.1 k2
    calc |V (y i j) - u| ≤ |V (y i j) - v| + |v - u| := abs_sub_le _ _ _
      _ ≤ 0.45 / 10^6 * v + u * (1 - u) * (2.01 * hh / 10^6) := add_le_add k1 (k2.trans a1)
      _ ≤ 0.5 / 10^6 * u + u * (1 - u) * (2.01 * hh / 10^6) := by linarith
      _ = _ := by ring
  · intro j hj
    obtain ⟨s, s1, s2, s3⟩ := col j hj
    have a : |(∑ i ∈ Finset.range 4, V (y i j)) - ∑ i ∈ Finset.range 4, s i| ≤ 0.45 / 10^6 * ∑ i ∈ Finset.range 4, s i := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => (s1 i (Finset.mem_range.1 hi)).2.1)
    have a := abs_le.1 a
    have b : 0 ≤ 1 - ∑ i ∈ Finset.range 4, cols (value eps) w i j := nonneg_of_mul_nonneg_right (s2.trans s3) (by linarith)
    rw [abs_sub_comm (∑ i ∈ Finset.range 4, cols (value eps) w i j) 1, abs_of_nonneg b]
    have c := mul_le_mul_of_nonneg_right q3 b
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **Accuracy.** -/
theorem accurate_of {n eps : Nat} {logits out : Nat → Nat → Nat} (h : Sinkhorn n eps logits out) : Accurate n eps logits out := by
  intro n1 n20 hf e1 e2 hx D hD hs
  have D0 : 0 ≤ D := (abs_nonneg _).trans (hs 0 (by decide) 0 (by decide) 0 (by decide))
  have E0 : 0 < value eps := lt_of_lt_of_le (by positivity) e1
  obtain ⟨seed, first, h1, h2, h3⟩ := h
  have sd := fun i (hi : i < 4) => near_seed (h1 i hi) hf e1 e2 (hx i hi) hD (hs i hi)
  let start (i j : ℕ) : ℝ := Real.exp (value (logits i j)) / (∑ k ∈ Finset.range 4, Real.exp (value (logits i k))) + value eps
  have p0 : Pass D 0 seed start := by
    refine ⟨fun i hi j hj => (sd i hi j hj).1, fun i hi j hj => by simpa using (sd i hi j hj).2.1, fun i hi j hj => (sd i hi j hj).2.2.1, fun i hi j hj => by positivity,
      fun _ => 0, fun _ => 0, fun i _ => by simp [cross], fun j _ => by simp [cross], fun i hi j hj => ?_⟩
    have := (sd i hi j hj).2.2.2
    simpa [cell, start] using this
  let pass (z : ℕ → ℕ → ℝ) := cols (value eps) fun i j => z i j / ((∑ k ∈ Finset.range 4, z i k) + value eps)
  have p1 := p0.columns (.inl ⟨rfl, rfl⟩) D0 hD (by decide) h2 hf e1 e2
  obtain ⟨z, z0, zn, hz⟩ := h3
  have all : ∀ k ≤ n - 1, Pass D (2 * k + 1) (z k) (pass^[k] (cols (value eps) start)) ∧ Near D ((2 * k : ℕ) + 1) (z k) (pass^[k] (cols (value eps) start)) := fun k => by
    induction k with
    | zero => intro _; rw [z0]; exact p1
    | succ k ih =>
      intro hk
      obtain ⟨row, r1, r2⟩ := hz k (by omega)
      have a := ((ih (by omega)).1.flip.columns (y := fun i j => row j i) (.inr ⟨rfl, rfl⟩) D0 hD (by omega) r1 hf e1 e2).1.flip
      rw [Function.iterate_succ_apply']
      exact a.columns (.inl ⟨rfl, rfl⟩) D0 hD (by omega) r2 hf e1 e2
  obtain ⟨⟨c1, c2, c3, c4, -⟩, k1, k2⟩ := all (n - 1) le_rfl
  rw [zn] at c1 c2 c3 k1 k2
  have hi : pass^[n - 1] (cols (value eps) start) = ideal n eps logits := rfl
  rw [hi] at c4 k1 k2
  have v := fun i (hi : i < 4) j (hj : j < 4) => fin_code (c1 i hi j hj)
  have ht : ((2 * (n - 1) : ℕ) : ℝ) + 1 = 2 * (n:ℝ) - 1 := by rw [Nat.cast_mul, Nat.cast_sub n1]; push_cast; ring
  rw [ht] at k1
  have near : ∀ i < 4, ∀ j < 4, |value (out i j) - ideal n eps logits i j| ≤ radius n D (ideal n eps logits i j) := fun i hi j hj => by
    rw [(v i hi j hj).2]; exact k1 i hi j hj
  refine ⟨fun i hi j hj => ⟨code_pos (c1 i hi j hj) (lt_of_lt_of_le (by positivity) (c2 i hi j hj)), near i hi j hj⟩, fun i hi => ?_, fun j hj => ?_⟩
  · dsimp only
    have a : |(∑ j ∈ Finset.range 4, value (out i j)) - ∑ j ∈ Finset.range 4, ideal n eps logits i j| ≤ ∑ j ∈ Finset.range 4, radius n D (ideal n eps logits i j) := by
      rw [← Finset.sum_sub_distrib]
      exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j hj => near i hi j (Finset.mem_range.1 hj))
    linarith [abs_sub_le (∑ j ∈ Finset.range 4, value (out i j)) (∑ j ∈ Finset.range 4, ideal n eps logits i j) 1]
  · dsimp only
    rw [Finset.sum_congr rfl fun i hi => (v i (Finset.mem_range.1 hi) j hj).2]
    exact k2 j hj

end Lachesis.MegaMhc.Scaling

#print axioms Lachesis.MegaMhc.Scaling.gain_of
#print axioms Lachesis.MegaMhc.Scaling.accurate_of
