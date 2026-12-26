import Kernels.Sampler.Law.Round

/-!
# What the kernel draws from truly random numbers

`Writes P n k p r s`: from a row `P` of `n` probabilities, a top-k `k` and a top-p `p`, the kernel's algorithm, given `r 0, r 1, …` for its random
numbers, writes token `s`. The kernel writes it for the numbers its generator gives (`results`, in `Results.lean`). Here the numbers are any:

* whatever they are, one token is written, and it is one that top-k and top-p keep;
* if each is one of the `2 ^ 32` with equal chance, whatever the others are (`uniform`), the token is one of `A`, for any set `A`, with the chance that
  sampling from the kept tokens in proportion to their probabilities gives (`chance`), to within `off / (a - off)`. Here `a` is the part of the row's
  weight that is kept, and `off` is `6 / 10 ^ 7` for each kept token and for a thousand more, and thrice `slack n` and what the row's sum misses 1 by.

For a vocabulary of up to 151,936 and a row that sums to 1 within `10 ^ -5`, that is at most 0.2 percentage points where up to 1,000 tokens are kept that weigh at least
0.7 of the row (`off_typical`), and 0.1 where 50 are that weigh 0.9. **It grows with the tokens kept:** where neither top-k nor top-p cuts anything it is 8.6 points for 131,072
tokens and 10.1 for 151,936; and it says nothing where `off` passes `a`, as for a top-k of 50 on a nearly flat row. A row whose sum misses 1 by more costs more: with 50 tokens
that weigh 0.9, 0.12 points at `10 ^ -4` and 0.42 at `10 ^ -3`. (All but `off_typical` is reckoned from the formula, not stated in Lean.)

A round that rejects its draw leaves the same question on fewer tokens, so the rounds' errors do not add up: each counts only as often as its round
comes, and a round is the last with chance `a - off` at least. The bound is of chances, not of their ratios: the numbers are 32 bits and
the kernel's floats 24, so a token of probability `10 ^ -8` may never come, or ten times as often.

"Kept" is by top-k and an exact top-p `p'` within `slack n * p` of `p` (0.005 % of it at 128K), the same for all random numbers; a token stays or goes by that
only if the more probable ones weigh about `p`. Tokens as probable as the last one kept are kept too.
-/
namespace Lachesis.Sampler
open Lachesis.Sampling Lachesis.Float MeasureTheory

set_option maxRecDepth 4096

/-- **The chance of `A` among the tokens `K`**, each with its probability's share of theirs. -/
noncomputable def chance (P : Nat → Nat) (K A : Finset Nat) : ℝ := (∑ j ∈ K with j ∈ A, real (P j)) / ∑ j ∈ K, real (P j)

/-- If each of `K` comes about in proportion to its weight, `A` comes among them with its chance. -/
theorem chance_near {P : Nat → Nat} {K A : Finset Nat} {c : Nat → ℝ} {s η : ℝ} (w0 : ∀ j ∈ K, 0 ≤ real (P j)) (pos : 0 < ∑ j ∈ K, real (P j))
    (near : ∑ j ∈ K, |c j - s * real (P j)| ≤ η) :
    |∑ j ∈ K with j ∈ A, c j - chance P K A * ∑ j ∈ K, c j| ≤ η ∧ s * ∑ j ∈ K, real (P j) - η ≤ ∑ j ∈ K, c j := by
  have two : ∀ f : Nat → ℝ, ∑ j ∈ K, f j = ∑ j ∈ K with j ∈ A, f j + ∑ j ∈ K with j ∉ A, f j := fun f => (Finset.sum_filter_add_sum_filter_not K _ f).symm
  have part : ∀ f : Nat → Prop, [DecidablePred f] → |∑ j ∈ K with f j, (c j - s * real (P j))| ≤ ∑ j ∈ K with f j, |c j - s * real (P j)| := fun f _ =>
    Finset.abs_sum_le_sum_abs ..
  have h1 := part (· ∈ A)
  have h2 := part (· ∉ A)
  rw [two] at near
  have w1 : 0 ≤ ∑ j ∈ K with j ∈ A, real (P j) := Finset.sum_nonneg fun j hj => w0 j (Finset.mem_filter.mp hj).1
  have w2 : 0 ≤ ∑ j ∈ K with j ∉ A, real (P j) := Finset.sum_nonneg fun j hj => w0 j (Finset.mem_filter.mp hj).1
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at h1 h2
  unfold chance
  rw [two fun j => real (P j)] at pos
  rw [two c, two fun j => real (P j)]
  generalize ∑ j ∈ K with j ∈ A, real (P j) = v at *
  generalize ∑ j ∈ K with j ∉ A, real (P j) = v' at *
  generalize ∑ j ∈ K with j ∈ A, c j = d at *
  generalize ∑ j ∈ K with j ∉ A, c j = d' at *
  generalize ∑ j ∈ K with j ∈ A, |c j - s * real (P j)| = x at *
  generalize ∑ j ∈ K with j ∉ A, |c j - s * real (P j)| = x' at *
  obtain ⟨h1, h1'⟩ := abs_le.mp h1
  obtain ⟨h2, h2'⟩ := abs_le.mp h2
  refine ⟨?_, by linarith⟩
  have π0 : 0 ≤ v / (v + v') := by positivity
  have π1 : v / (v + v') ≤ 1 := (div_le_one pos).mpr (by linarith)
  have e : d - v / (v + v') * (d + d') = (1 - v / (v + v')) * (d - s * v) - v / (v + v') * (d' - s * v') := by field_simp; ring
  rw [e]
  generalize v / (v + v') = π at *
  rw [abs_le]
  constructor <;> nlinarith

/-- **The kernel's algorithm on random numbers `r`** writes token `s`: `Sampled`, with the sums as the kernel adds them, from the interval `0 … 1`. -/
def Writes (P : Nat → Nat) (n k p : Nat) (r : Nat → Nat) (s : Nat) : Prop :=
  Drawn' P n k (fun x => weight (row P n) x ((n + 4095) / 4096)) p r 0 (0, 0x3F800000, 0x3F800000) (some s)

/-- The weights it decides by are near the exact ones; the scan reads zeros past the row, so what `P` holds there is no matter. -/
theorem kernel_weights {P : Nat → Nat} {n : Nat} (unit : ∀ j < n, P j ≤ 0x3F800000) : Weights P n fun x => weight (row P n) x ((n + 4095) / 4096) :=
  have f := row_lt fun j hj => (unit j hj).trans_lt (by omega : 0x3F800000 < 2 ^ 32)
  ⟨fun x hx => ⟨_, by omega, by omega, weight_weigh f hx _⟩, fun x y hx hy le => weight_mono f hx hy le _⟩

/-- **It samples by top-k and top-p, to within `off / (a - off)`**: see the head of this file. -/
def Samples (P : Nat → Nat) (n k p : Nat) : Prop := ∃ p' : ℝ, |p' - real p| ≤ slack n * real p ∧
  let K := kept P n k p'
  let a := (∑ j ∈ K, real (P j)) / ∑ j ∈ Finset.range n, real (P j)
  (∀ r : Nat → Nat, (∀ t, r t < 2 ^ 32) → ∃ s ∈ K, ∀ s', Writes P n k p r s' ↔ s' = s) ∧
  ∀ A : Finset Nat, (a - off P n K.card) * |(uniform (2 ^ 32)).real {r | ∃ s ∈ A, Writes P n k p (fun t => r t) s} - chance P K A| ≤ off P n K.card

/-- **Where up to 1,000 tokens are kept that weigh at least 0.7 of the row**, of up to 151,936 tokens that sum to 1, the chances are right to within 0.2 percentage
points. -/
theorem off_typical {P : Nat → Nat} {n c : Nat} {a : ℝ} (h : n ≤ 151936) (one : |1 - ∑ j ∈ Finset.range n, real (P j)| ≤ 1 / 10 ^ 5) (few : c ≤ 1000)
    (most : 7 / 10 ≤ a) : off P n c ≤ 1 / 500 * (a - off P n c) := by
  have : (n : ℝ) ≤ 151936 := by exact_mod_cast h
  have : (c : ℝ) ≤ 1000 := by exact_mod_cast few
  have : off P n c ≤ 1382 / 10 ^ 6 := by unfold off slack; linarith
  linarith

/-- **From truly random numbers it draws each token with its top-k top-p probability, to within `off / (a - off)`**, whatever the row of floats in `[0, 1]`,
one of them normal. -/
theorem law {P : Nat → Nat} {n k p : Nat} (small : n < 2 ^ 31) (unit : ∀ j < n, P j ≤ 0x3F800000)
    (some_ : ∃ j < n, 0x00800000 ≤ P j) (hk : 0 < k) (hp : 0x00800000 ≤ p ∧ p < 0x7F800000) : Samples P n k p := by
  have W := kernel_weights unit
  unfold Samples Writes
  generalize (fun x => weight (row P n) x ((n + 4095) / 4096)) = wt at W
  obtain ⟨m, hm⟩ : ∃ m, n ≤ 4096 * m ∧ 4096 * m < n + 4096 := ⟨(n + 4095) / 4096, by omega⟩
  obtain ⟨p', near, cut⟩ := topp_near (k := k) unit W small hm hp
  refine ⟨p', near, fun r bits => ?_, fun A => ?_⟩
  · obtain ⟨s, hs, keeps, only⟩ := (Fine.start unit W hp small hm hk).one_token unit W small hm hp hk some_ bits
    exact ⟨s, (cut s).mpr ⟨hs, keeps⟩, fun s' => (only _).trans Option.some_inj⟩
  set K := kept P n k p'
  set η := off P n K.card with hη
  set a := (∑ j ∈ K, real (P j)) / ∑ j ∈ Finset.range n, real (P j) with ha
  have η0 : 0 ≤ η := by unfold η off slack; positivity
  rcases le_or_gt a η with no | ηa
  · exact (mul_nonpos_of_nonpos_of_nonneg (by linarith) (abs_nonneg _)).trans η0
  rw [mul_comm, ← le_div_iff₀ (by linarith)]
  have big : ∀ j ∈ K, 0 < real (P j) := fun j hj => (Finset.mem_filter.mp hj).2.1
  refine (uniform_rounds (N := 2 ^ 32) (ok := Fine P n k p wt) (size := fun st => (cands P n st.1).card)
    (ev := fun t st => {ω | ∃ s ∈ A, Drawn' P n k wt p (fun t => ω t) t st (some s)}) (π := chance P K A) (η := η) (a := a) ηa (fun t st F => ?_) 0 _
    (Fine.start unit W hp small hm hk)).2
  obtain ⟨low, high, q⟩ := st
  choose y u hy aim pick next using fun r : Fin (2 ^ 32) => F.once unit W small hm hp hk some_ r.isLt
  -- the kept are candidates, and the drawn token is kept as the kernel decides it
  have sub : K ⊆ cands P n low := fun j hj => F.all unit W hp ((cut j).mp hj).1 ((cut j).mp hj).2
  have keeps : ∀ r, y r ∈ K ↔ Kept P n k p (P (y r)) (wt (P (y r))) := fun r => (cut _).trans
    ⟨And.right, fun h => ⟨cands_mono unit .zero F.low (Nat.zero_le _) (hy r), h⟩⟩
  have goes : ∀ r, y r ∉ K → ∃ st, Fine P n k p wt (t + 1) st ∧ (cands P n st.1).card < (cands P n low).card ∧
      ∀ rand, rand t = (r : Nat) → ∀ s, Drawn' P n k wt p rand t (low, high, q) s ↔ Drawn' P n k wt p rand (t + 1) st s := fun r hr =>
    ((next r).resolve_left fun h => hr ((keeps r).mpr h.1)).2
  choose! st' ok less same using goes
  let c : Nat → ℝ := fun j => (Finset.univ.filter fun r => y r = j).card / (2 ^ 32 : Nat)
  have count : ∀ T : Finset Nat, ((Finset.univ.filter fun r => y r ∈ T).card : ℝ) / (2 ^ 32 : Nat) = ∑ j ∈ T, c j := part_sum y
  have inside : ∀ j ∈ Finset.range n, 0 ≤ real (P j) := fun j hj => (unit_real (unit j (Finset.mem_range.mp hj))).1
  have a1 : a ≤ 1 := div_le_one_of_le₀ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) fun j hj _ => inside j hj) (Finset.sum_nonneg inside)
  obtain ⟨s, η', close, le, ends⟩ := F.shares unit W small hm some_ aim pick hy sub (ηa.trans_le a1)
  have some' : K.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro none_
    have : a = 0 := by rw [ha, none_]; simp
    linarith
  have pos : 0 < ∑ j ∈ K, real (P j) := Finset.sum_pos big some'
  obtain ⟨h1, h2⟩ := chance_near (A := A) (fun j hj => (big j hj).le) pos close
  have parts : (((Finset.univ.filter fun r => y r ∈ K.filter (· ∈ A)).card : ℝ) + (Finset.univ.filter fun r => y r ∈ K.filter (· ∉ A)).card) / (2 ^ 32 : Nat) =
      ∑ j ∈ K, c j := by
    rw [add_div, count, count]; exact Finset.sum_filter_add_sum_filter_not K _ c
  refine ⟨Finset.univ.filter fun r => y r ∈ K.filter (· ∈ A), Finset.univ.filter fun r => y r ∈ K.filter (· ∉ A),
    fun r => if y r ∈ K then if y r ∈ A then Set.univ else ∅ else {ω | ∃ s ∈ A, Drawn' P n k wt p (fun t => ω t) (t + 1) (st' r) (some s)},
    ?_, ?_, fun r hr => ?_, fun r hr => ?_, fun r h1 h2 => ?_, ?_, ?_⟩
  · refine Finset.disjoint_left.mpr fun r hr hr' => ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr hr'
    exact hr'.2 hr.2
  · ext ω
    simp only [Set.mem_ofPred_eq]
    split_ifs with h1 h2
    · refine ⟨fun _ => trivial, fun _ => ⟨_, h2, ?_⟩⟩
      exact (((next (ω t)).resolve_right fun h => h.1 ((keeps _).mp h1)).2 _ rfl _).mpr rfl
    · refine ⟨fun ⟨s, hs, h⟩ => ?_, fun h => absurd h (Set.notMem_empty _)⟩
      cases (((next (ω t)).resolve_right fun h => h.1 ((keeps _).mp h1)).2 _ rfl _).mp h
      exact absurd hs h2
    · exact exists_congr fun s => and_congr_right fun _ => same _ h1 _ rfl _
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hr).2
    simp only [h1, h2, ↓reduceIte]
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hr).2
    simp only [h1, h2, ↓reduceIte]
  · have no : y r ∉ K := fun h => by
      by_cases hA : y r ∈ A
      · exact h1 (by simp [h, hA])
      · exact h2 (by simp [h, hA])
    exact ⟨st' r, ok r no, less r no, by simp only [no, ↓reduceIte]⟩
  · rw [parts, count]; exact h1.trans le
  · rw [parts]; exact ends.trans h2

end Lachesis.Sampler
