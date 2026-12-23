import Proofs.Snapshot.Sampling.Exact.Kept

/-! # The kernel's token is the exact sampler's -/
namespace Lachesis.Samp
open Targets.FiTopkToppSampling Lachesis.Float

set_option maxRecDepth 4096

section
variable {P : Nat → Nat} {n k p m : Nat} {wt : Nat → Nat} {low high q r t u : Nat} (unit : ∀ j < n, P j ≤ 0x3F800000)

section
include unit

/-- The exact sums before and after a candidate differ by its probability, no less than the least normal float. -/
theorem upTo_next (hl : Pos low) {y : Nat} (hy : y ∈ cands P n low) :
    upTo P n low (y + 1) = upTo P n low y + real (P y) ∧ 1 / 2 ^ 126 ≤ real (P y) := by
  obtain ⟨yn, h⟩ := cands_mem.mp hy
  obtain ⟨p1, p2⟩ := less_pos hl (by have := unit y yn; omega) h
  refine ⟨?_, real_ge (by unfold Pos at p1; omega) (by have := unit y yn; omega)⟩
  simp only [upTo, Nat.lt_succ_iff]; exact sum_next hy

/-- **Where the scan stops, by the exact target** `q` times the random fraction: passed by the sum up to the token, not by the one before. -/
theorem picked_near (small : n < 2 ^ 31) (hm : n ≤ 4096 * m ∧ 4096 * m < n + 4096) (hl : Pos low) (hq : Pos q ∧ q < 0x7F800000 ∧ real q ≤ 2 ^ 40)
    (hr : r < 2 ^ 32) (T : Target r q u) {y : Nat} (S : Passed P n low u (some y)) : y ∈ cands P n low ∧
      upTo P n low y ≤ base ^ (4 * m + 65) * (real q * fraction r) ∧
      (real q * fraction r ≤ base ^ (4 * m + 65) * upTo P n low (y + 1) ∨ upTo P n low (y + 1) = ∑ i ∈ cands P n low, real (P i)) := by
  obtain ⟨fu, case⟩ := target_near hr hq.1 hq.2.1 hq.2.2 T
  obtain ⟨hy, lo, hi⟩ := passed_near unit small hl fu hm S
  refine ⟨hy, ?_⟩
  rcases case with ⟨u0, tiny⟩ | off
  · -- a target below every probability: the first candidate is picked
    obtain ⟨step, py⟩ := upTo_next unit hl hy
    have b0 : 0 ≤ upTo P n low y := sum_nonneg unit (Finset.filter_subset ..)
    rw [u0, mul_zero] at lo
    exact ⟨lo.trans (mul_nonneg (base_nonneg _) (mul_nonneg (real_nonneg hq.2.1) (fraction_unit hr).1.le)),
      .inl (le_more (tiny.trans (mul_le_mul_of_nonneg_left (by linarith) (base_nonneg _))) (sum_nonneg unit (Finset.filter_subset ..)) (by omega))⟩
  · exact ⟨le_step (N := 4 * m + 62) lo off.1, hi.imp_left fun h => Nat.add_comm 3 _ ▸ le_step off.2 h⟩

end

variable (W : Weights P n wt) (small : n < 2 ^ 31) (hm : n ≤ 4096 * m ∧ 4096 * m < n + 4096) (hp : 0x00800000 ≤ p ∧ p < 0x7F800000)
include unit W small hm hp

/-- **There is a candidate**: the most probable token. -/
theorem Fine.nonempty (F : Fine P n k p wt t (low, high, q)) (hk : 0 < k) (some_ : ∃ j < n, 0x00800000 ≤ P j) : (cands P n low).Nonempty := by
  obtain ⟨j, hj, big⟩ := some_
  obtain ⟨y, hy, most⟩ := Finset.exists_max_image (Finset.range n) P ⟨j, Finset.mem_range.mpr hj⟩
  have := most j (Finset.mem_range.mpr hj)
  have yn := Finset.mem_range.mp hy
  have py : Pos (P y) := .inr ⟨by omega, by have := unit y yn; omega⟩
  refine ⟨y, F.all unit W hp (cands_mem.mpr ⟨yn, (less_iff .zero py).mpr (by omega)⟩) (kept_top unit W small hm hk hp py ?_)⟩
  refine Finset.eq_empty_of_forall_notMem fun i hi => ?_
  obtain ⟨h1, h2⟩ := cands_mem.mp hi
  have := (less_pos py (by have := unit i h1; omega) h2).2
  have := most i (Finset.mem_range.mpr h1)
  omega

omit hm hp in
/-- The round's weight is a float of ordinary size. -/
theorem Fine.size (F : Fine P n k p wt t (low, high, q)) : Pos q ∧ q < 0x7F800000 ∧ real q ≤ 2 ^ 40 := by
  have hl := F.low; have hq := F.q
  dsimp only at hl hq
  rcases hq with ⟨-, -, rfl⟩ | rfl
  · exact ⟨.inr (by omega), by omega, (unit_real le_rfl).2.trans (by norm_num)⟩
  · obtain ⟨m, -, hm, h⟩ := W.near low hl
    have all := fun j hj => row_unit unit small hm j (Finset.mem_range.mp hj)
    exact ⟨h.2.1, (h.2.2 all).1, (h.small all (by omega)).trans (by norm_num)⟩

omit unit W small hm hp in
/-- **`x` is a fraction near the random one of round `t`**, `r` of `2 ^ 32`: off by `slack n`, and at first by what the row's sum misses 1. -/
def Fraction (P : Nat → Nat) (n t r : Nat) (x : ℝ) : Prop := 0 ≤ x ∧ x < 1 ∧
  |x - fraction r| ≤ slack n + if t = 0 then |1 - ∑ j ∈ Finset.range n, real (P j)| else 0

/-- **A round picks a token**, the one where a fraction near the random one falls. -/
theorem Fine.round (F : Fine P n k p wt t (low, high, q)) (hk : 0 < k) (some_ : ∃ j < n, 0x00800000 ≤ P j) {s : Option Nat} (hr : r < 2 ^ 32)
    (T : Target r q u) (S : Passed P n low u s) : ∃ y r', s = some y ∧ y ∈ cands P n low ∧ Fraction P n t r r' ∧
      Picks P (cands P n low) r' y := by
  have hl := F.low; have hq := F.q
  dsimp only at hl hq
  have size := F.size unit W small
  obtain ⟨f0, f1⟩ := fraction_unit hr
  cases s with
  | none =>
    obtain ⟨y, hy⟩ := F.nonempty unit W small hm hp hk some_
    rw [passed_none small (row_lt fun j hj => (unit j hj).trans_lt (by omega)) hl (target_near hr size.1 size.2.1 size.2.2 T).1 S] at hy; cases hy
  | some y =>
  obtain ⟨hy, lo, hi⟩ := picked_near unit small hm hl size hr T S
  obtain ⟨step, py⟩ := upTo_next unit hl hy
  have least : (0 : ℝ) < 1 / 2 ^ 126 := by positivity
  have b0 : 0 ≤ upTo P n low y := sum_nonneg unit (Finset.filter_subset ..)
  have aM : upTo P n low (y + 1) ≤ ∑ i ∈ cands P n low, real (P i) := sum_mono unit (Finset.filter_subset ..) subset_rfl
  suffices H : ∃ r', (0 ≤ r' ∧ r' < 1) ∧ |r' - fraction r| ≤ slack n + (if t = 0 then |1 - ∑ j ∈ Finset.range n, real (P j)| else 0) ∧
      upTo P n low y ≤ r' * ∑ i ∈ cands P n low, real (P i) ∧ r' * ∑ i ∈ cands P n low, real (P i) < upTo P n low (y + 1) by
    obtain ⟨r', h1, h2, h3, h4⟩ := H
    exact ⟨y, r', rfl, hy, ⟨h1.1, h1.2, h2⟩, hy, h3, by simpa only [upTo, Nat.lt_succ_iff] using h4⟩
  rcases hq with ⟨rfl, rfl, rfl⟩ | rfl
  · -- the first round takes the row to weigh 1
    have all : ∑ i ∈ cands P n 0, real (P i) = ∑ i ∈ Finset.range n, real (P i) :=
      Finset.sum_subset (Finset.filter_subset ..) fun i hi no => by
        have h := unit i (Finset.mem_range.mp hi)
        refine le_antisymm (not_lt.mp fun lt => no (cands_mem.mpr ⟨Finset.mem_range.mp hi, ?_⟩)) (unit_real h).1
        exact (less_real (by omega) (by omega)).mpr (by rwa [real_zero])
    rw [real_one, one_mul] at lo hi
    rw [ite_eq_left rfl, ← all]
    generalize ∑ i ∈ cands P n 0, real (P i) = M at *
    obtain ⟨r', h1, h2, h3⟩ := point b0 (by linarith) aM f0 (base_one _) (base_slack small hm.2 (by omega)) lo hi
    refine ⟨r', h1, (abs_sub_le _ (min (fraction r) M / M) _).trans (add_le_add h2 ?_), h3⟩
    have M0 : 0 < M := by linarith
    rcases le_total (fraction r) M with h | h
    · rw [min_eq_left h, show fraction r / M - fraction r = fraction r / M * (1 - M) by field_simp, abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (abs_nonneg _) ((div_le_one M0).mpr h)
    · rw [min_eq_right h, div_self M0.ne', abs_of_nonneg (by linarith)]
      exact (by linarith : 1 - fraction r ≤ 1 - M).trans (le_abs_self _)
  · have off := (wt_off unit W small hm hl).2.mul f0.le
    rw [mul_comm _ (real _), mul_comm _ (Finset.sum ..)] at off
    generalize ∑ i ∈ cands P n low, real (P i) = M at *
    have M0 : 0 < M := by linarith
    have G := base_slack (N := 8 * m + 126) small hm.2 (by omega)
    have lo := le_step lo off.1
    have hi := hi.imp_left fun h => le_step off.2 h
    rw [show 4 * m + 65 + (4 * m + 61) = 8 * m + 126 by omega] at lo
    rw [show 4 * m + 61 + (4 * m + 65) = 8 * m + 126 by omega] at hi
    obtain ⟨r', h1, h2, h3⟩ := point b0 (by linarith) aM (mul_pos M0 f0) (base_one _) G lo hi
    refine ⟨r', h1, ?_, h3⟩
    rw [min_eq_left (mul_le_of_le_one_right M0.le f1.le), mul_div_cancel_left₀ _ M0.ne'] at h2
    exact h2.trans (le_add_of_nonneg_right (by split <;> positivity))

end

/-- What `Exact` writes from round `t` on depends on the fractions from `t` on. -/
theorem Exact.congr {P : Nat → Nat} {n k t s : Nat} {p : ℝ} {r r' : Nat → ℝ} (h : Exact P n k p r t s) (e : ∀ i ≥ t, r i = r' i) : Exact P n k p r' t s := by
  induction h with
  | write a b c => exact .write a (e _ le_rfl ▸ b) c
  | again a b c _ ih => exact .again a (e _ le_rfl ▸ b) c (ih fun i hi => e i (by omega))

/-- **The kernel's token is the exact sampler's**, for a top-p and random fractions off by at most `slack n`, the first fraction also
by as much as the row's sum misses 1. -/
theorem exact_of_drawn {P : Nat → Nat} {n k p : Nat} {wt rand : Nat → Nat} {s : Option Nat} (small : n < 2 ^ 31)
    (unit : ∀ j < n, P j ≤ 0x3F800000) (some_ : ∃ j < n, 0x00800000 ≤ P j) (hk : 0 < k) (hp : 0x00800000 ≤ p ∧ p < 0x7F800000)
    (bits : ∀ t, rand t < 2 ^ 32) (W : Weights P n wt) (run : Drawn' P n k wt p rand 0 (0, 0x3F800000, 0x3F800000) s) :
    ∃ y p' r', s = some y ∧ |p' - real p| ≤ slack n * real p ∧ (∀ t, Fraction P n t (rand t) (r' t)) ∧ Exact P n k p' r' 0 y := by
  obtain ⟨m, hm⟩ : ∃ m, n ≤ 4096 * m ∧ 4096 * m < n + 4096 := ⟨(n + 4095) / 4096, by omega⟩
  obtain ⟨p', near, cut⟩ := topp_near (k := k) unit W small hm hp
  suffices H : ∀ t st s, Drawn' P n k wt p rand t st s → Fine P n k p wt t st → ∃ y r', s = some y ∧
      (∀ t, Fraction P n t (rand t) (r' t)) ∧ Exact P n k p' r' t y by
    obtain ⟨y, r', h⟩ := H 0 _ s run (Fine.start unit W hp small hm hk)
    exact ⟨y, p', r', h.1, near, h.2⟩
  have sub : ∀ {t low high q}, Fine P n k p wt t (low, high, q) → kept P n k p' ⊆ cands P n low := fun F j hj =>
    F.all unit W hp ((cut j).mp hj).1 ((cut j).mp hj).2
  have exact_ : ∀ t, Fraction P n t (rand t) (fraction (rand t)) := fun t => by
    have := fraction_unit (bits t)
    refine ⟨this.1.le, this.2, ?_⟩
    rw [sub_self, abs_zero]; unfold slack; split <;> positivity
  -- one round's fraction put before the others
  have put : ∀ {t : Nat} {x : ℝ} {r' : Nat → ℝ}, Fraction P n t (rand t) x → (∀ t, Fraction P n t (rand t) (r' t)) →
      ∀ i, Fraction P n i (rand i) (Function.update r' t x i) := fun h h' =>
    (Function.forall_update_iff _ fun i x => Fraction P n i (rand i) x).mpr ⟨h, fun i _ => h' i⟩
  intro t st s run
  induction run with
  | nothing T S =>
    intro F
    obtain ⟨y, -, h, -⟩ := F.round unit W small hm hp hk some_ (bits _) T.target S
    cases h
  | @kept t low high q u s T S K =>
    intro F
    obtain ⟨y, x, h, hy, h1, pick⟩ := F.round unit W small hm hp hk some_ (bits _) T.target S
    cases h
    exact ⟨s, Function.update (fun i => fraction (rand i)) t x, rfl, put h1 exact_, .write (sub F) (by rwa [Function.update_self])
      ((cut s).mpr ⟨cands_mono unit .zero F.low (Nat.zero_le _) hy, K⟩)⟩
  | last T S K M no =>
    intro F
    obtain ⟨y, x, h, hy, -⟩ := F.round unit W small hm hp hk some_ (bits _) T.target S
    cases h
    have := cands_mem.mp hy
    have F := F.next unit W hp (by have := unit _ this.1; omega) this.2 K M
    exact absurd ((less_iff F.low F.high).mpr F.open_) no
  | @again t low high q u s mid r T S K M _ _ ih =>
    intro F
    obtain ⟨y, x, h, hy, h1, pick⟩ := F.round unit W small hm hp hk some_ (bits _) T.target S
    cases h
    have c := cands_mem.mp hy
    obtain ⟨y, r', rfl, good, E⟩ := ih (F.next unit W hp (by have := unit _ c.1; omega) c.2 K M)
    refine ⟨y, Function.update r' t x, rfl, put h1 good, .again (sub F) (by rwa [Function.update_self]) (fun h => K ((cut s).mp h).2) (E.congr fun i hi => ?_)⟩
    rw [Function.update_of_ne (by omega)]

end Lachesis.Samp
