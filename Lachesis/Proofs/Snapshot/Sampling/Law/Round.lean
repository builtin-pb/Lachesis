import Proofs.Snapshot.Sampling.Law.Near

/-! # A round's error, in numbers -/
namespace Lachesis.Samp
open Targets.FiTopkToppSampling Lachesis.Float

set_option maxRecDepth 4096

/-- **What a round may be off by**, all tokens together, where `c` tokens are kept: `6 / 10 ^ 7` for each of them and for a thousand more, and thrice
what the row's total may be off by. -/
noncomputable def off (P : Nat → Nat) (n c : Nat) : ℝ := 6 / 10 ^ 7 * (1000 + c) + 3 * (slack n + |1 - ∑ j ∈ Finset.range n, real (P j)|)

/-- Few roundings come to little more than their number of last places. -/
theorem base_few {N : Nat} (h : (N : ℝ) / 2 ^ 24 ≤ 1 / 5) : base ^ N ≤ 1 + 5 / 4 * (N / 2 ^ 24) := by
  have e : base ^ N ≤ Real.exp (N * (1025 / 2 ^ 34)) := by
    rw [Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by norm_num [base]) (by unfold base; linarith [Real.add_one_le_exp (1025 / 2 ^ 34 : ℝ)]) N
  have n0 : (0 : ℝ) ≤ N := N.cast_nonneg
  have := (abs_le.mp (Real.abs_exp_sub_one_sub_id_le (x := N * (1025 / 2 ^ 34)) (abs_le.mpr ⟨by linarith, by linarith⟩))).2
  nlinarith

theorem grain_le : grain ≤ 18 / 10 ^ 8 := by norm_num [grain, base]
theorem last_le : 0 ≤ last ∧ last ≤ 1194 / 10 ^ 10 := by constructor <;> norm_num [last, base]
theorem vary_le : vary + (base ^ 65 - 1) ≤ 51 / 10 ^ 5 := by norm_num [vary, base]

/-- The numbers of `round_dist` come to `off`. -/
theorem round_off {c m s d E : ℝ} (c0 : 0 ≤ c) (m0 : 0 ≤ m) (d0 : 0 ≤ d) (E0 : 0 ≤ E) (hs : (16 * m + 240) / 2 ^ 24 ≤ s)
    (hE : E ≤ 5 / 4 * ((8 * m + 122) / 2 ^ 24)) (small : 6 / 10 ^ 7 * c + 3 * (s + d) < 1) :
    2 * (grain + last * (1 + (E + d))) * (c + m) + (vary + (base ^ 65 - 1)) * (1 + (E + d)) + (E + d) + (E + d) ≤ 6 / 10 ^ 7 * (1000 + c) + 3 * (s + d) := by
  have h1 := grain_le
  obtain ⟨l0, h2⟩ := last_le
  have h3 := vary_le
  have t0 : 0 ≤ E + d := by linarith
  have t1 : E + d ≤ 1 / 3 := by linarith
  have c1 : c * (E + d) ≤ 10 ^ 7 / 6 * (E + d) := mul_le_mul_of_nonneg_right (by linarith) t0
  have m1 : m * (E + d) ≤ m * (1 / 3) := mul_le_mul_of_nonneg_left t1 m0
  have a1 : (vary + (base ^ 65 - 1)) * (1 + (E + d)) ≤ 51 / 10 ^ 5 * (1 + (E + d)) := mul_le_mul_of_nonneg_right h3 (by linarith)
  have a2 : grain * (c + m) ≤ 18 / 10 ^ 8 * (c + m) := mul_le_mul_of_nonneg_right h1 (by linarith)
  have a3 : last * ((1 + (E + d)) * (c + m)) ≤ 1194 / 10 ^ 10 * ((1 + (E + d)) * (c + m)) := mul_le_mul_of_nonneg_right h2 (by positivity)
  nlinarith

/-! The scale: the row weighs 1 at first, then what the kernel added up. `B` and `E` count roundings, `c` is the last running weight. -/

section
variable {B E d M M₀ Q c : ℝ} (B1 : 1 ≤ B) (hE : E = B * B - 1) (E1 : E ≤ 1) (d0 : 0 ≤ d) (Mn : 0 ≤ M) (M0 : 0 < M₀) (c0 : 0 ≤ c)
include B1 hE d0 M0 c0

theorem scale_first (d3 : d ≤ 1 / 3) (M1 : M₀ ≤ 1 + d) (M1' : 1 - d ≤ M₀) (near : |c - M₀| ≤ (B - 1) * M₀) :
    B * M₀ ≤ 1 + (E + d) ∧ |1 - c| ≤ E + d ∧ 1 - (E + d) ≤ M₀ := by
  have h : (B - 1) * M₀ ≤ E := by
    have := mul_le_mul_of_nonneg_left (show M₀ ≤ B + 1 by linarith) (show 0 ≤ B - 1 by linarith); linarith
  have E0 : 0 ≤ E := (mul_nonneg (by linarith) M0.le).trans h
  obtain ⟨n1, n2⟩ := abs_le.mp near
  exact ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩, by linarith⟩

include E1 Mn in
theorem scale_later (MM : M ≤ M₀) (pos : 0 < M) (w1 : Q ≤ B * M) (w2 : M ≤ B * Q) (o1 : c ≤ B * M) (o2 : M ≤ B * c) :
    0 < Q ∧ B * M ≤ (1 + (E + d)) * Q ∧ |1 - c / Q| ≤ E + d ∧ (1 - (E + d)) * Q ≤ M₀ := by
  have B0 : 0 ≤ B := by linarith
  have q0 : 0 < Q := by by_contra no; nlinarith [mul_nonneg B0 (neg_nonneg.mpr (not_lt.mp no))]
  have e : 1 + E = B * B := by linarith
  have E0 : 0 ≤ E := by linarith [mul_le_mul B1 B1 zero_le_one B0]
  have a1 : B * M ≤ (1 + E) * Q := by rw [e, mul_assoc]; exact mul_le_mul_of_nonneg_left w2 B0
  have a2 : Q ≤ (1 + E) * c := by rw [e, mul_assoc]; exact w1.trans (mul_le_mul_of_nonneg_left o2 B0)
  have a3 : Q ≤ (1 + E) * M₀ := by
    rw [e]; exact w1.trans ((mul_le_mul_of_nonneg_left MM B0).trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left B0 B1) M0.le))
  have dq : 0 ≤ d * Q := by positivity
  have less : ∀ {v : ℝ}, 0 ≤ v → Q ≤ (1 + E) * v → (1 - E) * Q ≤ v := fun {v} hv h => by
    have := mul_le_mul_of_nonneg_left h (show 0 ≤ 1 - E by linarith)
    have : 0 ≤ E * E * v := by positivity
    linarith
  refine ⟨q0, by linarith, abs_le.mpr ⟨?_, ?_⟩, by linarith [less M0.le a3]⟩
  · linarith [(div_le_iff₀ q0).mpr (o1.trans a1)]
  · linarith [(le_div_iff₀ q0).mpr (less c0 a2)]

end

section
variable {P : Nat → Nat} {n k p m : Nat} {wt : Nat → Nat} {low high q t : Nat} (unit : ∀ j < n, P j ≤ 0x3F800000)
  (W : Weights P n wt) (small : n < 2 ^ 31) (hm : n ≤ 4096 * m ∧ 4096 * m < n + 4096)
include unit W small hm

/-- **A round draws each token about as often as its weight says**, whatever interval it starts from: with one scale `s`, all of `K` together to within
`η`, which is at most `off`, and so is what the scale may miss of their share of the row. -/
theorem Fine.shares (F : Fine P n k p wt t (low, high, q)) (some_ : ∃ j < n, 0x00800000 ≤ P j) {u y : Fin (2 ^ 32) → Nat}
    (aim : ∀ r : Fin (2 ^ 32), Aim r q (u r)) (pick : ∀ r, Passed P n low (u r) (some (y r))) (drawn : ∀ r, y r ∈ cands P n low) {K : Finset Nat}
    (sub : K ⊆ cands P n low) (few : off P n K.card < 1) : ∃ s η : ℝ,
      ∑ j ∈ K, |((Finset.univ.filter fun r => y r = j).card : ℝ) / (2 ^ 32 : Nat) - s * real (P j)| ≤ η ∧ η ≤ off P n K.card ∧
      (∑ j ∈ K, real (P j)) / (∑ j ∈ Finset.range n, real (P j)) - off P n K.card ≤ s * ∑ j ∈ K, real (P j) - η := by
  have hl := F.low
  have hq := F.q
  dsimp only at hl hq
  have size := F.size unit W small
  have fl : ∀ j, row P n j < 2 ^ 32 := row_lt fun j hj => (unit j hj).trans_lt (by omega)
  have units := row_unit unit small hm.2
  -- the candidates' weight, and the row's
  set M := ∑ i ∈ cands P n low, real (P i) with hM
  set M₀ := ∑ j ∈ Finset.range n, real (P j) with hM₀
  have nonneg : ∀ j ∈ Finset.range n, 0 ≤ real (P j) := fun j hj => (unit_real (unit j (Finset.mem_range.mp hj))).1
  have MM : M ≤ M₀ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) fun j hj _ => nonneg j hj
  have M0 : 0 < M₀ := by
    obtain ⟨j, hj, big⟩ := some_
    exact Finset.sum_pos' nonneg ⟨j, Finset.mem_range.mpr hj, lt_of_lt_of_le (by positivity) (real_ge big (by have := unit j hj; omega))⟩
  have Mn : 0 ≤ M := Finset.sum_nonneg fun j hj => nonneg j (Finset.mem_filter.mp hj).1
  have same : mass (row P n) low (Finset.range (4096 * m)) = M := by
    refine Finset.sum_congr (Finset.ext fun j => ?_) fun j hj => by rw [row, ite_eq_left (cands_mem.mp hj).1]
    rw [Finset.mem_filter, Finset.mem_range, cands_mem]
    constructor
    · rintro ⟨-, h⟩; have lt := lt_of_less hl h; rw [row, ite_eq_left lt] at h; exact ⟨lt, h⟩
    · rintro ⟨h1, h2⟩; exact ⟨by omega, by rwa [row, ite_eq_left h1]⟩
  have parts : ∑ i ∈ Finset.range m, mass (row P n) low (chunk i) = M := by
    rw [← same, mass, sum_in (m := m) fun j hj => Finset.mem_range.mp (Finset.mem_filter.mp hj).1]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi := Finset.mem_range.mp hi
    unfold mass
    rw [show chunk i = (Finset.range 4096).image (4096 * i + ·) from Finset.ext fun j => by
      simp only [chunk, Finset.mem_Ico, Finset.mem_image, Finset.mem_range]
      exact ⟨fun h => ⟨j - 4096 * i, by omega, by omega⟩, by rintro ⟨l, h, rfl⟩; omega⟩]
    rw [over, Finset.filter_image, Finset.sum_image fun a _ b _ h => by simpa using h]
    refine Finset.sum_congr (Finset.filter_congr fun l hl => ?_) fun _ _ => rfl
    have := Finset.mem_range.mp hl
    simp only [over, Finset.mem_filter, Finset.mem_range, show 4096 * i + l < 4096 * m by omega, true_and]
  have unit' : ∀ i < m, Units (row P n) (chunk i) := fun i hi j hj => units j (by have := Finset.mem_Ico.mp hj; omega)
  -- few roundings
  set d := |1 - M₀| with hd
  have d0 : 0 ≤ d := abs_nonneg _
  have hs : (16 * (m : ℝ) + 240) / 2 ^ 24 ≤ slack n := by
    have : (4096 * m : ℝ) + 1 ≤ n + 4096 := by exact_mod_cast hm.2
    unfold slack; rw [div_le_div_iff₀ (by positivity) (by positivity)]; norm_num; linarith
  have few' : 6 / 10 ^ 7 * (K.card : ℝ) + 3 * (slack n + d) < 1 := by unfold off at few; linarith
  have k0 : (0 : ℝ) ≤ K.card := Nat.cast_nonneg _
  have m0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
  have mfew : (16 * (m : ℝ) + 240) / 2 ^ 24 ≤ 1 / 3 := by
    have : 0 ≤ 6 / 10 ^ 7 * (K.card : ℝ) := by positivity
    linarith
  set B := base ^ (4 * m + 61) with hB
  set E := B * B - 1 with hE
  have B1 : 1 ≤ B := base_one _
  have E0 : 0 ≤ E := by nlinarith
  have hE' : E ≤ 5 / 4 * ((8 * (m : ℝ) + 122) / 2 ^ 24) := by
    have := base_few (N := (4 * m + 61) + (4 * m + 61)) (by push_cast; linarith)
    rw [pow_add] at this; push_cast at this; linarith
  have d3 : d ≤ 1 / 3 := by have : 0 ≤ 6 / 10 ^ 7 * (K.card : ℝ) := by positivity
                            have : 0 ≤ slack n := by unfold slack; positivity
                            linarith
  have M1 : M₀ ≤ 1 + d := by linarith [neg_abs_le (1 - M₀)]
  have M1' : 1 - d ≤ M₀ := by linarith [le_abs_self (1 - M₀)]
  have B2 : B ≤ 2 := by nlinarith
  -- the weights of the chunks before
  have sums : ∀ i ≤ m, chunkSum (row P n) low i < 0x7F800000 ∧ Off (4 * m + 61) (real (chunkSum (row P n) low i)) (mass (row P n) low (Finset.Ico 0 (4096 * i))) := fun i hi => by
    have lt : ∀ j ∈ Finset.Ico 0 (4096 * i), j < 4096 * m := fun j hj => (Finset.mem_Ico.mp hj).2.trans_le (by omega)
    obtain ⟨fin, off⟩ := (chunkSum_part fl hl i).2.2 fun j hj => units j (lt j hj)
    exact ⟨fin, off.more (real_nonneg fin) (mass_nonneg fun j hj => units j (lt j hj)) (depth_le lt)⟩
  have upto : ∀ i < m, mass (row P n) low (Finset.Ico 0 (4096 * i)) + mass (row P n) low (chunk i) ≤ M := fun i hi => by
    rw [← mass_union (Finset.Ico_disjoint_Ico_consecutive ..), Finset.Ico_union_Ico_eq_Ico (by omega) (by omega), ← same]
    exact mass_mono (fun j hj => units j (Finset.mem_range.mp hj)) fun j hj => by have := Finset.mem_Ico.mp hj; exact Finset.mem_range.mpr (by omega)
  have fin : ∀ i ≤ m, chunkSum (row P n) low i < 0x7F800000 ∧ real (chunkSum (row P n) low i) ≤ 2 ^ 119 := fun i hi => by
    have cap := mass_le (P := row P n) (x := low) (S := Finset.Ico 0 (4096 * i)) fun j hj => units j (by have := Finset.mem_Ico.mp hj; omega)
    refine ⟨(sums i hi).1, (sums i hi).2.1.trans ?_⟩
    norm_num at cap ⊢; nlinarith
  have before : ∀ i < m, real (chunkSum (row P n) low i) + mass (row P n) low (chunk i) ≤ B * M := fun i hi => by
    have h1 := (sums i hi.le).2.1
    have h2 := mass_nonneg (x := low) (unit' i hi)
    have := mul_le_mul_of_nonneg_left (upto i hi) (show 0 ≤ B by linarith)
    nlinarith
  have last_ : Off (4 * m + 61) (real (chunkSum (row P n) low m)) M := by
    have := (sums m le_rfl).2; rwa [← Finset.range_eq_Ico, same] at this
  -- the scale: the row weighs 1 at first, then what the kernel added up
  have E1 : E ≤ 1 := by linarith
  have cm := real_nonneg (sums m le_rfl).1
  have scale : 0 < real q ∧ B * M ≤ (1 + (E + d)) * real q ∧ |1 - real (chunkSum (row P n) low m) / real q| ≤ E + d ∧ (1 - (E + d)) * real q ≤ M₀ := by
    rcases hq with ⟨-, rfl, rfl⟩ | rfl
    · have all : M = M₀ := Finset.sum_subset (Finset.filter_subset ..) fun i hi no => by
        have h := unit i (Finset.mem_range.mp hi)
        refine le_antisymm (not_lt.mp fun lt => no (cands_mem.mpr ⟨Finset.mem_range.mp hi, ?_⟩)) (unit_real h).1
        exact (less_real (by omega) (by omega)).mpr (by rwa [real_zero])
      rw [real_one, div_one, mul_one, mul_one, all]
      exact ⟨one_pos, scale_first B1 hE d0 M0 cm d3 M1 M1' (off_dist (all ▸ last_) cm M0.le)⟩
    · obtain ⟨-, w1, w2⟩ := wt_off unit W small hm hl
      have pos : 0 < M := Finset.sum_pos (fun j hj => lt_of_lt_of_le (by positivity) (upTo_next unit hl hj).2) ⟨_, drawn ⟨0, by norm_num⟩⟩
      exact scale_later B1 hE E1 d0 Mn M0 cm MM pos w1 w2 last_.1 last_.2
  obtain ⟨q0, h1, h2, h3⟩ := scale
  have total := round_dist small hm.1 fl hl size q0 aim pick unit' fin (ρ := 1 + (E + d)) (fun i hi => (before i hi).trans h1)
    (by rw [parts]; exact (le_mul_of_one_le_left Mn B1).trans h1) drawn sub
  have come := round_off (c := K.card) k0 m0 d0 E0 hs hE' few'
  refine ⟨1 / real q, _, total, ?_, ?_⟩
  · unfold off; linarith
  · set κ := ∑ j ∈ K, real (P j) with hκ
    have κ0 : 0 ≤ κ := Finset.sum_nonneg fun j hj => nonneg j (Finset.mem_filter.mp (sub hj)).1
    have κM : κ ≤ M₀ := (Finset.sum_le_sum_of_subset_of_nonneg sub fun j hj _ => nonneg j (Finset.mem_filter.mp hj).1).trans MM
    have θ0 : 0 ≤ E + d := by linarith
    have a1 : κ / M₀ ≤ 1 := (div_le_one M0).mpr κM
    have share : κ / M₀ - (E + d) ≤ 1 / real q * κ := by
      rw [one_div_mul_eq_div, le_div_iff₀ q0]
      have e : κ / M₀ * M₀ = κ := div_mul_cancel₀ _ M0.ne'
      have h := mul_le_mul_of_nonneg_left h3 (show 0 ≤ κ / M₀ by positivity)
      have h' := mul_le_mul_of_nonneg_right a1 (mul_nonneg θ0 q0.le)
      linarith
    unfold off
    linarith

end

end Lachesis.Samp
