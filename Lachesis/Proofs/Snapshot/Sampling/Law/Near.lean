import Proofs.Snapshot.Sampling.Law.Once
import Proofs.Snapshot.Sampling.Law.Uniform
import Proofs.Snapshot.Sampling.Law.Chunk

/-!
# How often a round draws each token

Of the `2 ^ 32` numbers, those whose target lies below a float `v` are `v / q` of all, a last place more or less (`below_near`). So the numbers that
draw a token are as many as the length between two running sums says, and those lengths are the tokens' weights as near as `chunk_walk` says. All
together: `round_near_`.
-/
namespace Lachesis.Samp
open Targets.FiTopkToppSampling Lachesis.Float

set_option maxRecDepth 4096

/-- A sum over whole chunks, chunk by chunk. -/
theorem sum_chunks (f : Nat → ℝ) (m : Nat) : ∑ j ∈ Finset.range (4096 * m), f j = ∑ i ∈ Finset.range m, ∑ l ∈ Finset.range 4096, f (4096 * i + l) := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ (fun i => ∑ l ∈ Finset.range 4096, f (4096 * i + l)) m]

section
variable {R : Nat → Nat} {x i : Nat}

theorem chunkSum_mono : Monotone (chunkSum R x) := monotone_nat_of_le_succ fun i => by
  have := fadd_mono (chunkSum_pos (R := R) (x := x) i) .zero (chunkSum_pos i) (whole_pos (f := own R x i)) le_rfl (Nat.zero_le _)
  rwa [fadd_zero (chunkSum_pos i)] at this

theorem top_mono : Monotone (top R x i) := monotone_nat_of_le_succ fun l => by
  rw [top.eq_2]; split <;> [exact le_max_left ..; exact le_rfl]

end

/-! ## The numbers below a sum -/

/-- The numbers whose target `u r` is below `v`, a part of all. -/
noncomputable def below (u : Fin (2 ^ 32) → Nat) (v : Nat) : ℝ := (Finset.univ.filter fun r => Less (u r) v = true).card / (2 ^ 32 : Nat)

/-- What the target's roundings and the numbers' grain come to. -/
noncomputable def grain : ℝ := base ^ 3 - 1 + 1 / 2 ^ 32

section
variable {q : Nat} {u : Fin (2 ^ 32) → Nat} (hq : Pos q ∧ q < 0x7F800000 ∧ real q ≤ 2 ^ 40) (q0 : 0 < real q) (aim : ∀ r : Fin (2 ^ 32), Aim r q (u r))
include hq aim

theorem aim_pos (r : Fin (2 ^ 32)) : Pos (u r) := by
  obtain ⟨g, ⟨pg, only⟩, -⟩ := target_of_gives r hq.1
  exact (only _).mp (aim r) ▸ pg

include q0

/-- **The numbers below `v` are `v / q` of all.** -/
theorem below_near {v : Nat} (hv : Pos v) (fv : v < 0x7F800000) : |below u v - min (real v / real q) 1| ≤ grain := by
  have v0 := real_nonneg fv
  have b3 := base_one 3
  have b30 : 0 < base ^ 3 := by linarith
  have ratio : 0 ≤ real v / real q := by positivity
  have near := fun r : Fin (2 ^ 32) => target_near r.isLt hq.1 hq.2.1 hq.2.2 (aim r).target
  have frac : ∀ r : Fin (2 ^ 32), fraction r = ((r : ℕ) + 1 / 2 : ℝ) / (2 ^ 32 : Nat) := fun r => by unfold fraction; norm_num
  have up := part_le (N := 2 ^ 32) (a := 0) (b := base ^ 3 * (real v / real q)) (S := Finset.univ.filter fun r => Less (u r) v = true) (by positivity) fun r hr => by
    have less := (less_real (near r).1 fv).mp (Finset.mem_filter.mp hr).2
    refine ⟨by positivity, ?_⟩
    rw [← frac, ← mul_div_assoc, le_div_iff₀ q0, mul_comm]
    rcases (near r).2 with ⟨z, h⟩ | h
    · rw [z] at less
      have := (real_split hv fv).resolve_left less.ne'
      have b23 : base ^ 2 ≤ base ^ 3 := pow_le_pow_right₀ (by norm_num [base]) (by omega)
      exact h.trans (mul_le_mul b23 this (by positivity) b30.le)
    · exact h.2.trans (mul_le_mul_of_nonneg_left less.le b30.le)
  have all : below u v ≤ 1 := by
    refine (div_le_one (by norm_num)).mpr ?_
    exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
  have down := le_part (N := 2 ^ 32) (a := 0) (b := min (real v / real q / base ^ 3) 1) (S := Finset.univ.filter fun r => Less (u r) v = true) le_rfl
    (min_le_right ..) fun r _ h => by
    rw [← frac] at h
    have h := lt_of_lt_of_le h (min_le_left ..)
    rw [div_div, lt_div_iff₀ (by positivity)] at h
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (less_real (near r).1 fv).mpr ?_⟩
    have f0 := (fraction_unit r.isLt).1
    rcases (near r).2 with ⟨z, -⟩ | near
    · rw [z]; exact lt_of_le_of_lt (by positivity) h
    · exact near.1.trans_lt (by linarith)
  change _ ≤ below u v at down
  change below u v ≤ _ at up
  unfold grain
  push_cast at up down
  generalize real v / real q = z at *
  have low : min z 1 - (base ^ 3 - 1) ≤ min (z / base ^ 3) 1 := by
    refine le_min ?_ (by linarith [min_le_right z 1])
    rw [le_div_iff₀ b30]
    have h1 := min_le_left z 1
    have h2 := min_le_right z 1
    have h3 : 0 ≤ min z 1 := le_min ratio zero_le_one
    nlinarith
  refine abs_le.mpr ⟨by linarith, ?_⟩
  rcases le_total z 1 with h | h
  · rw [min_eq_left h]; nlinarith
  · rw [min_eq_right h]; have : (0 : ℝ) ≤ 1 / 2 ^ 32 := by positivity
    linarith

omit q0 in
/-- Those below `v'` and not below `v ≤ v'`. -/
theorem between {v v' : Nat} (hv : Pos v) (hv' : Pos v') (le : v ≤ v') :
    ((Finset.univ.filter fun r => Less (u r) v = false ∧ Less (u r) v' = true).card : ℝ) / (2 ^ 32 : Nat) = below u v' - below u v := by
  unfold below
  rw [← sub_div]; congr 1
  have sub : (Finset.univ.filter fun r => Less (u r) v = true) ⊆ Finset.univ.filter fun r => Less (u r) v' = true := fun r hr => by
    have := (less_iff (aim_pos hq aim r) hv).mp (Finset.mem_filter.mp hr).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (less_iff (aim_pos hq aim r) hv').mpr (by omega)⟩
  rw [← Nat.cast_sub (Finset.card_le_card sub), ← Finset.card_sdiff_of_subset sub]
  refine congrArg (fun S : Finset (Fin (2 ^ 32)) => (S.card : ℝ)) (Finset.ext fun r => ?_)
  rw [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_filter, Finset.mem_filter, ← Bool.not_eq_true]
  exact ⟨fun h => ⟨⟨h.1, h.2.2⟩, fun h' => h.2.1 h'.2⟩, fun h => ⟨h.1.1, fun h' => h.2 ⟨h.1.1, h'⟩, h.1.2⟩⟩

end

/-! ## Three facts of real numbers -/

theorem cut_step {a b g : ℝ} (h : a ≤ b) : min (min b g) 1 - min (min a g) 1 ≤ b - a := by
  rcases min_cases b g with ⟨e, _⟩ | ⟨e, _⟩ <;> rcases min_cases a g with ⟨e', _⟩ | ⟨e', _⟩ <;> rw [e, e'] <;>
    rcases min_cases b 1 with ⟨f, _⟩ | ⟨f, _⟩ <;> rcases min_cases a 1 with ⟨f', _⟩ | ⟨f', _⟩ <;>
      rcases min_cases g 1 with ⟨f'', _⟩ | ⟨f'', _⟩ <;> simp only [f, f', f''] <;> linarith

theorem cut_chunk {a a' b : ℝ} (h : a ≤ a') (h' : a ≤ b) :
    b - a - 2 * (min (min b a') 1 - min (min a a') 1) ≤ a' - a - 2 * (min a' 1 - min a 1) + |b - a'| := by
  rw [min_eq_left h]
  have h1 := le_abs_self (b - a')
  have h2 := neg_abs_le (b - a')
  rcases min_cases b a' with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;>
    rcases min_cases b 1 with ⟨f, _⟩ | ⟨f, _⟩ <;> rcases min_cases a 1 with ⟨f', _⟩ | ⟨f', _⟩ <;>
      rcases min_cases a' 1 with ⟨f'', _⟩ | ⟨f'', _⟩ <;> simp only [f, f', f''] <;> linarith

theorem cut_all (a : ℝ) : 1 + a - 2 * min a 1 = |1 - a| := by
  rcases le_total a 1 with h | h
  · rw [min_eq_left h, abs_of_nonneg (by linarith)]; ring
  · rw [min_eq_right h, abs_of_nonpos (by linarith)]; ring

theorem real_min {a b : Nat} (ha : Pos a) (hb : Pos b) (fa : a < 0x7F800000) (fb : b < 0x7F800000) : real (min a b) = min (real a) (real b) := by
  rcases le_total a b with h | h
  · rw [min_eq_left h, min_eq_left ((real_le ha hb fa fb).mpr h)]
  · rw [min_eq_right h, min_eq_right ((real_le hb ha fb fa).mpr h)]

/-- A sum over some tokens of the first `m` chunks, chunk by chunk. -/
theorem sum_in {K : Finset Nat} {m : Nat} (h : ∀ j ∈ K, j < 4096 * m) (f : Nat → ℝ) :
    ∑ j ∈ K, f j = ∑ i ∈ Finset.range m, ∑ l ∈ Finset.range 4096 with 4096 * i + l ∈ K, f (4096 * i + l) := by
  have := sum_chunks (fun j => if j ∈ K then f j else 0) m
  rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr fun j hj => Finset.mem_range.mpr (h j hj)] at this
  rw [this]
  exact Finset.sum_congr rfl fun i _ => (Finset.sum_filter ..).symm

/-! ## A round's counts -/

section
variable {P : Nat → Nat} {n m low q : Nat} {u y : Fin (2 ^ 32) → Nat} (small : n < 2 ^ 31) (hm : n ≤ 4096 * m)
  (floats : ∀ j, row P n j < 2 ^ 32) (hl : Pos low) (hq : Pos q ∧ q < 0x7F800000 ∧ real q ≤ 2 ^ 40) (q0 : 0 < real q)
  (aim : ∀ r : Fin (2 ^ 32), Aim r q (u r)) (pick : ∀ r, Passed P n low (u r) (some (y r)))
include small hl hq aim pick

/-- **A number whose target lies between a token's running sum and all before** draws that token. -/
theorem own_pick {i l : Nat} {r : Fin (2 ^ 32)} (hc : Less low (row P n (4096 * i + l)) = true) (hl' : l < 4096)
    (h1 : Less (u r) (top (row P n) low i l) = false) (h2 : Less (u r) (top (row P n) low i (l + 1)) = true)
    (h3 : Less (u r) (chunkSum (row P n) low (i + 1)) = true) : y r = 4096 * i + l := by
  have pu := aim_pos hq aim r
  have lt := lt_of_less hl hc
  obtain ⟨s, only⟩ := passed_one (P := P) small hl (u r)
  have one := (only _).mp (pick r)
  suffices Passed P n low (u r) (some (4096 * i + l)) from Option.some.inj (one.trans ((only _).mp this).symm)
  rw [← Bool.not_eq_true, less_iff pu (top_pos_ l), not_lt] at h1
  rw [less_iff pu (top_pos_ _), top.eq_2, ite_eq_left hc] at h2
  have pr : ∀ j, Pos (running (row P n) low i j) := fun j => fadd_pos ..
  refine .inr ⟨i, 4096 * i + l, 0, by omega, fun i' hi => ?_, .inl h3, .inr ⟨h3, .inr ⟨⟨Finset.mem_Ico.mpr (by omega), ?_⟩, fun j hj less => ?_⟩⟩,
    fun e => by omega, by unfold said; rw [ite_eq_right (by omega)]⟩
  · rw [← Bool.not_eq_true, less_iff pu (chunkSum_pos _), not_lt]
    exact (chunkSum_mono (show i' + 1 ≤ i by omega)).trans ((top_mono (R := row P n) (x := low) (i := i) (Nat.zero_le l)).trans h1)
  · beta_reduce; rw [hc, Bool.and_true, less_iff pu (pr _)]
    exact (lt_max_iff.mp h2).resolve_left (by omega)
  · by_contra flag
    beta_reduce at flag
    rw [Bool.not_eq_false, Bool.and_eq_true_iff, less_iff pu (pr _)] at flag
    obtain ⟨l', rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_Ico.mp hj).1
    have step : running (row P n) low i (4096 * i + l') ≤ top (row P n) low i (l' + 1) := by rw [top.eq_2, ite_eq_left flag.2]; exact le_max_right ..
    have := top_mono (R := row P n) (x := low) (i := i) (show l' + 1 ≤ l by omega)
    omega

include hm floats q0
/-- **A round's tokens, against their weights over `q`**, all together. -/
theorem round_dist (unit : ∀ i < m, Units (row P n) (chunk i)) (fin : ∀ i ≤ m, chunkSum (row P n) low i < 0x7F800000 ∧ real (chunkSum (row P n) low i) ≤ 2 ^ 119)
    {ρ : ℝ} (hρ : ∀ i < m, real (chunkSum (row P n) low i) + mass (row P n) low (chunk i) ≤ ρ * real q)
    (hM : ∑ i ∈ Finset.range m, mass (row P n) low (chunk i) ≤ ρ * real q) (drawn : ∀ r, y r ∈ cands P n low) {K : Finset Nat} (sub : K ⊆ cands P n low) :
    ∑ j ∈ K, |((Finset.univ.filter fun r => y r = j).card : ℝ) / (2 ^ 32 : Nat) - 1 / real q * real (P j)| ≤
      2 * (grain + last * ρ) * (K.card + m) + (vary + (base ^ 65 - 1)) * ρ + |1 - real (chunkSum (row P n) low m) / real q| := by
  set R := row P n with hR
  set Q := real q with hQ
  set c := fun j => ((Finset.univ.filter fun r => y r = j).card : ℝ) / (2 ^ 32 : Nat) with hc
  have cp := chunkSum_pos (R := R) (x := low)
  have tp := fun i l => top_pos_ (R := R) (x := low) (i := i) l
  have mem : ∀ j, j ∈ cands P n low ↔ Less low (R j) = true := fun j => by
    rw [cands_mem]
    exact ⟨fun h => by rw [hR, row, ite_eq_left h.1]; exact h.2, fun h => by have lt := lt_of_less hl h; rw [hR, row, ite_eq_left lt] at h; exact ⟨lt, h⟩⟩
  have inside : ∀ j ∈ cands P n low, j < 4096 * m := fun j hj => (cands_mem.mp hj).1.trans_le hm
  -- the numbers between two running sums, below the chunk's weight
  let U : Nat → Nat → ℝ := fun i l => below u (min (top R low i l) (chunkSum R low (i + 1)))
  let o : Nat → ℝ := fun j => U (j / 4096) (j % 4096 + 1) - U (j / 4096) (j % 4096)
  have at_ : ∀ i l, l < 4096 → (4096 * i + l) / 4096 = i ∧ (4096 * i + l) % 4096 = l := fun i l h => by omega
  have mp : ∀ i l, Pos (min (top R low i l) (chunkSum R low (i + 1))) := fun i l => by
    rcases min_choice (top R low i l) (chunkSum R low (i + 1)) with e | e <;> rw [e] <;> [exact tp i l; exact cp _]
  have grow : ∀ i l, top R low i l ≤ top R low i (l + 1) := fun i l => top_mono l.le_succ
  have less : ∀ j ∈ cands P n low, o j ≤ c j := fun j hj => by
    have := between hq aim (mp (j / 4096) (j % 4096)) (mp (j / 4096) (j % 4096 + 1)) (min_le_min_right _ (grow ..))
    refine this.symm.trans_le (div_le_div_of_nonneg_right (Nat.cast_le.mpr (Finset.card_le_card fun r hr => ?_)) (by positivity))
    obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hr).2
    have pu := aim_pos hq aim r
    rw [less_iff pu (mp ..), lt_min_iff] at h2
    rw [← Bool.not_eq_true, less_iff pu (mp ..), not_lt] at h1
    have e := Nat.div_add_mod j 4096
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, (own_pick small hl hq aim pick (i := j / 4096) (l := j % 4096) (by rw [e]; exact (mem j).mp hj) (Nat.mod_lt _ (by omega))
      ?_ ((less_iff pu (tp ..)).mpr h2.1) ((less_iff pu (cp _)).mpr h2.2)).trans e⟩
    rw [← Bool.not_eq_true, less_iff pu (tp ..), not_lt]
    omega
  have zero : ∀ i l, l < 4096 → 4096 * i + l ∉ cands P n low → U i (l + 1) - U i l = 0 := fun i l _ no => by
    rw [mem] at no; simp only [U]; rw [top.eq_2, ite_eq_right no, sub_self]
  have ones : ∑ j ∈ cands P n low, c j = 1 := by
    rw [← part_sum, Finset.filter_true_of_mem fun r _ => drawn r, Finset.card_univ, Fintype.card_fin]
    exact div_self (by norm_num)
  have owns : ∑ j ∈ cands P n low, o j = ∑ i ∈ Finset.range m, (U i 4096 - U i 0) := by
    rw [sum_in inside]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_range_sub (U i) 4096, Finset.sum_filter]
    refine Finset.sum_congr rfl fun l hl => ?_
    have hl := Finset.mem_range.mp hl
    split
    · simp only [o, at_ i l hl]
    · next no => exact (zero i l hl no).symm
  -- as lengths
  let T : Nat → Nat → ℝ := fun i l => real (top R low i l) / Q
  let G : Nat → ℝ := fun i => real (chunkSum R low i) / Q
  let z : Nat → Nat → ℝ := fun i l => min (min (T i l) (G (i + 1))) 1
  let k : Nat → ℝ := fun i => ((Finset.range 4096).filter fun l => 4096 * i + l ∈ K).card
  have last0 : 0 ≤ last := by
    have := base_one 67; have : (0 : ℝ) < base - 1 := by norm_num [base]
    unfold last; positivity
  have each : ∀ i ∈ Finset.range m, ∑ l ∈ Finset.range 4096 with 4096 * i + l ∈ K, |o (4096 * i + l) - 1 / Q * real (P (4096 * i + l))| - (U i 4096 - U i 0) ≤
      2 * (grain + last * ρ) * (k i + 1) + (vary + (base ^ 65 - 1)) * (mass R low (chunk i) / Q) + (G (i + 1) - G i - 2 * (min (G (i + 1)) 1 - min (G i) 1)) := by
    intro i hi
    have hi := Finset.mem_range.mp hi
    obtain ⟨fins, f', w⟩ := chunk_walk floats hl (unit i hi) (fin i hi.le).1 (fin i hi.le).2 (fun l => 4096 * i + l ∈ K) fun l h => (mem _).mp (sub h)
    have near : ∀ l ≤ 4096, |U i l - z i l| ≤ grain := fun l hl' => by
      have := below_near hq q0 aim (mp i l) ((min_le_left ..).trans_lt (fins l hl'))
      rwa [real_min (tp ..) (cp _) (fins l hl') f', ← min_div_div_right q0.le] at this
    have steps : ∀ l, T i l ≤ T i (l + 1) ∨ 4096 ≤ l := fun l => by
      by_cases h : l < 4096
      · exact .inl (div_le_div_of_nonneg_right ((real_le (tp ..) (tp ..) (fins l h.le) (fins _ h)).mpr (grow ..)) q0.le)
      · exact .inr (by omega)
    have one : ∀ l ∈ (Finset.range 4096).filter fun l => 4096 * i + l ∈ K, |o (4096 * i + l) - 1 / Q * real (P (4096 * i + l))| ≤
        2 * grain + |real (top R low i (l + 1)) - real (top R low i l) - real (adds R low (4096 * i + l))| / Q + (T i (l + 1) - T i l - (z i (l + 1) - z i l)) := by
      intro l h
      obtain ⟨hl', hK⟩ := Finset.mem_filter.mp h
      have hl' := Finset.mem_range.mp hl'
      have n1 := abs_le.mp (near l hl'.le)
      have n2 := abs_le.mp (near (l + 1) hl')
      have cut := cut_step (g := G (i + 1)) ((steps l).resolve_right (by omega))
      have w' : real (adds R low (4096 * i + l)) = real (P (4096 * i + l)) := by
        rw [adds, ite_eq_left ((mem _).mp (sub hK)), hR, row, ite_eq_left (cands_mem.mp (sub hK)).1]
      have e : |real (top R low i (l + 1)) - real (top R low i l) - real (adds R low (4096 * i + l))| / Q = |T i (l + 1) - T i l - 1 / Q * real (P (4096 * i + l))| := by
        rw [w', ← abs_of_pos q0, ← abs_div, abs_of_pos q0]; congr 1; simp only [T]; ring
      rw [e]
      simp only [o, at_ i l hl']
      have a1 := neg_abs_le (T i (l + 1) - T i l - 1 / Q * real (P (4096 * i + l)))
      have a2 := le_abs_self (T i (l + 1) - T i l - 1 / Q * real (P (4096 * i + l)))
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    have rest : ∑ l ∈ Finset.range 4096 with 4096 * i + l ∈ K, (T i (l + 1) - T i l - (z i (l + 1) - z i l)) ≤ T i 4096 - T i 0 - (z i 4096 - z i 0) := by
      rw [← Finset.sum_range_sub (T i) 4096, ← Finset.sum_range_sub (z i) 4096, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset ..) fun l h _ => ?_
      linarith [cut_step (g := G (i + 1)) ((steps l).resolve_right (by have := Finset.mem_range.mp h; omega))]
    have sum := Finset.sum_le_sum one
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.sum_div] at sum
    have cut := cut_chunk (a := T i 0) (a' := G (i + 1)) (b := T i 4096)
      (div_le_div_of_nonneg_right ((real_le (cp _) (cp _) (fin i hi.le).1 f').mpr (chunkSum_mono i.le_succ)) q0.le)
      (div_le_div_of_nonneg_right ((real_le (tp ..) (tp ..) (fins 0 (by omega)) (fins _ le_rfl)).mpr (top_mono (Nat.zero_le _))) q0.le)
    have n1 := abs_le.mp (near 0 (by omega))
    have n2 := abs_le.mp (near 4096 le_rfl)
    have walk' := div_le_div_of_nonneg_right w q0.le
    have e : |T i 4096 - G (i + 1)| = |real (top R low i 4096) - real (chunkSum R low (i + 1))| / Q := by
      rw [← sub_div, abs_div, abs_of_pos q0]
    have k0 : 0 ≤ k i := Nat.cast_nonneg _
    have size : (2 * (last * (real (chunkSum R low i) + mass R low (chunk i))) * k i + (vary + (base ^ 65 - 1)) * mass R low (chunk i) +
        2 * (last * (real (chunkSum R low i) + mass R low (chunk i)))) / Q ≤ 2 * (last * ρ) * (k i + 1) + (vary + (base ^ 65 - 1)) * (mass R low (chunk i) / Q) := by
      have h := (div_le_iff₀ q0).mpr (hρ i hi)
      have h := mul_le_mul_of_nonneg_left h (mul_nonneg last0 (show 0 ≤ k i + 1 by linarith))
      rw [show ∀ s : ℝ, (2 * (last * s) * k i + (vary + (base ^ 65 - 1)) * mass R low (chunk i) + 2 * (last * s)) / Q =
        2 * (last * (k i + 1) * (s / Q)) + (vary + (base ^ 65 - 1)) * (mass R low (chunk i) / Q) by intro s; ring]
      linarith
    have walk' := (add_div _ _ Q).symm.trans_le (walk'.trans size)
    have T0 : T i 0 = G i := rfl
    simp only [z, k] at sum rest n1 n2 walk' ⊢
    rw [e] at cut
    simp only [T0] at cut rest n1
    linarith
  -- all chunks
  have total := Finset.sum_le_sum each
  have G0 : G 0 = 0 := by simp only [G, chunkSum, real_zero, zero_div]
  have ends : ∑ i ∈ Finset.range m, (G (i + 1) - G i - 2 * (min (G (i + 1)) 1 - min (G i) 1)) = G m - 2 * min (G m) 1 := by
    have := Finset.sum_range_sub (fun i => G i - 2 * min (G i) 1) m
    rw [G0, min_eq_left zero_le_one] at this
    exact (Finset.sum_congr rfl fun i _ => by ring).trans (this.trans (by ring))
  have few : ∑ i ∈ Finset.range m, k i = K.card := by
    have := sum_in (fun j hj => inside j (sub hj)) fun _ => 1
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at this
    exact this.symm
  have masses : ∑ i ∈ Finset.range m, mass R low (chunk i) / Q ≤ ρ := by rw [← Finset.sum_div]; exact (div_le_iff₀ q0).mpr hM
  have gone : ∑ j ∈ K, (c j - o j) ≤ 1 - ∑ i ∈ Finset.range m, (U i 4096 - U i 0) := by
    rw [← owns, ← ones, ← Finset.sum_sub_distrib]
    exact Finset.sum_le_sum_of_subset_of_nonneg sub fun j hj _ => sub_nonneg.mpr (less j hj)
  have near : ∑ j ∈ K, |c j - 1 / Q * real (P j)| ≤ ∑ j ∈ K, (c j - o j) + ∑ j ∈ K, |o j - 1 / Q * real (P j)| := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun j hj => ?_
    have h1 := less j (sub hj)
    have h2 := neg_abs_le (o j - 1 / Q * real (P j))
    have h3 := le_abs_self (o j - 1 / Q * real (P j))
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  rw [sum_in (fun j hj => inside j (sub hj)) fun j => |o j - 1 / Q * real (P j)|] at near
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_add_distrib, few,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, ends] at total
  have cut := cut_all (G m)
  have var0 : 0 ≤ vary + (base ^ 65 - 1) := by
    have := base_one 65; have := base_one 34; have := base_one 3; have : (0 : ℝ) < base - 1 := by norm_num [base]
    unfold vary; have : 0 ≤ (base - 1) * base ^ 65 := by positivity
    linarith
  have := mul_le_mul_of_nonneg_left masses var0
  change ∑ j ∈ K, |c j - 1 / Q * real (P j)| ≤ 2 * (grain + last * ρ) * (K.card + m) + (vary + (base ^ 65 - 1)) * ρ + |1 - G m|
  beta_reduce at near
  linarith

end

end Lachesis.Samp
