import Proofs.Snapshot.Sampling.Trees.Running
import Proofs.Snapshot.Sampling.Law.Walk

/-!
# A chunk's running sums, against the exact ones

What all tokens of a chunk share, the weight of the chunks before, does not blur the lengths between their running sums; what the threads
of a warp share, the warps before, does so 32 times a chunk; and what a thread's four tokens share, the threads before, 1024 times
(`strayed_vary`). So the lengths of a chunk are off, all together, by a small part of the chunk's weight, and two last places a token (`chunk_walk`).
-/
namespace Lachesis.Samp
open Targets.FiTopkToppSampling Lachesis.Float

set_option maxRecDepth 4096

theorem off_dist {N : Nat} {r s : ℝ} (h : Off N r s) (r0 : 0 ≤ r) (s0 : 0 ≤ s) : |r - s| ≤ (base ^ N - 1) * s := by
  have b := base_one N
  obtain ⟨h1, h2⟩ := h
  refine abs_le.mpr ⟨?_, by linarith⟩
  generalize base ^ N = g at *
  rcases le_total g 2 with h | h
  · have := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 2 - g by linarith)
    nlinarith [mul_nonneg r0 (sq_nonneg (g - 1))]
  · nlinarith

section
variable {R : Nat → Nat} {x i k v N : Nat} {S T : Finset Nat}

/-- Where the tokens of `S` are read bounds the additions. -/
theorem depth_in {L W O : Finset Nat} (h : ∀ j ∈ S, lane j ∈ L ∧ warp j ∈ W ∧ slot j ∈ O) : depth S ≤ L.card + W.card + O.card - 3 := by
  have a := Finset.card_le_card (Finset.image_subset_iff.mpr fun j hj => (h j hj).1)
  have b := Finset.card_le_card (Finset.image_subset_iff.mpr fun j hj => (h j hj).2.1)
  have c := Finset.card_le_card (Finset.image_subset_iff.mpr fun j hj => (h j hj).2.2)
  unfold depth; omega

theorem mass_mono (all : Units R T) (h : S ⊆ T) : mass R x S ≤ mass R x T :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset_filter _ h) fun j hj _ => (unit_real (all j (Finset.mem_filter.mp hj).1).2).1

/-- A float sum's distance from the exact one. -/
theorem weigh_dist (h : WeighBy R x k S v) (all : Units R S) (d : depth S + k ≤ N) :
    v < 0x7F800000 ∧ |real v - mass R x S| ≤ (base ^ N - 1) * mass R x S ∧ real v ≤ base ^ N * mass R x S := by
  obtain ⟨fin, off⟩ := h.2.2 all
  have m := mass_nonneg (x := x) all
  have off := off.more (real_nonneg fin) m d
  exact ⟨fin, off_dist off (real_nonneg fin) m, off.1⟩

/-- One addition's distance. -/
theorem fadd_dist {a b : Nat} (ha : Pos a) (hb : Pos b) (fa : a < 0x7F800000) (fb : b < 0x7F800000) (small : real a + real b ≤ 2 ^ 120) :
    fadd a b < 0x7F800000 ∧ |real (fadd a b) - (real a + real b)| ≤ (base - 1) * (real a + real b) := by
  obtain ⟨fin, off⟩ := fadd_off ha hb fa fb small
  have := off_dist off (real_nonneg fin) (add_nonneg (real_nonneg fa) (real_nonneg fb))
  rw [pow_one] at this
  exact ⟨fin, this⟩

section
variable (floats : ∀ j, R j < 2 ^ 32) (hx : Pos x) (all : Units R (chunk i))
include floats hx all

omit floats hx in
theorem units_share (a b : Nat) : Units R (share (chunk i) a b) := fun j hj => all j (Finset.mem_filter.mp hj).1

/-- The weight of the warps before `w` is off by `behind w`. -/
noncomputable def behind (R : Nat → Nat) (x i w : Nat) : ℝ := real (exclusive (warpSum R x i) w) - mass R x (share (chunk i) 0 (32 * w))

/-- **What lies before a thread** is off by what the warps before are, and a little more. -/
theorem before_near {t : Nat} (ht : t < 1024) : chunkBefore R x i t < 0x7F800000 ∧ real (chunkBefore R x i t) ≤ base ^ 66 * mass R x (share (chunk i) 0 t) ∧
    |real (chunkBefore R x i t) - mass R x (share (chunk i) 0 t) - behind R x i (t / 32)| ≤ (base - 1) * base ^ 65 * mass R x (chunk i) +
      (base ^ 34 - 1) * mass R x (share (chunk i) (32 * (t / 32)) (32 * (t / 32 + 1))) := by
  obtain ⟨lanes, warps⟩ := before_weigh floats hx i ht
  have ids : ∀ {a b}, ∀ j ∈ share (chunk i) a b, slot j ∈ Finset.Ico (4 * i) (4 * i + 4) := fun j hj => by
    have := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1; simp only [Finset.mem_Ico, slot]; omega
  have d1 : depth (share (chunk i) (32 * (t / 32)) t) ≤ 34 := (depth_in (L := Finset.range 32) (W := {t / 32}) (O := Finset.Ico (4 * i) (4 * i + 4))
    fun j hj => ⟨Finset.mem_range.mpr (by unfold lane; omega), Finset.mem_singleton.mpr (by have := (Finset.mem_filter.mp hj).2; unfold warp; omega), ids j hj⟩).trans
      (by simp)
  have d2 : depth (share (chunk i) (32 * 0) (32 * (t / 32))) ≤ 65 := (depth_in (L := Finset.range 32) (W := Finset.range 32) (O := Finset.Ico (4 * i) (4 * i + 4))
    fun j hj => ⟨Finset.mem_range.mpr (by unfold lane; omega), Finset.mem_range.mpr (by unfold warp; omega), ids j hj⟩).trans (by simp)
  obtain ⟨f1, n1, u1⟩ := weigh_dist (N := 34) lanes (units_share all _ _) d1
  obtain ⟨f2, n2, u2⟩ := weigh_dist (N := 65) warps (units_share all _ _) d2
  have split : mass R x (share (chunk i) 0 t) = mass R x (share (chunk i) (32 * 0) (32 * (t / 32))) + mass R x (share (chunk i) (32 * (t / 32)) t) := by
    rw [← mass_union (P := R) (x := x) (S := share (chunk i) (32 * 0) (32 * (t / 32))) (T := share (chunk i) (32 * (t / 32)) t)
      (Finset.disjoint_filter.mpr fun j _ h h' => by omega)]
    congr 1
    ext j; simp only [share, Finset.mem_union, Finset.mem_filter, ← and_or_left]; exact and_congr_right fun _ => by omega
  have m1 := mass_nonneg (x := x) (units_share all (32 * (t / 32)) t)
  have m2 := mass_nonneg (x := x) (units_share all (32 * 0) (32 * (t / 32)))
  have less := mass_mono (x := x) all (show share (chunk i) 0 t ⊆ chunk i from Finset.filter_subset ..)
  have more := mass_mono (x := x) (units_share all (32 * (t / 32)) (32 * (t / 32 + 1)))
    (show share (chunk i) (32 * (t / 32)) t ⊆ share (chunk i) (32 * (t / 32)) (32 * (t / 32 + 1)) from Finset.monotone_filter_right _ fun j _ h => ⟨h.1, by omega⟩)
  have cap := (mass_le (x := x) all)
  have b34 : base ^ 34 ≤ base ^ 65 := pow_le_pow_right₀ (by norm_num [base]) (by omega)
  have b65 : base ^ 65 ≤ 2 := (base_pow (by omega)).trans (by norm_num)
  have one34 := base_one 34
  have one65 := base_one 65
  have sum : real (exclusive (four R x i) t) + real (exclusive (warpSum R x i) (t / 32)) ≤ base ^ 65 * mass R x (share (chunk i) 0 t) := by
    rw [split]; nlinarith
  obtain ⟨fin, n⟩ := fadd_dist (exclusive_pos (four_pos floats hx i) t) (exclusive_pos (warpSum_pos floats hx i) (t / 32)) f1 f2 (sum.trans (by nlinarith))
  rw [show fadd _ _ = chunkBefore R x i t from rfl] at fin n
  have e1 : (0 : ℝ) < base - 1 := by norm_num [base]
  refine ⟨fin, ?_, ?_⟩
  · rw [pow_succ']; have := (abs_le.mp n).2; nlinarith
  · have step : (base - 1) * (real (exclusive (four R x i) t) + real (exclusive (warpSum R x i) (t / 32))) ≤ (base - 1) * base ^ 65 * mass R x (chunk i) := by
      rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (sum.trans (mul_le_mul_of_nonneg_left less (by linarith))) e1.le
    have lane_ : (base ^ 34 - 1) * mass R x (share (chunk i) (32 * (t / 32)) t) ≤ (base ^ 34 - 1) * mass R x (share (chunk i) (32 * (t / 32)) (32 * (t / 32 + 1))) :=
      mul_le_mul_of_nonneg_left more (by linarith)
    rw [behind, split]
    obtain ⟨p1, p2⟩ := abs_le.mp n
    obtain ⟨q1, q2⟩ := abs_le.mp n1
    exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem behind_near {w : Nat} (hw : w < 32) : |behind R x i w| ≤ (base ^ 65 - 1) * mass R x (chunk i) := by
  obtain ⟨-, warps⟩ := before_weigh floats hx i (show 32 * w < 1024 by omega)
  rw [show 32 * w / 32 = w by omega] at warps
  have d : depth (share (chunk i) (32 * 0) (32 * w)) ≤ 65 := (depth_in (L := Finset.range 32) (W := Finset.range 32) (O := Finset.Ico (4 * i) (4 * i + 4))
    fun j hj => ⟨Finset.mem_range.mpr (by unfold lane; omega), Finset.mem_range.mpr (by unfold warp; omega), by
      have := Finset.mem_Ico.mp (Finset.mem_filter.mp hj).1; simp only [Finset.mem_Ico, slot]; omega⟩).trans (by simp)
  obtain ⟨-, n, -⟩ := weigh_dist (N := 65) warps (units_share all _ _) d
  exact n.trans (mul_le_mul_of_nonneg_left (mass_mono all (Finset.filter_subset ..)) (by linarith [base_one 65]))

omit floats hx all in
/-- The weights of the chunk's parts of `k` threads. -/
theorem share_sum {k L : Nat} (h : k * L = 1024) : ∑ w ∈ Finset.range L, mass R x (share (chunk i) (k * w) (k * (w + 1))) = mass R x (chunk i) := by
  have hk : 0 < k := Nat.pos_of_ne_zero (by rintro rfl; omega)
  unfold mass
  rw [← Finset.sum_fiberwise_of_maps_to (s := over R x (chunk i)) (t := Finset.range L) (g := fun j => j / 4 % 1024 / k) fun j _ =>
    Finset.mem_range.mpr ((Nat.div_lt_iff_lt_mul hk).mpr (by rw [Nat.mul_comm, h]; omega))]
  have at_ : ∀ {t w}, t / k = w ↔ k * w ≤ t ∧ t < k * (w + 1) := fun {t w} => by rw [Nat.div_eq_iff hk, Nat.mul_comm w, Nat.mul_succ]; omega
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr (Finset.ext fun j => ?_) fun _ _ => rfl
  constructor <;> intro h
  · obtain ⟨h1, h4⟩ := Finset.mem_filter.mp h
    obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h1
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h1, h4⟩, at_.mpr h2⟩
  · obtain ⟨h1, h2⟩ := Finset.mem_filter.mp h
    obtain ⟨h1, h4⟩ := Finset.mem_filter.mp h1
    exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨h1, at_.mp h2⟩, h4⟩

/-- A thread's own sum, up to its token `l` of the chunk, is off by `mine l`. -/
noncomputable def mine (R : Nat → Nat) (x i l : Nat) : ℝ :=
  real (runs R x i (l / 4) (l % 4)) - mass R x (Finset.Ico (4096 * i + 4 * (l / 4)) (4096 * i + (l + 1)))

theorem mine_near {l : Nat} (hl : l < 4096) : runs R x i (l / 4) (l % 4) < 0x7F800000 ∧
    |mine R x i l| ≤ (base ^ 3 - 1) * mass R x (share (chunk i) (1 * (l / 4)) (1 * (l / 4 + 1))) ∧
    real (runs R x i (l / 4) (l % 4)) ≤ base ^ 3 * mass R x (Finset.Ico (4096 * i + 4 * (l / 4)) (4096 * i + (l + 1))) := by
  have h := runs_part floats hx i (l / 4) (show l % 4 < 4 by omega)
  rw [show 4096 * i + 4 * (l / 4) + (l % 4 + 1) = 4096 * i + (l + 1) by omega] at h
  have d : depth (Finset.Ico (4096 * i + 4 * (l / 4)) (4096 * i + (l + 1))) ≤ 3 := (depth_in (L := {l / 4 % 32}) (W := {l / 4 / 32}) (O := Finset.Ico (4 * i) (4 * i + 4))
    fun j hj => by
      have := Finset.mem_Ico.mp hj
      exact ⟨Finset.mem_singleton.mpr (by unfold lane; omega), Finset.mem_singleton.mpr (by unfold warp; omega), Finset.mem_Ico.mpr (by unfold slot; omega)⟩).trans (by simp)
  obtain ⟨f, n, u⟩ := weigh_dist (N := 3) h (fun j hj => all j (Finset.Ico_subset_Ico (by omega) (by omega) hj)) d
  refine ⟨f, n.trans (mul_le_mul_of_nonneg_left (mass_mono (units_share all _ _) ?_) (by linarith [base_one 3])), u⟩
  rw [one_mul, one_mul, share_one (by omega)]
  exact Finset.Ico_subset_Ico le_rfl (by omega)

/-- What the sum before token `l`'s thread and the thread's own are off by. -/
noncomputable def strayed (R : Nat → Nat) (x i l : Nat) : ℝ := real (chunkBefore R x i (l / 4)) - mass R x (share (chunk i) 0 (l / 4)) + mine R x i l

/-- How much that changes over a chunk, of the chunk's weight. -/
noncomputable def vary : ℝ := 2 * (1024 * ((base - 1) * base ^ 65) + 32 * (base ^ 34 - 1) + 32 * (base ^ 65 - 1) + 4 * (base ^ 3 - 1))

/-- **From token to token the error within the chunk changes little.** -/
theorem strayed_vary : let A := held 1 (strayed R x i)
    ∑ l ∈ Finset.range 4096, |A (l + 1) - A l| + |A 4096| ≤ vary * mass R x (chunk i) := by
  intro A
  let X := fun t => real (chunkBefore R x i t) - mass R x (share (chunk i) 0 t) - behind R x i (t / 32)
  have three : ∀ l, A l = held 4 X l + held 128 (behind R x i) l + held 1 (mine R x i) l := fun l => by
    simp only [A, held, X, strayed, Nat.div_one]
    split
    · simp
    · rw [show (l - 1) / 128 = (l - 1) / 4 / 32 by omega]; ring
  have a := held_le (k := 4) (by omega) X 1024
  have b := held_le (k := 128) (by omega) (behind R x i) 32
  have c := held_le (k := 1) (by omega) (mine R x i) 4096
  have m0 := mass_nonneg (x := x) all
  have xs : ∑ t ∈ Finset.range 1024, |X t| ≤ 1024 * ((base - 1) * base ^ 65 * mass R x (chunk i)) + (base ^ 34 - 1) * (32 * mass R x (chunk i)) := by
    refine (Finset.sum_le_sum fun t ht => (before_near floats hx all (Finset.mem_range.mp ht)).2.2).trans_eq ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
      show (1024 : Nat) = 32 * 32 from rfl, sum_held (k := 32) (by omega) (fun w => mass R x (share (chunk i) (32 * w) (32 * (w + 1)))) 32, share_sum (by norm_num)]
    norm_num
  have ys : ∑ w ∈ Finset.range 32, |behind R x i w| ≤ 32 * ((base ^ 65 - 1) * mass R x (chunk i)) := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun w hw => behind_near floats hx all (Finset.mem_range.mp hw)).trans_eq ?_
    rw [Finset.card_range, nsmul_eq_mul]; norm_num
  have zs : ∑ l ∈ Finset.range 4096, |mine R x i l| ≤ (base ^ 3 - 1) * (4 * mass R x (chunk i)) := by
    refine (Finset.sum_le_sum fun l hl => (mine_near floats hx all (Finset.mem_range.mp hl)).2.1).trans_eq ?_
    rw [← Finset.mul_sum, show (4096 : Nat) = 4 * 1024 from rfl, sum_held (k := 4) (by omega) (fun t => mass R x (share (chunk i) (1 * t) (1 * (t + 1)))) 1024,
      share_sum (by norm_num)]
    norm_num
  have sum : ∑ l ∈ Finset.range 4096, |A (l + 1) - A l| ≤ ∑ l ∈ Finset.range 4096, |held 4 X (l + 1) - held 4 X l| +
      ∑ l ∈ Finset.range 4096, |held 128 (behind R x i) (l + 1) - held 128 (behind R x i) l| +
      ∑ l ∈ Finset.range 4096, |held 1 (mine R x i) (l + 1) - held 1 (mine R x i) l| := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [three, three, show ∀ a b c a' b' c' : ℝ, a + b + c - (a' + b' + c') = (a - a') + (b - b') + (c - c') by intros; ring]
    exact abs_add_three ..
  have last := abs_add_three (held 4 X 4096) (held 128 (behind R x i) 4096) (held 1 (mine R x i) 4096)
  rw [← three] at last
  simp only [show 4 * 1024 = 4096 from rfl, show 128 * 32 = 4096 from rfl, show 1 * 4096 = 4096 from rfl] at a b c
  unfold vary
  linarith

/-! ## The running sums -/

/-- What more a running sum may be off by, of the weight before it and the chunk's: two roundings. -/
noncomputable def last : ℝ := 2 * ((base - 1) * base ^ 67)

/-- **A token's running sum** is off by `strayed` and `last`. -/
theorem running_near (fin : chunkSum R x i < 0x7F800000) (small : real (chunkSum R x i) ≤ 2 ^ 119) {l : Nat} (hl : l < 4096) :
    running R x i (4096 * i + l) < 0x7F800000 ∧ |real (running R x i (4096 * i + l)) - (real (chunkSum R x i) + mass R x (Finset.Ico (4096 * i) (4096 * i + (l + 1)))) -
      strayed R x i l| ≤ last * (real (chunkSum R x i) + mass R x (chunk i)) := by
  have at_ : (4096 * i + l) / 4 % 1024 = l / 4 ∧ (4096 * i + l) % 4 = l % 4 := by omega
  obtain ⟨f1, u1, -⟩ := before_near floats hx all (show l / 4 < 1024 by omega)
  obtain ⟨f2, -, u2⟩ := mine_near floats hx all hl
  have sub : Finset.Ico (4096 * i + 4 * (l / 4)) (4096 * i + (l + 1)) ⊆ chunk i := Finset.Ico_subset_Ico (by omega) (by omega)
  have split : mass R x (Finset.Ico (4096 * i) (4096 * i + (l + 1))) = mass R x (share (chunk i) 0 (l / 4)) + mass R x (Finset.Ico (4096 * i + 4 * (l / 4)) (4096 * i + (l + 1))) := by
    rw [share_chunk (by omega), ← mass_union (P := R) (x := x) (Finset.Ico_disjoint_Ico_consecutive ..),
      Finset.Ico_union_Ico_eq_Ico (by omega) (by omega)]; rfl
  have m1 := mass_nonneg (x := x) (units_share all 0 (l / 4))
  have m2 := mass_nonneg (P := R) (x := x) (S := Finset.Ico (4096 * i + 4 * (l / 4)) (4096 * i + (l + 1))) fun j hj => all j (sub hj)
  have less := mass_mono (x := x) all (show Finset.Ico (4096 * i) (4096 * i + (l + 1)) ⊆ chunk i from Finset.Ico_subset_Ico le_rfl (by omega))
  have cap := mass_le (x := x) all
  have c0 := real_nonneg fin
  have r0 := real_nonneg f2
  have b0 := real_nonneg f1
  have e1 : (0 : ℝ) < base - 1 := by norm_num [base]
  have b3 : base ^ 3 ≤ base ^ 66 := pow_le_pow_right₀ (by norm_num [base]) (by omega)
  have one := base_one 66
  have one3 := base_one 3
  have b66 : base ^ 66 ≤ 2 := (base_pow (by omega)).trans (by norm_num)
  rw [split] at less ⊢
  have b67 : base ^ 67 ≤ 2 := (base_pow (by omega)).trans (by norm_num)
  have up : base ^ 67 = base * base ^ 66 := pow_succ' ..
  have m0 := mass_nonneg (x := x) all
  -- the thread's sum joined to those before, and to the chunks before
  have pb : Pos (chunkBefore R x i (l / 4)) := fadd_pos ..
  have sum : real (chunkBefore R x i (l / 4)) + real (runs R x i (l / 4) (l % 4)) ≤ base ^ 66 * mass R x (chunk i) := by nlinarith
  obtain ⟨f3, n3⟩ := fadd_dist pb (runs_pos floats hx i (l / 4) (l % 4)) f1 f2 (sum.trans (by nlinarith))
  have y0 := real_nonneg f3
  have y1 : real (fadd (chunkBefore R x i (l / 4)) (runs R x i (l / 4) (l % 4))) ≤ base ^ 67 * mass R x (chunk i) := by
    have := (abs_le.mp n3).2
    have := mul_le_mul_of_nonneg_left sum (show 0 ≤ base by linarith)
    rw [up, mul_assoc]; linarith
  obtain ⟨f4, n4⟩ := fadd_dist (chunkSum_pos i) (fadd_pos ..) fin f3 (by
    have : base ^ 67 * mass R x (chunk i) ≤ 2 * 2 ^ 32 := by nlinarith
    norm_num at small this ⊢; linarith)
  rw [running, at_.1, at_.2]
  refine ⟨f4, ?_⟩
  have c67 := le_mul_of_one_le_left c0 (base_one 67)
  have m67 : base ^ 66 * mass R x (chunk i) ≤ base ^ 67 * mass R x (chunk i) :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith) (by omega)) m0
  have s1 : (base - 1) * (real (chunkSum R x i) + real (fadd (chunkBefore R x i (l / 4)) (runs R x i (l / 4) (l % 4)))) ≤
      (base - 1) * base ^ 67 * (real (chunkSum R x i) + mass R x (chunk i)) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by rw [mul_add]; linarith) e1.le
  have s2 : (base - 1) * (real (chunkBefore R x i (l / 4)) + real (runs R x i (l / 4) (l % 4))) ≤
      (base - 1) * base ^ 67 * (real (chunkSum R x i) + mass R x (chunk i)) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (by rw [mul_add]; linarith) e1.le
  rw [show last * (real (chunkSum R x i) + mass R x (chunk i)) = 2 * ((base - 1) * base ^ 67 * (real (chunkSum R x i) + mass R x (chunk i))) by unfold last; ring,
    strayed, mine]
  obtain ⟨p3, p4⟩ := abs_le.mp n3
  obtain ⟨p5, p6⟩ := abs_le.mp n4
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- The greatest running sum of a candidate among the chunk's first `l` tokens, the chunks before at least. -/
noncomputable def top (R : Nat → Nat) (x i : Nat) : Nat → Nat
  | 0 => chunkSum R x i
  | l + 1 => if Less x (R (4096 * i + l)) = true then max (top R x i l) (running R x i (4096 * i + l)) else top R x i l

omit floats hx all in
theorem top_pos_ (l : Nat) : Pos (top R x i l) := by
  induction l with
  | zero => exact chunkSum_pos i
  | succ l ih =>
    unfold top; split
    · rcases max_choice (top R x i l) (running R x i (4096 * i + l)) with e | e <;> rw [e]
      · exact ih
      · exact fadd_pos ..
    · exact ih

omit floats hx all in
/-- One more token's weight. -/
theorem mass_next (a l : Nat) : mass R x (Finset.Ico a (a + (l + 1))) = mass R x (Finset.Ico a (a + l)) + real (adds R x (a + l)) := by
  rw [← Nat.add_assoc, ← Finset.insert_Ico_right_eq_Ico_add_one (by omega)]
  unfold mass over adds
  rw [Finset.filter_insert]
  split
  · rw [Finset.sum_insert (by simp), add_comm]
  · rw [real_zero, add_zero]

/-- **The lengths of a chunk's tokens**, at `K` among its candidates, and how far the last running sum is from the weight after the chunk. -/
theorem chunk_walk (fin : chunkSum R x i < 0x7F800000) (small : real (chunkSum R x i) ≤ 2 ^ 119) (K : Nat → Prop) [DecidablePred K]
    (sub : ∀ l, K l → Less x (R (4096 * i + l)) = true) :
    (∀ l ≤ 4096, top R x i l < 0x7F800000) ∧ chunkSum R x (i + 1) < 0x7F800000 ∧
    ∑ l ∈ Finset.range 4096 with K l, |real (top R x i (l + 1)) - real (top R x i l) - real (adds R x (4096 * i + l))| +
      |real (top R x i 4096) - real (chunkSum R x (i + 1))| ≤
    2 * (last * (real (chunkSum R x i) + mass R x (chunk i))) * ((Finset.range 4096).filter K).card + (vary + (base ^ 65 - 1)) * mass R x (chunk i) +
      2 * (last * (real (chunkSum R x i) + mass R x (chunk i))) := by
  have fins : ∀ l ≤ 4096, top R x i l < 0x7F800000 := by
    intro l hl
    induction l with
    | zero => exact fin
    | succ l ih => unfold top; split <;> [exact max_lt (ih (by omega)) (running_near floats hx all fin small (by omega)).1; exact ih (by omega)]
  -- the chunk's weight added at once
  have d : depth (chunk i) ≤ 65 := (depth_in (L := Finset.range 32) (W := Finset.range 32) (O := Finset.Ico (4 * i) (4 * i + 4)) fun j hj => by
    have := Finset.mem_Ico.mp hj
    exact ⟨Finset.mem_range.mpr (by unfold lane; omega), Finset.mem_range.mpr (by unfold warp; omega), Finset.mem_Ico.mpr (by unfold slot; omega)⟩).trans (by simp)
  obtain ⟨f1, n1, u1⟩ := weigh_dist (N := 65) (whole_weigh (D := chunk i) (own_pos floats hx i) fun t ht => by rw [share_one ht]; exact own_part floats hx i t) all d
  have m0 := mass_nonneg (x := x) all
  have cap := mass_le (x := x) all
  have c0 := real_nonneg fin
  have e1 : (0 : ℝ) < base - 1 := by norm_num [base]
  have b65 : base ^ 65 ≤ 2 := (base_pow (by omega)).trans (by norm_num)
  have b67 : base ^ 65 ≤ base ^ 67 := pow_le_pow_right₀ (by linarith) (by omega)
  have one := base_one 65
  have one3 := base_one 3
  obtain ⟨f2, n2⟩ := fadd_dist (chunkSum_pos i) whole_pos fin f1 (by
    have : base ^ 65 * mass R x (chunk i) ≤ 2 * 2 ^ 32 := by nlinarith
    norm_num at small this ⊢; linarith)
  refine ⟨fins, f2, ?_⟩
  set β := last * (real (chunkSum R x i) + mass R x (chunk i)) with hβ
  have end_ : (base - 1) * (real (chunkSum R x i) + real (whole (own R x i))) ≤ β := by
    have : (base - 1) * (real (chunkSum R x i) + real (whole (own R x i))) ≤ (base - 1) * (base ^ 67 * (real (chunkSum R x i) + mass R x (chunk i))) :=
      mul_le_mul_of_nonneg_left (by nlinarith) e1.le
    have h : 0 ≤ (base - 1) * (base ^ 67 * (real (chunkSum R x i) + mass R x (chunk i))) := mul_nonneg e1.le (mul_nonneg (by linarith [base_one 67]) (by linarith))
    rw [hβ, last]; nlinarith
  have β0 : 0 ≤ β := le_trans (mul_nonneg e1.le (add_nonneg c0 (real_nonneg f1))) end_
  let A := held 1 (strayed R x i)
  have h := walk (w := fun l => if l < 4096 then real (adds R x (4096 * i + l)) else 0)
    (S := fun l => real (chunkSum R x i) + mass R x (Finset.Ico (4096 * i) (4096 * i + min l 4096))) (A := A) (T := fun l => real (running R x i (4096 * i + l)))
    (M := fun l => real (top R x i (min l 4096))) (cand := fun l => l < 4096 ∧ Less x (R (4096 * i + l)) = true) (β := β) ?_ ?_ ?_ ?_ ?_ ?_ β0
    (fun l => l < 4096 ∧ K l) (fun l h => ⟨h.1, sub l h.2⟩) 4096
  · have a := strayed_vary floats hx all
    rw [show (Finset.range 4096).filter (fun l => l < 4096 ∧ K l) = (Finset.range 4096).filter K from
      Finset.filter_congr fun l hl => by simp [Finset.mem_range.mp hl]] at h
    have same : ∑ l ∈ Finset.range 4096 with K l, |real (top R x i (min (l + 1) 4096)) - real (top R x i (min l 4096)) - (if l < 4096 then real (adds R x (4096 * i + l)) else 0)| =
        ∑ l ∈ Finset.range 4096 with K l, |real (top R x i (l + 1)) - real (top R x i l) - real (adds R x (4096 * i + l))| :=
      Finset.sum_congr rfl fun l hl => by
        have := Finset.mem_range.mp (Finset.mem_filter.mp hl).1
        rw [ite_eq_left this, Nat.min_eq_left (by omega), Nat.min_eq_left (by omega)]
    rw [same, Nat.min_self, show Finset.Ico (4096 * i) (4096 * i + 4096) = chunk i from rfl] at h
    have tri : |real (top R x i 4096) - real (chunkSum R x (i + 1))| ≤ |real (top R x i 4096) - (real (chunkSum R x i) + mass R x (chunk i)) - A 4096| + |A 4096| +
        ((base - 1) * (real (chunkSum R x i) + real (whole (own R x i))) + (base ^ 65 - 1) * mass R x (chunk i)) := by
      have p := neg_abs_le (real (top R x i 4096) - (real (chunkSum R x i) + mass R x (chunk i)) - A 4096)
      have p' := le_abs_self (real (top R x i 4096) - (real (chunkSum R x i) + mass R x (chunk i)) - A 4096)
      have q := neg_abs_le (A 4096)
      have q' := le_abs_self (A 4096)
      obtain ⟨n3, n4⟩ := abs_le.mp n1
      obtain ⟨n5, n6⟩ := abs_le.mp n2
      change |_ - real (fadd (chunkSum R x i) (whole (own R x i)))| ≤ _
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    simp only [A] at tri h
    linarith
  · intro l; split
    · unfold adds; split <;> [exact (unit_real (all _ (Finset.mem_Ico.mpr ⟨by omega, by omega⟩)).2).1; exact real_zero.ge]
    · exact le_rfl
  · intro l no; split
    · next lt => rw [adds, ite_eq_right fun h => no ⟨lt, h⟩, real_zero]
    · rfl
  · intro l
    split
    · next lt => rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega), mass_next, add_assoc]
    · next ge => rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega), add_zero]
  · intro l h
    have := (running_near floats hx all fin small h.1).2
    simp only [A, held, Nat.add_sub_cancel, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.min_eq_left h.1, Nat.div_one]
    exact this
  · intro l
    by_cases lt : l < 4096
    · rw [Nat.min_eq_left (by omega : l + 1 ≤ 4096), Nat.min_eq_left (by omega : l ≤ 4096), top]
      simp only [lt, true_and]
      split
      · have f := (running_near floats hx all fin small lt).1
        have g := fins l (by omega)
        have pr : Pos (running R x i (4096 * i + l)) := fadd_pos ..
        rcases le_total (top R x i l) (running R x i (4096 * i + l)) with h | h
        · rw [max_eq_right h, max_eq_right ((real_le (top_pos_ l) pr g f).mpr h)]
        · rw [max_eq_left h, max_eq_left ((real_le pr (top_pos_ l) f g).mpr h)]
      · rfl
    · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega), ite_eq_right fun h => lt h.1]
  · simp [top, A, held, mass]

end
end

end Lachesis.Samp
