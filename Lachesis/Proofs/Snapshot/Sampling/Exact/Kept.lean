import Proofs.Snapshot.Sampling.Exact.Scan

/-!
# The kept tokens, and what holds between rounds

The kernel keeps the tokens that an exact top-p near its own keeps (`topp_near`), and its interval always has them all (`Fine`).
-/
namespace Lachesis.Samp
open Targets.FiTopkToppSampling Lachesis.Float

set_option maxRecDepth 4096

section
variable {P : Nat → Nat} {n k p : Nat} {wt : Nat → Nat} {low x y s m e : Nat}

variable (unit : ∀ j < n, P j ≤ 0x3F800000)
include unit

/-- A greater threshold leaves fewer candidates. -/
theorem cands_mono (hx : Pos x) (hy : Pos y) (h : x ≤ y) : cands P n y ⊆ cands P n x := fun j hj => by
  obtain ⟨h1, h2⟩ := cands_mem.mp hj
  obtain ⟨pj, lt⟩ := less_pos hy (by have := unit j h1; omega) h2
  exact cands_mem.mpr ⟨h1, (less_iff hx pj).mpr (by omega)⟩

/-- The candidates of a token are those greater as real numbers. -/
theorem cands_real {j : Nat} (hj : j < n) : cands P n (P j) = (Finset.range n).filter fun i => real (P j) < real (P i) :=
  Finset.filter_congr fun i hi => less_real (by have := unit j hj; omega) (by have := unit i (Finset.mem_range.mp hi); omega)

variable (W : Weights P n wt)
include W

/-- Whatever is above a kept threshold is kept. -/
theorem Kept.mono (hp : Pos p) (hx : Pos x) (hy : Pos y) (h : x ≤ y) (kx : Kept P n k p x (wt x)) : Kept P n k p y (wt y) := by
  refine ⟨?_, (less_iff (W.is hy).2 hp).mpr ((W.mono x y hx hy h).trans_lt ((less_iff (W.is hx).2 hp).mp kx.2))⟩
  have := kx.1
  rw [above_card] at this ⊢
  exact (Finset.card_le_card (cands_mono unit hx hy h)).trans_lt this

variable (small : n < 2 ^ 31) (hm : n ≤ 4096 * m ∧ 4096 * m < n + 4096)
include small hm

/-- **The kernel's weight above `x`** is near the exact one. -/
theorem wt_off (hx : Pos x) : wt x < 0x7F800000 ∧ Off (4 * m + 61) (real (wt x)) (∑ i ∈ cands P n x, real (P i)) := by
  obtain ⟨m', h1, h2, h⟩ := W.near x hx
  obtain rfl : m' = m := by omega
  rw [Finset.range_eq_Ico] at h
  have := weigh_off unit small hx le_rfl h2 h
  rw [upTo_all h1] at this
  exact ⟨this.1, this.2.2⟩

/-- A token none is more probable than is kept. -/
theorem kept_top (hk : 0 < k) (hp : 0x00800000 ≤ p ∧ p < 0x7F800000) (hx : Pos x) (h : cands P n x = ∅) : Kept P n k p x (wt x) := by
  obtain ⟨fin, off⟩ := wt_off unit W small hm hx
  refine ⟨by rw [above_card, show over P x _ = ∅ from h]; exact hk, (less_real fin hp.2).mpr ?_⟩
  have := off.1
  rw [h, Finset.sum_empty, mul_zero] at this
  exact this.trans_lt (lt_of_lt_of_le (by positivity) (real_ge hp.1 hp.2))

/-- **One top-p near the kernel's cuts the exact weights where the kernel cuts its own.** -/
theorem topp_near (hp : 0x00800000 ≤ p ∧ p < 0x7F800000) : ∃ p', |p' - real p| ≤ slack n * real p ∧
    ∀ j, j ∈ kept P n k p' ↔ j ∈ cands P n 0 ∧ Kept P n k p (P j) (wt (P j)) := by
  have pp : Pos p := .inr (by omega)
  have p0 : 0 < real p := lt_of_lt_of_le (by positivity) (real_ge hp.1 hp.2)
  have s0 : 0 < slack n := by unfold slack; positivity
  have G := base_slack (N := 4 * m + 61) small hm.2 (by omega)
  have tok : ∀ j ∈ cands P n 0, Pos (P j) ∧ 0 < real (P j) := fun j hj => by
    obtain ⟨h1, h2⟩ := cands_mem.mp hj
    have := unit j h1
    exact ⟨(less_pos .zero (by omega) h2).1, by have := (less_real (by omega) (by omega)).mp h2; rwa [real_zero] at this⟩
  let w := fun j => ∑ i ∈ cands P n (P j), real (P i)
  have w0 : ∀ j, 0 ≤ w j := fun j => sum_nonneg unit subset_rfl
  let ends := insert ((1 + slack n) * real p) (((cands P n 0).filter fun j => ¬Less (wt (P j)) p = true).image w)
  have ne : ends.Nonempty := Finset.insert_nonempty ..
  -- every end is past the weight of each token that passes, and not much below `p`
  have past : ∀ j ∈ cands P n 0, Less (wt (P j)) p = true → w j < ends.min' ne := fun j hj h => by
    obtain ⟨pj, -⟩ := tok j hj
    obtain ⟨fin, off⟩ := wt_off unit W small hm pj
    have lt := (less_real fin hp.2).mp h
    refine (Finset.lt_min'_iff _ _).mpr fun e he => ?_
    rcases Finset.mem_insert.mp he with rfl | he
    · refine (off.2.trans_lt (mul_lt_mul_of_pos_left lt (zero_lt_one.trans_le (base_one _)))).trans (mul_lt_mul_of_pos_right G p0)
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp he
      obtain ⟨hi, no⟩ := Finset.mem_filter.mp hi
      obtain ⟨pi, -⟩ := tok i hi
      have less : P i < P j := by
        by_contra ge
        have := W.mono _ _ pj pi (by omega)
        exact no ((less_iff (W.is pi).2 pp).mpr (this.trans_lt ((less_iff (W.is pj).2 pp).mp h)))
      refine Finset.sum_lt_sum_of_subset (cands_mono unit pi pj less.le) (cands_mem.mpr ⟨(cands_mem.mp hj).1, (less_iff pi pj).mpr less⟩)
        (fun h => ?_) (tok j hj).2 fun l hl _ => (unit_real (unit l (cands_mem.mp hl).1)).1
      exact absurd ((less_iff pj pj).mp (cands_mem.mp h).2) (lt_irrefl _)
  have least : real p ≤ (1 + slack n) * ends.min' ne := by
    rcases Finset.mem_insert.mp (Finset.min'_mem _ ne) with h | h
    · rw [h]; nlinarith [mul_pos s0 p0, mul_pos s0 (mul_pos s0 p0)]
    · obtain ⟨i, hi, e⟩ := Finset.mem_image.mp h
      obtain ⟨hi, no⟩ := Finset.mem_filter.mp hi
      obtain ⟨fin, off⟩ := wt_off unit W small hm (tok i hi).1
      rw [← e]
      have : real p ≤ real (wt (P i)) := not_lt.mp fun lt => no ((less_real fin hp.2).mpr lt)
      exact (this.trans off.1).trans (mul_le_mul_of_nonneg_right G.le (w0 i))
  have most : ends.min' ne ≤ (1 + slack n) * real p := Finset.min'_le _ _ (Finset.mem_insert_self ..)
  refine ⟨ends.min' ne, abs_le.mpr ⟨?_, by linarith⟩, fun j => ?_⟩
  · by_contra lt
    have : ends.min' ne ≤ real p := by nlinarith [mul_pos s0 p0]
    nlinarith
  · by_cases hj : j ∈ cands P n 0
    · have jn := (cands_mem.mp hj).1
      simp only [kept, Finset.mem_filter, Finset.mem_range, jn, (tok j hj).2, hj, true_and, ← cands_real unit jn, Kept, above_card]
      refine and_congr_right fun _ => ⟨fun h => ?_, past j hj⟩
      by_contra no
      exact absurd (Finset.min'_le ends (w j) (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hj, no⟩)))) h.not_ge
    · refine ⟨fun h => ?_, fun h => absurd h.1 hj⟩
      obtain ⟨h1, h2, -⟩ := Finset.mem_filter.mp h
      have h1 := Finset.mem_range.mp h1
      exact absurd (cands_mem.mpr ⟨h1, (less_real (by omega) (by have := unit j h1; omega)).mpr (by rwa [real_zero])⟩) hj

end

/-- **What holds between rounds**: the kept tokens lie above `low`, `high` is kept, and `q` is the weight above `low`, but 1 at first. -/
structure Fine (P : Nat → Nat) (n k p : Nat) (wt : Nat → Nat) (t : Nat) (r : Nat × Nat × Nat) : Prop where
  low : Pos r.1
  high : Pos r.2.1
  open_ : r.1 < r.2.1
  one : r.2.1 ≤ 0x3F800000
  out : r.1 = 0 ∨ ¬Kept P n k p r.1 (wt r.1)
  top : Kept P n k p r.2.1 (wt r.2.1)
  q : t = 0 ∧ r.1 = 0 ∧ r.2.2 = 0x3F800000 ∨ r.2.2 = wt r.1

section
variable {P : Nat → Nat} {n k p m : Nat} {wt : Nat → Nat} {low high q t : Nat} (unit : ∀ j < n, P j ≤ 0x3F800000) (W : Weights P n wt)
  (hp : 0x00800000 ≤ p ∧ p < 0x7F800000)
include unit W hp

/-- **The interval stays open** after a token is rejected. -/
theorem Fine.next {x mid : Nat} (F : Fine P n k p wt t (low, high, q)) (hx : x < 2 ^ 32) (lx : Less low x = true) (no : ¬Kept P n k p x (wt x))
    (M : Midpoint x high mid) : Fine P n k p wt (t + 1) (narrowed P n k p x high (wt x) mid (wt mid)) := by
  have hl := F.low; have hh := F.high; have one := F.one; have top := F.top
  dsimp only at hl hh one top
  have pp : Pos p := .inr (by omega)
  obtain ⟨px, lt⟩ := less_pos hl hx lx
  have xh : x < high := by
    by_contra ge; exact no (Kept.mono unit W pp hh px (by omega) top)
  obtain ⟨m, only, pm, ge, mh⟩ := midpoint px hh (by omega) (by omega)
  cases (only mid).mp M
  have mh := mh xh.le (by omega)
  rw [min_eq_left xh.le] at ge
  unfold narrowed
  split
  · next yes => exact ⟨px, pm, lt_of_le_of_ne ge fun e => by cases e; exact no yes, by dsimp only; omega, .inr no, yes, .inr rfl⟩
  · next no' => exact ⟨pm, hh, lt_of_le_of_ne mh fun e => by cases e; exact no' top, one, .inr no', top, .inr rfl⟩

/-- Every token that would be kept is a candidate. -/
theorem Fine.all (F : Fine P n k p wt t (low, high, q)) {j : Nat} (hj : j ∈ cands P n 0) (kj : Kept P n k p (P j) (wt (P j))) : j ∈ cands P n low := by
  have hl := F.low; have out := F.out
  dsimp only at hl out
  obtain ⟨h1, h2⟩ := cands_mem.mp hj
  have pj := (less_pos .zero (by have := unit j h1; omega) h2).1
  refine cands_mem.mpr ⟨h1, (less_iff hl pj).mpr ?_⟩
  by_contra ge
  rcases out with rfl | out
  · exact ge (less_pos .zero (by have := unit j h1; omega) h2).2
  · exact out (Kept.mono unit W (.inr (by omega)) pj hl (by omega) kj)

/-- The kernel starts so. -/
theorem Fine.start (small : n < 2 ^ 31) (hm : n ≤ 4096 * m ∧ 4096 * m < n + 4096) (hk : 0 < k) : Fine P n k p wt 0 (0, 0x3F800000, 0x3F800000) := by
  have o : Pos 0x3F800000 := .inr (by omega)
  refine ⟨.zero, o, by norm_num, le_rfl, .inl rfl, kept_top unit W small hm hk hp o ?_, .inl ⟨rfl, rfl, rfl⟩⟩
  refine Finset.eq_empty_of_forall_notMem fun j hj => ?_
  obtain ⟨h1, h2⟩ := cands_mem.mp hj
  have := unit j h1
  have := (less_pos o (by omega) h2).2
  omega

end

end Lachesis.Samp
