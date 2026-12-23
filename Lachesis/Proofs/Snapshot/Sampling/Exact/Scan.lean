import Proofs.Snapshot.Sampling.Exact.Basic
import Proofs.Snapshot.Sampling.Exact.Near

/-!
# The scan in exact arithmetic

The kernel's weights are near the exact ones (`weigh_off`), so the token its scan picks is where the exact running sum about reaches the
target (`passed_near`).
-/
namespace Lachesis.Samp
open Targets.FiTopkToppSampling Lachesis.Float

set_option maxRecDepth 4096

section
variable {P : Nat → Nat} {n k p : Nat} {wt : Nat → Nat} {low u x y s m e : Nat}

/-- The candidates of `x`: the tokens more probable. -/
abbrev cands (P : Nat → Nat) (n x : Nat) : Finset Nat := over P x (Finset.range n)

/-- The exact weight of the candidates before token `e`. -/
noncomputable def upTo (P : Nat → Nat) (n x e : Nat) : ℝ := ∑ i ∈ (cands P n x).filter (· < e), real (P i)

/-- A candidate is a token of the row above the threshold. -/
theorem cands_mem {j : Nat} : j ∈ cands P n x ↔ j < n ∧ Less x (P j) = true := by simp

/-- All of them, from the row's end on. -/
theorem upTo_all (h : n ≤ e) : upTo P n x e = ∑ i ∈ cands P n x, real (P i) := by
  rw [upTo, Finset.filter_true_of_mem fun i hi => (cands_mem.mp hi).1.trans_le h]

/-- The scan picks none only where there is no candidate. -/
theorem passed_none (small : n < 2 ^ 31) (f : ∀ j, row P n j < 2 ^ 32) (hl : Pos low) (fu : u < 0x7F800000) (h : Passed P n low u none) :
    cands P n low = ∅ := by
  refine Finset.eq_empty_of_forall_notMem fun i hi => ?_
  obtain ⟨lt, hi⟩ := cands_mem.mp hi
  obtain ⟨rfl, -⟩ | ⟨j, z, a, b, hj, -, now, stop, -, hb, hs⟩ := h.sums f hl
  · omega
  unfold said at hs
  split at hs
  swap
  · cases hs
  rename_i ha
  split at hs
  swap
  · cases hs
  subst b
  have none_ : ∀ i ∈ over (row P n) low (Finset.range (4096 * (j + 1))), False := fun i hi => by
    have := ((hb ha).2.2 (fun i hi => (lt_of_less hl (Finset.mem_filter.mp hi).2).trans small) i hi).1
    omega
  have full : n ≤ 4096 * (j + 1) := stop.resolve_left fun yes => by
    obtain rfl : z = 0 := now.1.nothing (by
      rw [List.map_eq_nil_iff, Finset.toList_eq_nil, ← Finset.range_eq_Ico]; exact Finset.eq_empty_of_forall_notMem none_)
    have := (less_real fu (by omega)).mp yes
    rw [real_zero] at this
    linarith [real_nonneg fu]
  exact none_ i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by rwa [row, ite_eq_left lt]⟩)

variable (unit : ∀ j < n, P j ≤ 0x3F800000)
include unit

/-- More candidates weigh no less. -/
theorem sum_mono {S T : Finset Nat} (h : S ⊆ T) (hT : T ⊆ cands P n x) : ∑ i ∈ S, real (P i) ≤ ∑ i ∈ T, real (P i) :=
  Finset.sum_le_sum_of_subset_of_nonneg h fun i hi _ => (unit_real (unit i (cands_mem.mp (hT hi)).1)).1

theorem sum_nonneg {S : Finset Nat} (h : S ⊆ cands P n x) : 0 ≤ ∑ i ∈ S, real (P i) := by simpa using sum_mono unit (Finset.empty_subset S) h

/-- Further on, no less weight. -/
theorem upTo_mono {e' : Nat} (h : e ≤ e') : upTo P n x e ≤ upTo P n x e' :=
  sum_mono unit (Finset.monotone_filter_right _ fun _ _ lt => lt_of_lt_of_le lt h) (Finset.filter_subset ..)

/-- The row's numbers are in `[0, 1]`, those past its end 0. -/
theorem row_unit (small : n < 2 ^ 31) (hm : 4096 * m < n + 4096) : ∀ j < 4096 * m, j < 2 ^ 32 ∧ row P n j ≤ 0x3F800000 := fun j hj => by
  refine ⟨by omega, ?_⟩
  unfold row; split <;> [exact unit j ‹_›; omega]

/-- **A float sum of the row up to `e`** is near the exact one. -/
theorem weigh_off {v : Nat} (small : n < 2 ^ 31) (hx : Pos x) (he : e ≤ 4096 * m) (hm : 4096 * m < n + 4096)
    (h : WeighBy (row P n) x k (Finset.Ico 0 e) v) : v < 0x7F800000 ∧ Pos v ∧ Off (4 * m + 61 + k) (real v) (upTo P n x e) := by
  have lt : ∀ j ∈ Finset.Ico 0 e, j < 4096 * m := fun j hj => (Finset.mem_Ico.mp hj).2.trans_le he
  have all := fun j hj => row_unit unit small hm j (lt j hj)
  have same : mass (row P n) x (Finset.Ico 0 e) = upTo P n x e := by
    refine Finset.sum_congr (Finset.ext fun j => ?_) fun j hj => by
      rw [row, ite_eq_left (cands_mem.mp (Finset.mem_filter.mp hj).1).1]
    simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range, Nat.zero_le, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      have := lt_of_less hx h2
      rw [row, ite_eq_left this] at h2
      exact ⟨⟨this, h2⟩, h1⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨h3, by rwa [row, ite_eq_left h1]⟩
  have deep := depth_le lt
  obtain ⟨fin, off⟩ := h.2.2 all
  have pos := mass_nonneg (x := x) all
  rw [same] at off pos
  exact ⟨fin, h.2.1, off.more (real_nonneg fin) pos (by omega)⟩

/-- What lies before `s` weighs at most `X`, if what lies up to each candidate before it does. -/
theorem upTo_le {X : ℝ} (hX : 0 ≤ X) (h : ∀ i ∈ cands P n x, i < s → upTo P n x (i + 1) ≤ X) : upTo P n x s ≤ X := by
  rcases ((cands P n x).filter (· < s)).eq_empty_or_nonempty with e | ne
  · rw [upTo, e]; simpa using hX
  · have hi := Finset.mem_filter.mp (Finset.max'_mem _ ne)
    refine (sum_mono unit (fun i hi => ?_) (Finset.filter_subset ..)).trans (h _ hi.1 hi.2)
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, Nat.lt_succ_of_le (Finset.le_max' _ i hi)⟩

/-- **Where the scan stops**: what lies before the token it picks weighs at most about `u`, and what lies up to it at least about `u`, or
is all there is. -/
theorem passed_near (small : n < 2 ^ 31) (hl : Pos low) (fu : u < 0x7F800000) (hm : n ≤ 4096 * m ∧ 4096 * m < n + 4096)
    (h : Passed P n low u (some s)) : s ∈ cands P n low ∧ upTo P n low s ≤ base ^ (4 * m + 62) * real u ∧
      (real u ≤ base ^ (4 * m + 62) * upTo P n low (s + 1) ∨ upTo P n low (s + 1) = ∑ i ∈ cands P n low, real (P i)) := by
  obtain ⟨-, h⟩ | ⟨j, z, a, b, hj, past, now, stop, ha, hb, hs⟩ := h.sums (row_lt fun j hj => (unit j hj).trans_lt (by omega)) hl
  · cases h
  have jm : j + 1 ≤ m := by omega
  -- a sum not past `u`, and one past it
  have under : ∀ {k e v}, k ≤ 1 → e ≤ 4096 * m → WeighBy (row P n) low k (Finset.Ico 0 e) v → Less u v = false →
      upTo P n low e ≤ base ^ (4 * m + 62) * real u := fun {k e v} hk he h no => by
    obtain ⟨fv, pv, off⟩ := weigh_off unit small hl he hm.2 h
    have : real v ≤ real u := not_lt.mp fun lt => by rw [(less_real fu fv).mpr lt] at no; cases no
    exact (le_more off.2 (real_nonneg fv) (by omega)).trans (mul_le_mul_of_nonneg_left this (base_nonneg _))
  have beyond : ∀ {k e v}, k ≤ 1 → e ≤ 4096 * m → WeighBy (row P n) low k (Finset.Ico 0 e) v → Less u v = true →
      real u ≤ base ^ (4 * m + 62) * upTo P n low e := fun {k e v} hk he h yes => by
    obtain ⟨fv, pv, off⟩ := weigh_off unit small hl he hm.2 h
    exact ((less_real fu fv).mp yes).le.trans (le_more off.1 (sum_nonneg unit (Finset.filter_subset ..)) (by omega))
  have mem : ∀ i, i ∈ cands P n low ↔ Less low (row P n i) = true := fun i => by
    rw [cands_mem]
    exact ⟨fun h => by rw [row, ite_eq_left h.1]; exact h.2, fun h => by have lt := lt_of_less hl h; rw [row, ite_eq_left lt] at h; exact ⟨lt, h⟩⟩
  -- if the sums up to the candidates before `s` do not pass, neither does what lies before it
  have before : ∀ {up : Nat → Nat}, (∀ i ∈ chunk j, Run (row P n) low (i + 1) (up i)) → s < 4096 * (j + 1) →
      (∀ i ∈ chunk j, i < s → (Less u (up i) && Less low (row P n i)) = false) → upTo P n low s ≤ base ^ (4 * m + 62) * real u := fun ups sj no =>
    upTo_le unit (mul_nonneg (base_nonneg _) (real_nonneg fu)) fun i hi lt => by
      by_cases hc : i < 4096 * j
      · obtain ⟨v, hv, no⟩ := past (i / 4096) (by omega)
        exact (upTo_mono unit (by omega)).trans (under (by omega) (by omega) hv no)
      have ic : i ∈ chunk j := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
      have := no i ic lt
      rw [(mem i).mp hi, Bool.and_true] at this
      exact under le_rfl (by omega) (ups i ic) this
  unfold said at hs
  split_ifs at hs with hn nb <;> cases hs
  · -- none passed: the last candidate read
    obtain ⟨-, last, most⟩ := hb hn
    obtain ⟨b1, b2⟩ := Finset.mem_filter.mp (last.resolve_left nb)
    have b1 := Finset.mem_range.mp b1
    have most := most fun i hi => (lt_of_less hl (Finset.mem_filter.mp hi).2).trans small
    have whole : upTo P n low (4096 * (j + 1)) ≤ upTo P n low (s + 1) := sum_mono unit (fun i hi => by
      obtain ⟨h1, h2⟩ := Finset.mem_filter.mp hi
      have := (most i (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr h2, (mem i).mp h1⟩)).2
      exact Finset.mem_filter.mpr ⟨h1, by omega⟩) (Finset.filter_subset ..)
    refine ⟨(mem s).mpr b2, ?_, ?_⟩
    · rcases ha with ⟨no, -⟩ | ⟨-, up, ups, first⟩
      · exact (upTo_mono unit (by omega)).trans (under (by omega) (by omega) now no)
      · refine before ups b1 fun i ic _ => ?_
        rcases first with ⟨-, h⟩ | ⟨⟨-, h⟩, -⟩
        · exact h i ic
        · have := lt_of_less hl (Bool.and_eq_true_iff.mp h).2; omega
    · refine stop.imp (fun yes => (beyond (by omega) (by omega) now yes).trans (mul_le_mul_of_nonneg_left whole (base_nonneg _))) fun full => ?_
      rw [← upTo_all le_rfl]
      exact (upTo_mono unit (by have := lt_of_less hl b2; omega)).antisymm (by rwa [upTo_all full, ← upTo_all le_rfl] at whole)
  · -- the first to pass
    obtain ⟨-, up, ups, first⟩ := ha.resolve_left fun h => hn h.2
    obtain ⟨⟨sc, h⟩, no⟩ := first.resolve_left fun h => hn h.1
    obtain ⟨h, h'⟩ := Bool.and_eq_true_iff.mp h
    have sj := (Finset.mem_Ico.mp sc).2
    exact ⟨(mem s).mpr h', before ups sj no, .inl (beyond le_rfl (by omega) (ups s sc) h)⟩

end

end Lachesis.Samp
