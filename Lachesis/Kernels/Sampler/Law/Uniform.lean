import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.UniformOn

namespace Lachesis.Sampler
open MeasureTheory ProbabilityTheory

/-- **Truly random numbers**: one from each round, each of the `N` as likely as any other whatever the rest are. -/
noncomputable def uniform (N : Nat) : Measure (Nat → Fin N) := .infinitePi fun _ => uniformOn Set.univ

variable {N : Nat} [NeZero N]

instance : IsProbabilityMeasure (uniform N) := by unfold uniform; infer_instance

/-- The events that the numbers from round `t` on decide. -/
@[reducible] def After (N t : Nat) : MeasurableSpace (Nat → Fin N) := ⨆ i ∈ Set.Ici t, .comap (fun ω => ω i) ⊤

theorem uniform_eq (t : Nat) (r : Fin N) : (uniform N).real {ω | ω t = r} = 1 / N := by
  have h := (measurePreserving_eval_infinitePi (fun _ : Nat => (uniformOn Set.univ : Measure (Fin N))) t).measure_preimage
    (MeasurableSet.singleton r).nullMeasurableSet
  rw [Measure.real, show {ω : Nat → Fin N | ω t = r} = Function.eval t ⁻¹' ({r} : Set (Fin N)) from rfl, uniform, h, uniformOn_univ, Measure.count_singleton]
  simp

omit [NeZero N] in
theorem After.le {t : Nat} : After N t ≤ MeasurableSpace.pi := iSup₂_le fun i _ => (measurable_pi_apply i).comap_le

omit [NeZero N] in
theorem After.mono {s t : Nat} (h : s ≤ t) : After N t ≤ After N s := biSup_mono fun _ hi => le_trans h hi

omit [NeZero N] in
theorem After.now (t : Nat) (r : Fin N) : MeasurableSet[After N t] {ω | ω t = r} :=
  (le_iSup₂_of_le t Set.self_mem_Ici le_rfl : _ ≤ After N t) _ ⟨{r}, trivial, rfl⟩

/-- **A round's number is independent of the later ones**: an event that they decide, chosen by it, comes as often as such an event on average. -/
theorem uniform_split (t : Nat) {B : Fin N → Set (Nat → Fin N)} (hB : ∀ r, MeasurableSet[After N (t + 1)] (B r)) :
    MeasurableSet[After N t] {ω | ω ∈ B (ω t)} ∧ (uniform N).real {ω | ω ∈ B (ω t)} = (∑ r, (uniform N).real (B r)) / N := by
  have eq : {ω | ω ∈ B (ω t)} = ⋃ r, {ω | ω t = r} ∩ B r := by ext ω; simp
  have m : ∀ r, MeasurableSet[After N t] ({ω | ω t = r} ∩ B r) := fun r => (After.now t r).inter (After.mono t.le_succ _ (hB r))
  have ind : Indep (.comap (fun ω : Nat → Fin N => ω t) ⊤) (After N (t + 1)) (uniform N) := by
    have := indep_iSup_of_disjoint (m := fun i => .comap (fun ω : Nat → Fin N => ω i) ⊤) (fun i => (measurable_pi_apply i).comap_le)
      (iIndepFun_infinitePi (P := fun _ : Nat => (uniformOn Set.univ : Measure (Fin N))) (X := fun _ x => x) fun _ => measurable_id)
      (show Disjoint {t} (Set.Ici (t + 1)) by simp)
    rwa [iSup_singleton] at this
  rw [eq]
  refine ⟨.iUnion m, ?_⟩
  rw [measureReal_iUnion_fintype (fun r s ne => Set.disjoint_left.mpr fun ω (h : ω t = r ∧ _) (h' : ω t = s ∧ _) => ne (h.1.symm.trans h'.1)) fun r => After.le _ (m r), Finset.sum_div]
  refine Finset.sum_congr rfl fun r _ => ?_
  have two := (Indep_iff _ _ _).mp ind {ω | ω t = r} _ ⟨{r}, trivial, rfl⟩ (hB r)
  rw [Measure.real, two, ENNReal.toReal_mul]
  change (uniform N).real {ω | ω t = r} * (uniform N).real (B r) = _
  rw [uniform_eq]; ring

/-- **Rounds that end in `yes`, in `no`, or in the like again.** Where a round's `yes` come with share `π` of its ends to within `η`, and it ends with
chance `a - η` at least, the first end is a `yes` with chance `π`, to within `η / (a - η)`: a round's error comes again only as often as the round. -/
theorem uniform_rounds {σ : Type*} {ok : Nat → σ → Prop} {size : σ → Nat} {ev : Nat → σ → Set (Nat → Fin N)} {π η a : ℝ} (ηa : η < a)
    (step : ∀ t s, ok t s → ∃ (yes no : Finset (Fin N)) (B : Fin N → Set (Nat → Fin N)), Disjoint yes no ∧ ev t s = {ω | ω ∈ B (ω t)} ∧
      (∀ r ∈ yes, B r = Set.univ) ∧ (∀ r ∈ no, B r = ∅) ∧ (∀ r, r ∉ yes → r ∉ no → ∃ s', ok (t + 1) s' ∧ size s' < size s ∧ B r = ev (t + 1) s') ∧
      |(yes.card : ℝ) / N - π * ((yes.card + no.card) / N)| ≤ η ∧ a - η ≤ (yes.card + no.card : ℝ) / N) :
    ∀ t s, ok t s → MeasurableSet[After N t] (ev t s) ∧ |(uniform N).real (ev t s) - π| ≤ η / (a - η) := by
  intro t s
  induction h : size s using Nat.strong_induction_on generalizing t s with
  | _ n ih =>
  intro hs
  obtain ⟨yes, no, B, disj, eq, hyes, hno, hB, near, ends⟩ := step t s hs
  have later : ∀ r, r ∉ yes → r ∉ no → MeasurableSet[After N (t + 1)] (B r) ∧ |(uniform N).real (B r) - π| ≤ η / (a - η) := fun r h1 h2 => by
    obtain ⟨s', ok', less, e⟩ := hB r h1 h2
    rw [e]; exact ih _ (h ▸ less) _ _ rfl ok'
  obtain ⟨m, sum⟩ := uniform_split t (B := B) fun r => by
    by_cases h1 : r ∈ yes
    · rw [hyes r h1]; exact @MeasurableSet.univ _ (After N (t + 1))
    by_cases h2 : r ∈ no
    · rw [hno r h2]; exact @MeasurableSet.empty _ (After N (t + 1))
    · exact (later r h1 h2).1
  rw [eq]
  refine ⟨m, ?_⟩
  have N0 : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  have a0 : 0 < a - η := by linarith
  set G := η / (a - η) with hG
  have η0 : 0 ≤ η := (abs_nonneg _).trans near
  have G0 : 0 ≤ G := by positivity
  -- the rest of the numbers
  set rest := (yes ∪ no)ᶜ with hrest
  have total : (yes.card : ℝ) + no.card + rest.card = N := by
    have := Finset.card_add_card_compl (yes ∪ no)
    rw [Finset.card_union_of_disjoint disj, Fintype.card_fin] at this
    exact_mod_cast this
  have parts : ∑ r, (uniform N).real (B r) = yes.card + ∑ r ∈ rest, (uniform N).real (B r) := by
    rw [← Finset.sum_add_sum_compl (yes ∪ no), Finset.sum_union disj, Finset.sum_congr rfl fun r hr => by rw [hyes r hr],
      Finset.sum_congr (s₁ := no) rfl fun r hr => by rw [hno r hr], ← hrest]
    simp
  have dev : |∑ r ∈ rest, ((uniform N).real (B r) - π)| ≤ rest.card * G := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_card_nsmul _ _ G fun r hr => ?_).trans_eq (nsmul_eq_mul _ _))
    rw [hrest, Finset.mem_compl, Finset.mem_union, not_or] at hr
    exact (later r hr.1 hr.2).2
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul] at dev
  have split : (uniform N).real {ω | ω ∈ B (ω t)} - π = (yes.card / N - π * ((yes.card + no.card) / N)) +
      (∑ r ∈ rest, (uniform N).real (B r) - rest.card * π) / N := by
    rw [sum, parts, ← sub_eq_zero]; field_simp; linear_combination π * total
  have share : (rest.card : ℝ) / N ≤ 1 - (a - η) := by
    rw [div_le_iff₀ N0]; rw [le_div_iff₀ N0] at ends; linarith
  rw [split]
  have last : |(∑ r ∈ rest, (uniform N).real (B r) - rest.card * π) / N| ≤ rest.card * G / N := by
    rw [abs_div, abs_of_pos N0]; exact div_le_div_of_nonneg_right dev N0.le
  refine (abs_add_le _ _).trans ((add_le_add near last).trans ?_)
  have : η = G * (a - η) := by rw [hG, div_mul_cancel₀ _ a0.ne']
  calc η + rest.card * G / N = η + rest.card / N * G := by ring
    _ ≤ η + (1 - (a - η)) * G := by gcongr
    _ = G := by linarith

/-! ## Counting the numbers that fall in an interval -/

omit [NeZero N] in
/-- The numbers sent into `T` are those sent to each of it. -/
theorem part_sum (y : Fin N → Nat) (T : Finset Nat) :
    ((Finset.univ.filter fun r => y r ∈ T).card : ℝ) / N = ∑ j ∈ T, ((Finset.univ.filter fun r => y r = j).card : ℝ) / N := by
  rw [← Finset.sum_div, ← Nat.cast_sum, Finset.card_eq_sum_card_fiberwise (s := Finset.univ.filter fun r => y r ∈ T) (f := y) (t := T) fun r hr => by simpa using hr]
  congr 2
  refine Finset.sum_congr rfl fun j hj => congrArg _ (Finset.ext fun r => ?_)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨And.right, fun h => ⟨h ▸ hj, h⟩⟩

/-- Numbers whose fractions `(r + 1/2) / N` lie between `a` and `b` are that part of all, or one more. -/
theorem part_le {a b : ℝ} {S : Finset (Fin N)} (ab : a ≤ b) (h : ∀ r ∈ S, a ≤ (r + 1 / 2 : ℝ) / N ∧ (r + 1 / 2 : ℝ) / N ≤ b) :
    (S.card : ℝ) / N ≤ b - a + 1 / N := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  rw [div_le_iff₀ N0, add_mul, div_mul_cancel₀ _ N0.ne']
  rcases S.eq_empty_or_nonempty with rfl | ⟨r, hr⟩
  · rw [Finset.card_empty, Nat.cast_zero]; nlinarith
  have at_ : ∀ r ∈ S, ⌈a * N - 1 / 2⌉₊ ≤ (r : Nat) ∧ (r : Nat) ≤ ⌊b * N - 1 / 2⌋₊ := fun r hr => by
    obtain ⟨h1, h2⟩ := h r hr
    rw [le_div_iff₀ N0] at h1; rw [div_le_iff₀ N0] at h2
    exact ⟨Nat.ceil_le.mpr (by linarith), Nat.le_floor (by linarith)⟩
  have few : S.card ≤ ⌊b * N - 1 / 2⌋₊ + 1 - ⌈a * N - 1 / 2⌉₊ := by
    rw [← Nat.card_Icc, ← Finset.card_map Fin.valEmbedding]
    exact Finset.card_le_card fun i hi => by
      obtain ⟨r, hr, rfl⟩ := Finset.mem_map.mp hi; exact Finset.mem_Icc.mpr (at_ r hr)
  have b0 : 0 ≤ b * N - 1 / 2 := by
    have := (h r hr).2; rw [div_le_iff₀ N0] at this; have : (0 : ℝ) ≤ r := Nat.cast_nonneg _; linarith
  have : (S.card : ℝ) + ⌈a * N - 1 / 2⌉₊ ≤ ⌊b * N - 1 / 2⌋₊ + 1 := by have := at_ r hr; exact_mod_cast (by omega : S.card + _ ≤ _)
  have := Nat.floor_le b0
  have := Nat.le_ceil (a * N - 1 / 2 : ℝ)
  linarith

/-- All of them that do are that part, or one fewer. -/
theorem le_part {a b : ℝ} {S : Finset (Fin N)} (a0 : 0 ≤ a) (b1 : b ≤ 1) (h : ∀ r : Fin N, a ≤ (r + 1 / 2 : ℝ) / N → (r + 1 / 2 : ℝ) / N < b → r ∈ S) :
    b - a - 1 / N ≤ (S.card : ℝ) / N := by
  have N0 : (0 : ℝ) < N := by exact_mod_cast NeZero.pos N
  rw [le_div_iff₀ N0, sub_mul, div_mul_cancel₀ _ N0.ne']
  have many : ⌈b * N - 1 / 2⌉₊ - ⌈a * N - 1 / 2⌉₊ ≤ S.card := by
    rw [← Nat.card_Ico, ← Finset.card_map Fin.valEmbedding]
    refine Finset.card_le_card fun i hi => ?_
    obtain ⟨h1, h2⟩ := Finset.mem_Ico.mp hi
    have h1 := Nat.ceil_le.mp h1
    have h2 := Nat.lt_ceil.mp h2
    have : (i : ℝ) < N := by nlinarith
    exact Finset.mem_map.mpr ⟨⟨i, by exact_mod_cast this⟩, h _ (by rw [le_div_iff₀ N0]; simpa using by linarith) (by rw [div_lt_iff₀ N0]; simpa using by linarith), rfl⟩
  have : (⌈b * N - 1 / 2⌉₊ : ℝ) ≤ S.card + ⌈a * N - 1 / 2⌉₊ := by exact_mod_cast (by omega : _ ≤ S.card + _)
  have := Nat.le_ceil (b * N - 1 / 2 : ℝ)
  have : (⌈a * N - 1 / 2⌉₊ : ℝ) ≤ a * N + 1 / 2 := by
    rcases le_total 0 (a * N - 1 / 2) with h | h
    · have := Nat.ceil_lt_add_one h; linarith
    · rw [Nat.ceil_eq_zero.mpr h, Nat.cast_zero]; positivity
  linarith

end Lachesis.Sampler
