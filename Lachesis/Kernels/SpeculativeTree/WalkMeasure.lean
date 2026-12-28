import Kernels.SpeculativeTree.Walk
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Measure.Real

/-! The columns used by each decision. A full walk needs no final coin.
A continuation sees only strictly higher ranks. -/

namespace Lachesis.SpeculativeTree
open MeasureTheory ProbabilityTheory
noncomputable section

variable {n : Nat}

local instance : IsProbabilityMeasure (volume.restrict (Set.Ico (0 : ℝ) 1)) :=
  ⟨by simp [Real.volume_Ico]⟩

instance : IsProbabilityMeasure (uniforms n) := by unfold uniforms; infer_instance

/-- Events determined by a set of coin indices. -/
@[reducible] def seen (I : Set (Fin (n+1))) : MeasurableSpace (Fin (n+1) → ℝ) :=
  ⨆ i ∈ I, .comap (fun u => u i) inferInstance

variable {I J : Set (Fin (n+1))}

theorem seen.le : seen I ≤ MeasurableSpace.pi :=
  iSup₂_le fun i _ => (measurable_pi_apply i).comap_le

theorem seen.mono (h : I ⊆ J) : seen I ≤ seen J := biSup_mono h

theorem seen.one {i : Fin (n+1)} {S : Set ℝ} (hS : MeasurableSet S) :
    MeasurableSet[seen {i}] {u | u i ∈ S} :=
  (le_iSup₂_of_le i (Set.mem_singleton _) le_rfl : _ ≤ seen {i}) _ ⟨S, hS, rfl⟩

theorem seen.indep {A B : Set (Fin (n+1) → ℝ)} (h : Disjoint I J)
    (hA : MeasurableSet[seen I] A) (hB : MeasurableSet[seen J] B) :
    (uniforms n).real (A ∩ B) = (uniforms n).real A * (uniforms n).real B := by
  have ind : Indep (seen I) (seen J) (uniforms n) :=
    indep_iSup_of_disjoint
      (m := fun i => .comap (fun u : Fin (n+1) → ℝ => u i) inferInstance)
      (fun i => (measurable_pi_apply i).comap_le)
      (iIndepFun_pi (μ := fun _ : Fin (n+1) => volume.restrict (Set.Ico (0 : ℝ) 1))
        (X := fun _ x => x) fun _ => aemeasurable_id) h
  rw [Measure.real, (Indep_iff _ _ _).mp ind _ _ hA hB, ENNReal.toReal_mul]
  rfl

theorem coin_real (i : Fin (n+1)) {S : Set ℝ} (hS : MeasurableSet S) :
    (uniforms n).real {u | u i ∈ S} = volume.real (S ∩ Set.Ico 0 1) := by
  rw [Measure.real,
    show {u : Fin (n+1) → ℝ | u i ∈ S} = Function.eval i ⁻¹' S from rfl,
    uniforms, (measurePreserving_eval _ i).measure_preimage hS.nullMeasurableSet,
    Measure.restrict_apply hS]
  rfl

theorem constMeas {α : Type*} {m : MeasurableSpace α} (P : Prop) :
    MeasurableSet[m] {_x : α | P} := by
  let := m
  by_cases h : P <;> simp [h]

/-- Split a countable observation, keeping only reachable branches. -/
theorem measurable_branches {α β : Type*} [MeasurableSpace α] [Countable β]
    (g : α → β) (B : β → α → Prop)
    (hg : ∀ i, MeasurableSet {x | g x = i})
    (hB : ∀ i, (∃ x, g x = i) → MeasurableSet {x | B i x}) :
    MeasurableSet {x | B (g x) x} := by
  rw [show {x | B (g x) x} = ⋃ i, {x | g x = i} ∩ {x | B i x} by ext x; simp]
  apply MeasurableSet.iUnion
  intro i
  by_cases hi : ∃ x, g x = i
  · exact (hg i).inter (hB i hi)
  · push Not at hi
    simp [hi]

variable {t : Tree} {single acc p a d v : Nat} {cs : List Nat} {rank : Nat → Nat}

theorem measurable_tryChildren (hp : p < n) (B : List Nat × Option Nat → Prop) :
    MeasurableSet[seen {⟨p, Nat.lt_succ_of_lt hp⟩}]
      {u | B (tryChildren t single acc (ideal u) p a cs)} := by
  induction cs generalizing a B with
  | nil =>
    simp only [tryChildren]
    exact constMeas _
  | cons i is ih =>
    let q := t.prob p (t.token i)
    let s := fp .add a q
    let U := fun u : Fin (n+1) → ℝ => tryChildren t single acc (ideal u) p s is
    let P := fun u : Fin (n+1) → ℝ =>
      (below 0 q && ((ideal u).test p (fp .div s acc) || !below q single)) = true
    let C := fun r : List Nat × Option Nat => B (t.token i :: r.1, r.2)
    have hm : MeasurableSet[seen {⟨p, Nat.lt_succ_of_lt hp⟩}] {u | P u} := by
      cases e : below 0 q <;> cases e' : below q single <;>
        simp only [P, e, e', Bool.false_and, Bool.true_and, Bool.not_true, Bool.not_false,
          Bool.or_true, Bool.or_false]
      all_goals try exact constMeas _
      simp only [ideal, dite_eq_left hp, decide_eq_true_eq]
      exact seen.one (S := Set.Iio (value (fp .div s acc))) measurableSet_Iio
    have h : {u : Fin (n+1) → ℝ | B (tryChildren t single acc (ideal u) p a (i::is))} =
        ({u | P u} ∩ {_x | B ([], some i)}) ∪ ({u | P u}ᶜ ∩ {u | C (U u)}) := by
      ext u
      by_cases e : P u
      · simp only [Set.mem_ofPred, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
        rw [tryChildren]
        dsimp only
        rw [ite_eq_left e]
        simp [e]
      · simp only [Set.mem_ofPred, Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff]
        rw [tryChildren]
        dsimp only
        rw [ite_eq_right e]
        simp [e, C, U, s, q]
    rw [h]
    exact (hm.inter (constMeas _)).union (hm.compl.inter (ih (a := s) C))


theorem measurable_walk
    (hr : ∀ p < n, ∀ i ∈ t.children p, 0 < i ∧ i < n ∧ rank p < rank i ∧ t.token i < v)
    (hp : p < n) (B : Walk → Prop) :
    MeasurableSet[seen {j : Fin (n+1) | j.val < n ∧ rank p ≤ rank j.val}]
      {u | B (walk t single acc (ideal u) d p)} := by
  induction d generalizing p B with
  | zero =>
    simp only [walk]
    exact constMeas _
  | succ d ih =>
    let I := {j : Fin (n+1) | j.val < n ∧ rank p ≤ rank j.val}
    let g := fun u : Fin (n+1) → ℝ => tryChildren t single acc (ideal u) p 0 (t.children p)
    let C := fun (r : List Nat × Option Nat) (u : Fin (n+1) → ℝ) =>
      let marks := r.1.map (p, ·)
      B (match r.2 with
        | none => ⟨[], marks, p⟩
        | some i =>
          let w := walk t single acc (ideal u) d i
          ⟨i :: w.accepted, marks ++ w.rejected, w.stop⟩)
    simp only [walk]
    refine @measurable_branches _ _ (seen I) _ g C ?_ ?_
    · intro i
      exact seen.mono (J := I) (Set.singleton_subset_iff.mpr ⟨hp, le_rfl⟩) _
        (measurable_tryChildren hp (fun r => r = i))
    · rintro ⟨zs, _ | i⟩ ⟨u, e⟩
      · exact constMeas (B ⟨[], zs.map (p, ·), p⟩)
      · obtain ⟨_, hi, hpi, _⟩ := hr p hp i (tryChildren_accept (congrArg Prod.snd e)).1
        exact seen.mono (J := I) (I := {j : Fin (n+1) | j.val < n ∧ rank i ≤ rank j.val}) (fun _ h => ⟨h.1, hpi.le.trans h.2⟩) _
          (ih hi fun w => B ⟨i :: w.accepted, zs.map (p, ·) ++ w.rejected, w.stop⟩)

private theorem measurable_minimum {R : ℝ → Nat → Prop}
    (hm : ∀ j, MeasurableSet {x | R x j}) (k : Nat) :
    MeasurableSet {x | sInf {j | R x j} = k} := by
  have e : {x | sInf {j | R x j} = k} =
      ({x | R x k} ∩ (⋂ j, ({x | R x j}ᶜ ∪ {_x | k ≤ j}))) ∪
      ({_x | 0 = k} ∩ (⋂ j, {x | R x j}ᶜ)) := by
    ext x
    simp only [Set.mem_ofPred, Set.mem_union, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_compl_iff]
    by_cases h : Set.Nonempty {j | R x j}
    · constructor
      · rintro rfl
        exact .inl ⟨Nat.sInf_mem h, fun j => or_iff_not_imp_left.mpr fun hj =>
          Nat.sInf_le (not_not.mp hj)⟩
      · rintro (⟨hk, hle⟩ | ⟨_, he⟩)
        · exact le_antisymm (Nat.sInf_le hk)
            ((hle _).resolve_left (not_not.mpr (Nat.sInf_mem h)))
        · obtain ⟨j, hj⟩ := h
          exact (he j hj).elim
    · have he : ∀ j, ¬ R x j := fun j hj => h ⟨j, hj⟩
      simp [he]
  rw [e]
  exact ((hm k).inter (.iInter fun j => (hm j).compl.union (constMeas _))).union
    ((constMeas _).inter (.iInter fun j => (hm j).compl))

theorem measurable_scale (total k : Nat) :
    MeasurableSet[seen {Fin.last n}] {u | (ideal u).scale total = k} := by
  apply seen.one (S := {x | sInf {j | Float.Rounds Float.f32 (value total * x) j} = k})
  apply measurable_minimum
  intro j
  simp only [Float.Rounds, Set.ofPred_exists]
  apply MeasurableSet.iUnion
  intro a
  apply MeasurableSet.iUnion
  intro b
  simp only [Set.ofPred_and]
  have hm : Measurable (fun x : ℝ => value total * x) :=
    measurable_const.mul measurable_id
  exact (measurableSet_le measurable_const hm).inter
    ((measurableSet_le hm measurable_const).inter ((constMeas _).inter (constMeas _)))

theorem measurable_draw (r : Nat → Nat) (v : Nat) (B : Nat → Prop) :
    MeasurableSet[seen {Fin.last n}] {u | B (draw r v (ideal u))} := by
  let m := (v + 4095) / 4096
  let totals := (List.range m).scanl (fun a c => fp .add a (chunkSum r c)) 0
  let total := totals[m]?.getD 0
  exact @measurable_branches _ _ (seen {Fin.last n}) _
    (fun u => (ideal u).scale total)
    (fun k _ => B (draw r v ⟨fun _ _ => false, fun _ => k⟩))
    (measurable_scale total) (fun _ _ => constMeas _)

end
end Lachesis.SpeculativeTree
