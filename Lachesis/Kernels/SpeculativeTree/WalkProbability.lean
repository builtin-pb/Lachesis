import Kernels.SpeculativeTree.WalkMeasure

/-! Condition the walk on the current node. The marks at that node
disappear completely from the stopped distribution after acceptance. -/

namespace Lachesis.SpeculativeTree
open MeasureTheory
noncomputable section

variable {n v single acc d p i : Nat} {t : Tree} {rank : Nat → Nat}

/-- The accepted node ids, the stop, the residual and the coins. -/
def walkEvent (t : Tree) (single acc v d p : Nat)
    (B : List Nat → Nat → (Nat → Nat) → (Fin (n+1) → ℝ) → Prop) :
    Set (Fin (n+1) → ℝ) :=
  {u | let w := walk t single acc (ideal u) d p
       B w.accepted w.stop (residual t w v) u}

def branch (t : Tree) (single acc p : Nat) (c : Option Nat) :
    Set (Fin (n+1) → ℝ) :=
  {u | (tryChildren t single acc (ideal u) p 0 (t.children p)).2 = c}

def miss (t : Tree) (p : Nat) : Walk :=
  ⟨[], ((t.children p).map t.token).map (p, ·), p⟩

variable
    (hr : ∀ p < n, ∀ i ∈ t.children p, 0 < i ∧ i < n ∧ rank p < rank i ∧ t.token i < v)
    (hp : p < n)
    (B : List Nat → Nat → (Nat → Nat) → (Fin (n+1) → ℝ) → Prop)
    (hB : ∀ L p r, MeasurableSet[seen {Fin.last n}] {u | B L p r u})

include hr hp hB in
theorem measurable_walkEvent :
    MeasurableSet[seen {j : Fin (n+1) |
      (j.val < n ∧ rank p ≤ rank j.val) ∨ j = Fin.last n}]
      (walkEvent t single acc v d p B) := by
  let I := {j : Fin (n+1) | (j.val < n ∧ rank p ≤ rank j.val) ∨ j = Fin.last n}
  let G := fun u : Fin (n+1) → ℝ => walk t single acc (ideal u) d p
  let C := fun w : Walk => B w.accepted w.stop (residual t w v)
  let : Countable Walk := Function.Injective.countable
    (f := fun w => (w.accepted, w.rejected, w.stop)) (by rintro ⟨_,_,_⟩ ⟨_,_,_⟩ h; simpa using h)
  exact @measurable_branches _ _ (seen I) _ G C
    (fun w => seen.mono (fun _ hj => Or.inl hj) _ (measurable_walk hr hp (fun z => z = w)))
    (fun _ _ => seen.mono (J := I) (Set.singleton_subset_iff.mpr (Or.inr rfl)) _ (hB _ _ _))

include hr hp hB in
theorem walk_probability :
    (uniforms n).real (walkEvent t single acc v (d+1) p B) =
      (uniforms n).real (branch t single acc p none) *
        (uniforms n).real {u | B [] p (residual t (miss t p) v) u} +
      ∑ i ∈ (t.children p).toFinset, (uniforms n).real (branch t single acc p (some i)) *
        (uniforms n).real (walkEvent t single acc v d i (fun L => B (i :: L))) := by
  let I : Fin (n+1) := ⟨p, Nat.lt_succ_of_lt hp⟩
  let choice := branch (n := n) t single acc p
  let options := insert (none : Option Nat) ((t.children p).toFinset.image some)
  let next : Option Nat → Set (Fin (n+1) → ℝ) := fun c =>
    match c with
    | none => {u | B [] p (residual t (miss t p) v) u}
    | some i => walkEvent t single acc v d i (fun L => B (i :: L))
  have split_event : walkEvent t single acc v (d+1) p B =
      ⋃ c ∈ options, choice c ∩ next c := by
    ext u
    simp only [walkEvent, Set.mem_ofPred, Set.mem_iUnion, Set.mem_inter_iff, choice,
      branch, walk]
    generalize he : tryChildren t single acc (ideal u) p 0 (t.children p) = z
    obtain ⟨zs, _ | i⟩ := z
    · have hz : zs = (t.children p).map t.token := by
        have hz := tryChildren_none (congrArg Prod.snd he)
        rwa [he] at hz
      rw [hz]
      simp [options, next, miss]
    · obtain ⟨hi,_⟩ := tryChildren_accept (congrArg Prod.snd he)
      obtain ⟨_, hin, hpi, _⟩ := hr p hp i hi
      let w := walk t single acc (ideal u) d i
      have hn : p ≠ w.stop := fun e => (hpi.trans_le
        (walk_stop (d := d) (single := single) (acc := acc) (u := ideal u) hr hin).2).ne
        (congrArg rank e)
      have heq : residual t ⟨i :: w.accepted, zs.map (p, ·) ++ w.rejected, w.stop⟩ v =
          residual t w v := by
        funext z
        simp [residual, hn]
      change B _ _ (residual t ⟨i :: w.accepted, zs.map (p, ·) ++ w.rejected, w.stop⟩ v) u ↔ _
      rw [heq]
      simp [options, hi, next, walkEvent, w]
  have hm : ∀ c, MeasurableSet[seen {I}] (choice c) :=
    fun c => measurable_tryChildren hp (fun pair => pair.2 = c)
  have hN : ∀ c ∈ options, MeasurableSet[seen {j | j ≠ I}] (next c) := by
    rintro (_ | i) hc
    · apply seen.mono (I := {Fin.last n}) (J := {j | j ≠ I}) _ _ (hB _ _ _)
      exact Set.singleton_subset_iff.mpr (fun h => by
        have := congrArg Fin.val h
        simp [I] at this
        omega)
    · have hi : i ∈ t.children p := by simpa [options] using hc
      obtain ⟨_, hin, hpi, _⟩ := hr p hp i hi
      refine seen.mono (J := {j | j ≠ I}) ?_ _
        (measurable_walkEvent (d := d) (single := single) (acc := acc) hr hin
          (fun L => B (i :: L)) (fun _ _ _ => hB _ _ _))
      rintro j (hj | rfl) e
      · subst j
        exact (not_le_of_gt hpi) hj.2
      · have := congrArg Fin.val e
        simp [I] at this
        omega
  have hdis : Set.PairwiseDisjoint (↑options) (fun c => choice c ∩ next c) := by
    intro i _ j _ h
    exact Set.disjoint_left.mpr (fun u hi hj => h (hi.1.symm.trans hj.1))
  rw [split_event, measureReal_biUnion_finset hdis
    (fun c hc => (seen.le _ (hm c)).inter (seen.le _ (hN c hc)))]
  rw [Finset.sum_congr rfl (fun c hc => seen.indep
    (show Disjoint {I} {j | j ≠ I} by simp) (hm c) (hN c hc))]
  unfold options
  rw [Finset.sum_insert (by simp), Finset.sum_image (fun _ _ _ _ h => Option.some.inj h)]

include hr hp in
theorem branch_total :
    (uniforms n).real (branch t single acc p none) +
    ∑ i ∈ (t.children p).toFinset, (uniforms n).real (branch t single acc p (some i)) = 1 := by
  simpa [walkEvent] using (walk_probability (d := 0) (single := single) (acc := acc)
    hr hp (fun _ _ _ _ => True) (fun _ _ _ => constMeas True)).symm

end
end Lachesis.SpeculativeTree
