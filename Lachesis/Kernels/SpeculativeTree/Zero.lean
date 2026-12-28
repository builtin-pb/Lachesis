import Kernels.SpeculativeTree.ZeroPath
import Kernels.SpeculativeTree.ZeroRisk
import Kernels.SpeculativeTree.FPRounds

namespace Lachesis.SpeculativeTree
open Front MeasureTheory

/-- With thresholds 1 and 1 and distinct sibling tokens, only the trailing
token can have zero target weight, and then it is the last vocabulary id. Bound the probability of any such token in
one call for one request with independent continuous uniforms. -/
theorem zero_weight {x : Batch} {k : KLaunch} (input : x.Inputs k) {b K : Nat}
    (hb : b < x.size) {δ : ℝ} (sampled : Sampling x b K δ) :
    (∀ u i z, zeroAt x b u i z → i + 1 = (emitted x b u).length ∧ z = x.vocab - 1) ∧
    let event := {u : Fin (x.nodes+1) → ℝ | ∃ i z, zeroAt x b (ideal u) i z}
    MeasurableSet event ∧ (uniforms x.nodes).real event ≤ walkBudget x δ := by
  let t := x.tree b
  let n := x.nodes
  let d := x.depth - 1
  have ht := input.trees b hb
  have h0 : 0 < x.nodes := Nat.pos_of_mul_pos_left input.batch.1
  have hn : x.nodes ≤ 1024 :=
    (Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt hb)).trans input.batch.2
  obtain ⟨rank, hr⟩ := ht.acyclic
  refine ⟨fun u i z hz => ?_, ?_⟩
  · obtain ⟨hi,he,_⟩ := Zero.last_prediction ht h0 sampled hz
    exact ⟨hi,he⟩
  let B := fun (L : List Nat) (_p : Nat) (r : Nat → Nat) (u : Fin (n+1) → ℝ) =>
    ∃ i z : Nat, (L.map t.token ++ [draw r x.vocab (ideal u)])[i]? = some z ∧
      ∃ p, (0 :: L)[i]? = some p ∧ value (t.prob p z) = 0
  let A := {u : Fin (n+1) → ℝ | ∃ i z, zeroAt x b (ideal u) i z}
  change MeasurableSet A ∧ (uniforms n).real A ≤ walkBudget x δ
  constructor
  · have hm : ∀ L p r, MeasurableSet[seen {Fin.last n}] {u | B L p r u} := by
      intro L p r
      exact measurable_draw r x.vocab (fun y =>
        ∃ i z : Nat, (L.map t.token ++ [y])[i]? = some z ∧
          ∃ p, (0 :: L)[i]? = some p ∧ value (t.prob p z) = 0)
    exact seen.le _ (measurable_walkEvent (single := x.single) (acc := x.acc) (d := d)
      hr h0 B hm)
  let E := walkEvent t x.single x.acc x.vocab d 0 (n := n) (fun _ _ r _ => ∀ z, r z = 0)
  let F := {u : Fin (n+1) → ℝ | u (Fin.last n) ∈ Set.Iio 0}
  have hF : (uniforms n).real F = 0 := by
    unfold F
    rw [coin_real _ measurableSet_Iio,
      show Set.Iio (0 : ℝ) ∩ Set.Ico 0 1 = ∅ from
        Set.eq_empty_of_forall_notMem fun _ h => not_lt.mpr h.2.1 h.1, measureReal_empty]
  have hA : A ⊆ E ∪ F := by
    rintro u ⟨i,z,hz⟩
    rcases lt_or_ge (u (Fin.last n)) 0 with hu | hu
    · exact .inr hu
    left
    let w := walk t x.single x.acc (ideal u) d 0
    have hstop : w.stop < n := (walk_stop (d := d) (single := x.single) (acc := x.acc)
      (u := ideal u) hr h0).1
    have hnon := Zero.residual_nonneg (w := w) (sampled.probabilities _ hstop)
    exact (Zero.last_prediction ht h0 sampled hz).2.2
      (scale_nonneg (mul_nonneg (Zero.total_nonneg hnon x.chunks) hu))
  have hd : 0 ≤ δ := (abs_nonneg _).trans (sampled.normalized 0 h0)
  refine ((measureReal_mono hA).trans (measureReal_union_le _ _)).trans ?_
  rw [hF, add_zero]
  refine (Zero.exhausted (d := d) ht hn sampled hr h0).trans ?_
  have h := remaining_le (rank := rank) (p := 0) ht
  unfold walkBudget
  dsimp only [d]
  gcongr

#print axioms zero_weight

end Lachesis.SpeculativeTree
