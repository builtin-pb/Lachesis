import Kernels.SpeculativeTree.LawWalkStep
import Kernels.SpeculativeTree.LawWalkBudget

/-! Total variation of the emitted list given the residual draw estimate.
At each row, change the branch weights before changing the continuations.
This gives the draw at a stop its true stopping probability. -/

namespace Lachesis.SpeculativeTree
open Front MeasureTheory
noncomputable section
open scoped Classical

namespace Cuts

private theorem combine {s : Finset Nat} {w f b : Nat → ℝ} {u r g y e B : ℝ}
    (ha : |u - (r*g + ∑ i ∈ s, w i*f i)| ≤ e)
    (hw : r + ∑ i ∈ s, w i = 1)
    (hn : ∀ i ∈ s, 0 ≤ w i)
    (hc : ∀ i ∈ s, |f i - b i| ≤ B) :
    |u - (y + ∑ i ∈ s, w i*b i)| ≤ e + (|r*g - y| + (1-r)*B) := by
  refine (abs_sub_le _ _ _).trans (add_le_add ha ?_)
  rw [add_sub_add_comm, ← Finset.sum_sub_distrib]
  refine (abs_add_le _ _).trans (add_le_add le_rfl ?_)
  rw [show 1-r = ∑ i ∈ s, w i by linarith, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
  rw [← mul_sub, abs_mul, abs_of_nonneg (hn i hi)]
  exact mul_le_mul_of_nonneg_left (hc i hi) (hn i hi)

private def shared (x : Batch) (K : Nat) :=
  ((min K 4096 + min K 1024 + 3*x.chunks + 165 : Nat) : ℝ) / 2^24

variable {x : Batch} {b K p d : Nat} {δ : ℝ}

private theorem stop_bound (hdraw : DrawBound x b K δ) (w : Walk) (hp : w.stop < x.nodes)
    (A : Set (List Nat)) :
    let t := x.tree b
    let r := stopWeight t x.vocab w
    let e := |r * finish t x.nodes x.vocab w A - stopped t x.vocab w A|
    e ≤ r * (shared x K + (K : ℝ)/2^24) + 1/2^140 ∧
    e ≤ r * (shared x K + δ) + min r (1/2) * ((K : ℝ)/2^24) + 1/2^140 :=
  hdraw w hp {z | [z] ∈ A}

private theorem full_bound (hs : Sampling x b K δ) (hdraw : DrawBound x b K δ)
    (hp : p < x.nodes) (A : Set (List Nat)) (h : d = 0 ∨ (x.tree b).children p = [])
    (m : Nat) :
    let t := x.tree b
    |chance t x.nodes x.vocab d p A - target t x.vocab (d+1) p A| ≤
      cost δ ((K : ℝ)/2^24) (shared x K) d m := by
  have he := stop_bound hdraw ⟨[],[],p⟩ hp A
  dsimp only at he ⊢
  rw [chance_full h, target_full (hs.probabilities p hp) h]
  rw [full_stop hs hp,one_mul] at he
  exact cost_full ((abs_nonneg _).trans (hs.normalized p hp)) (by positivity) he

private theorem reached {rank : Nat → Nat}
    (ht : (x.tree b).Valid x.nodes x.vocab) (hn : x.nodes ≤ 1024)
    (hs : Sampling x b K δ) (hdraw : DrawBound x b K δ)
    (hr : ∀ p < x.nodes, ∀ i ∈ (x.tree b).children p, 0 < i ∧ i < x.nodes ∧
      rank p < rank i ∧ (x.tree b).token i < x.vocab)
    (hp : p < x.nodes) (A : Set (List Nat)) :
    let t := x.tree b
    |chance t x.nodes x.vocab d p A - target t x.vocab (d+1) p A| ≤
      cost δ ((K : ℝ)/2^24) (shared x K) d (remaining t rank x.nodes p) := by
  induction d generalizing p A with
  | zero => exact full_bound hs hdraw hp A (.inl rfl) _
  | succ d ih =>
    by_cases empty : (x.tree b).children p = []
    · exact full_bound hs hdraw hp A (.inr empty) _
    let t := x.tree b
    let cs := t.children p
    let m := remaining t rank x.nodes p
    let g := finish t x.nodes x.vocab (miss t p) A
    let y := stopped t x.vocab (miss t p) A
    let f := fun i => chance t x.nodes x.vocab d i {zs | t.token i :: zs ∈ A}
    let b' := fun i => target t x.vocab (d+1) i {zs | t.token i :: zs ∈ A}
    let B := cost δ ((K:ℝ)/2^24) (shared x K) d (m - cs.length)
    have hd : 0 ≤ δ := (abs_nonneg _).trans (hs.normalized p hp)
    have hk : 0 ≤ (K:ℝ)/2^24 := by positivity
    have hchild : ∀ i ∈ cs.toFinset, |f i - b' i| ≤ B := by
      intro i hi
      obtain ⟨_,hin,hpi,_⟩ := hr p hp i (List.mem_toFinset.mp hi)
      have h : cs.length + remaining (x.tree b) rank x.nodes i ≤ m := remaining_step hp hpi
      exact (ih hin {zs | t.token i :: zs ∈ A}).trans (cost_mono hd hk (by omega))
    have hweights := weight_change ht hn hs hp f g
      (fun _ => ⟨measureReal_nonneg,measureReal_le_one⟩)
      ⟨measureReal_nonneg,measureReal_le_one⟩
    have hw := stop_total ht hp (hs.distinct p hp) (hs.probabilities p hp) (mass_pos hs hp)
    have hstop := stop_bound hdraw (miss t p) hp A
    have hcost := cost_step (d := d) (m := m) hd hk (stop_unit ht hs hp)
      (List.length_pos_iff.mpr empty) (remaining_here hp) hstop
    dsimp only
    rw [chance_step hr hp, target_step ht hp (hs.distinct p hp) (hs.probabilities p hp)]
    exact (combine (y := y) hweights hw (weight_nonneg ht hs hp) hchild).trans hcost

private theorem within_budget (h0 : 0 < x.nodes) (hx : 0 < x.depth) (hn : x.nodes ≤ 1024)
    (hd : 0 ≤ δ) (K : Nat) {m : Nat} (hm : m ≤ x.nodes - 1) :
    cost δ ((K:ℝ)/2^24) (shared x K) (x.depth-1) m ≤ budget x K δ := by
  have hle : min (x.depth-1) m + 1 ≤ min x.depth x.nodes := by omega
  have hw : ((min (x.depth-1) m : Nat):ℝ) * δ + (m:ℝ)/2^24 ≤ walkBudget x δ := by
    unfold walkBudget
    gcongr
  have hh : shared x K + (((min (x.depth-1) m : Nat):ℝ)+1) / 2^140 ≤
      ((min K 4096 + min K 1024 + 3*x.chunks + 166 : Nat) : ℝ) / 2^24 := by
    have hv : ((min (x.depth-1) m : Nat):ℝ)+1 ≤ 1024 := by
      exact_mod_cast (show min (x.depth-1) m + 1 ≤ 1024 by omega)
    unfold shared
    push_cast at hv ⊢
    linarith
  have hp : (1/2:ℝ)^(min x.depth x.nodes) ≤ (1/2:ℝ)^(min (x.depth-1) m + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
  unfold cost budget
  dsimp only
  rw [add_right_comm (walkBudget x δ), add_assoc (_ * _ + _) (shared x K)]
  exact add_le_add (add_le_add hw hh) (by gcongr)

end Cuts

open Cuts

/-- The target comparison reduces to the weighted, single-distribution
residual estimate, without any independence assumption on reached rows
other than the independent uniform columns in the statement. -/
theorem law_of_drawBound {x : Batch} {k : KLaunch} (input : x.Inputs k) {b K : Nat}
    (hb : b < x.size) {δ : ℝ} (sampled : Sampling x b K δ) (hdraw : DrawBound x b K δ) :
    ∀ A : Set (List Nat),
      let event := {u : Fin (x.nodes+1) → ℝ | emitted x b (ideal u) ∈ A}
      MeasurableSet event ∧
      |(uniforms x.nodes).real event - target (x.tree b) x.vocab x.depth 0 A| ≤
        budget x K δ := by
  intro A
  let t := x.tree b
  let d := x.depth - 1
  have ht := input.trees b hb
  have h0 : 0 < x.nodes := Nat.pos_of_mul_pos_left input.batch.1
  have hn : x.nodes ≤ 1024 :=
    (Nat.le_mul_of_pos_left _ (Nat.zero_lt_of_lt hb)).trans input.batch.2
  obtain ⟨rank,hr⟩ := ht.acyclic
  dsimp only [emitted]
  rw [sampled.unit.1, sampled.unit.2]
  constructor
  · exact seen.le _ (measurable_walkEvent (single := 0x3f800000) (acc := 0x3f800000)
      (d := d) hr h0 (fun L _ r u => L.map t.token ++ [draw r x.vocab (ideal u)] ∈ A)
      (fun L _ r => measurable_draw r x.vocab (fun z => L.map t.token ++ [z] ∈ A)))
  · have h := reached (d := d) ht hn sampled hdraw hr h0 A
    dsimp only at h
    rw [show d+1 = x.depth from Nat.sub_add_cancel input.depth.1] at h
    exact h.trans (within_budget h0 input.depth.1 hn
      ((abs_nonneg _).trans (sampled.normalized 0 h0)) K (remaining_le ht))

#print axioms law_of_drawBound
end
end Lachesis.SpeculativeTree
