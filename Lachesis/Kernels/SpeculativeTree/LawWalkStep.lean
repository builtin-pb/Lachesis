import Kernels.SpeculativeTree.DrawBound
import Kernels.SpeculativeTree.WalkBudget
import Kernels.SpeculativeTree.LawWalkCuts
import Kernels.SpeculativeTree.LawWalkMix
import Kernels.SpeculativeTree.LawWalkTarget

/-! The event presented to a continuation records the accepted prefix.
The first change of measure adjusts the current branch weights while
holding all conditional probabilities fixed. -/

namespace Lachesis.SpeculativeTree.Cuts
open MeasureTheory
open Lachesis.Float
noncomputable section
open scoped Classical

variable {x : Batch} {b K n v d p : Nat} {δ : ℝ} {t : Tree} {rank : Nat → Nat}

def chance (t : Tree) (n v d p : Nat) (A : Set (List Nat)) :=
  (uniforms n).real (walkEvent t 0x3f800000 0x3f800000 v d p
    (fun L _ r u => L.map t.token ++ [draw r v (ideal u)] ∈ A))

def finish (t : Tree) (n v : Nat) (w : Walk) (A : Set (List Nat)) :=
  (uniforms n).real {u | [draw (residual t w v) v (ideal u)] ∈ A}

theorem chance_step
    (hr : ∀ p < n, ∀ i ∈ t.children p, 0 < i ∧ i < n ∧ rank p < rank i ∧ t.token i < v)
    (hp : p < n) (A : Set (List Nat)) :
    let pr := fun c => (uniforms n).real (branch t 0x3f800000 0x3f800000 p c)
    chance t n v (d+1) p A =
      pr none * finish t n v (miss t p) A +
      ∑ i ∈ (t.children p).toFinset, pr (some i) * chance t n v d i {zs | t.token i :: zs ∈ A} :=
  walk_probability (single := 0x3f800000) (acc := 0x3f800000) (d := d) hr hp
    (fun L _ r u => L.map t.token ++ [draw r v (ideal u)] ∈ A)
    (fun L _ r => measurable_draw r v (fun z => L.map t.token ++ [z] ∈ A))

theorem chance_full (h : d = 0 ∨ t.children p = []) (A : Set (List Nat)) :
    chance t n v d p A = finish t n v ⟨[],[],p⟩ A := by
  cases d with
  | zero => rfl
  | succ d =>
    have he := h.resolve_left (by simp)
    simp [chance, walkEvent, walk, he, tryChildren, finish]

theorem mass_pos (hs : Sampling x b K δ) (hp : p < x.nodes) :
    0 < mass (x.tree b) x.vocab p := by
  linarith [(abs_le.mp (hs.normalized p hp)).1,hs.small]

theorem weight_nonneg (ht : (x.tree b).Valid x.nodes x.vocab)
    (hs : Sampling x b K δ) (hp : p < x.nodes) :
    ∀ i ∈ ((x.tree b).children p).toFinset, 0 ≤ weight (x.tree b) x.vocab p i := by
  obtain ⟨rank,hr⟩ := ht.acyclic
  exact fun i hi => div_nonneg
    (hs.probabilities p hp _ (hr p hp i (List.mem_toFinset.mp hi)).2.2.2).2
    (mass_pos hs hp).le

theorem full_stop (hs : Sampling x b K δ) (hp : p < x.nodes) :
    stopWeight (x.tree b) x.vocab ⟨[],[],p⟩ = 1 := by
  have he : (∑ z ∈ Finset.range x.vocab,
      value (residual (x.tree b) ⟨[],[],p⟩ x.vocab z)) = mass (x.tree b) x.vocab p := by
    refine Finset.sum_congr rfl fun z hz => ?_
    have hv := Finset.mem_range.mp hz
    simpa [residual,hv] using (pick_sub_zero (hs.probabilities p hp z hv)).2.1
  rw [stopWeight, he]
  exact div_self (mass_pos hs hp).ne'

theorem stop_unit (ht : (x.tree b).Valid x.nodes x.vocab)
    (hs : Sampling x b K δ) (hp : p < x.nodes) :
    stopWeight (x.tree b) x.vocab (miss (x.tree b) p) ∈ Set.Icc (0:ℝ) 1 := by
  constructor
  · refine div_nonneg (Finset.sum_nonneg fun z hz => ?_) (mass_pos hs hp).le
    have hv := Finset.mem_range.mp hz
    have hq := hs.probabilities p hp z hv
    rw [miss_value hv hq]
    exact ite_nonneg le_rfl hq.2
  · have h := stop_total ht hp (hs.distinct p hp) (hs.probabilities p hp) (mass_pos hs hp)
    exact (le_add_of_nonneg_right (Finset.sum_nonneg (weight_nonneg ht hs hp))).trans h.le

theorem weight_change (ht : (x.tree b).Valid x.nodes x.vocab) (hn : x.nodes ≤ 1024)
    (hs : Sampling x b K δ) (hp : p < x.nodes) (f : Nat → ℝ) (g : ℝ)
    (hf : ∀ i, f i ∈ Set.Icc (0:ℝ) 1) (hg : g ∈ Set.Icc (0:ℝ) 1) :
    let t := x.tree b
    let pr := fun c => (uniforms x.nodes).real (branch t 0x3f800000 0x3f800000 p c)
    |(pr none * g + ∑ i ∈ (t.children p).toFinset, pr (some i) * f i) -
      (stopWeight t x.vocab (miss t p) * g +
        ∑ i ∈ (t.children p).toFinset, weight t x.vocab p i * f i)| ≤
      δ + ((t.children p).length : ℝ) / 2^24 := by
  let t := x.tree b
  let S := mass t x.vocab p
  let cs := t.children p
  have hm : 0 < S := mass_pos hs hp
  have hr := (stop_unit ht hs hp).1
  have hw := stop_total ht hp (hs.distinct p hp) (hs.probabilities p hp) hm
  obtain ⟨rank,htree⟩ := ht.acyclic
  refine mixture (branch_total htree hp) hw hr (weight_nonneg ht hs hp)
    (hs.normalized p hp) ?_ hf hg
  intro f hf
  have he : ∀ i, S * weight t x.vocab p i = value (t.prob p (t.token i)) :=
    fun i => mul_div_cancel₀ _ hm.ne'
  have hd : cs.Nodup := List.Nodup.of_map t.token (hs.distinct p hp)
  have hl : cs.length ≤ 1024 := by
    have h := (remaining_here (t := t) (rank := rank) hp).trans (remaining_le ht)
    exact h.trans (by omega)
  have hsum : (cs.map (fun i => value (t.prob p (t.token i)))).sum ≤ (3:ℝ)/2 := by
    rw [← List.sum_toFinset _ hd]
    simp_rw [← he, ← Finset.mul_sum]
    have hb : ∑ i ∈ cs.toFinset, weight t x.vocab p i ≤ 1 :=
      (le_add_of_nonneg_left hr).trans hw.le
    exact (mul_le_of_le_one_right hm.le hb).trans
      (by unfold S t; linarith [(abs_le.mp (hs.normalized p hp)).2, hs.small])
  have hq := fun i hi => hs.probabilities p hp _ (htree p hp i hi).2.2.2
  unfold S t at he
  simpa only [he] using branch_error hp hq hd hl hsum f hf

end
end Lachesis.SpeculativeTree.Cuts
