import Kernels.SpeculativeTree.ZeroMiss

/-! The chance of an empty residual. At each row the miss term is small
only when every surviving token was proposed. Other misses contribute
zero. Accepted branches average the risks of their continuations. -/

namespace Lachesis.SpeculativeTree.Zero
open MeasureTheory
variable {x : Batch} {b K p d : Nat} {δ : ℝ} {rank : Nat → Nat}

private theorem full_nonempty (hp : p < x.nodes) (hs : Sampling x b K δ) :
    ¬∀ z, residual (x.tree b) ⟨[],[],p⟩ x.vocab z = 0 := by
  intro h
  have hm : mass (x.tree b) x.vocab p = 0 := by
    apply Finset.sum_eq_zero
    intro z hz
    have hv := Finset.mem_range.mp hz
    apply (pick_sub_zero (hs.probabilities p hp z hv)).2.2.mp
    simpa [residual, hv] using h z
  have hl := (abs_le.mp (hs.normalized p hp)).1
  linarith [hs.small]

private theorem miss_prob (ht : (x.tree b).Valid x.nodes x.vocab)
    (hn : x.nodes ≤ 1024) (hp : p < x.nodes) (hs : Sampling x b K δ) :
    let t := x.tree b
    (uniforms x.nodes).real (branch t x.single x.acc p none) *
    (uniforms x.nodes).real {_u | ∀ z, residual t (miss t p) x.vocab z = 0} ≤
      (if t.children p = [] then 0 else δ) + ((t.children p).length : ℝ) / 2^24 := by
  let t := x.tree b
  have hd : 0 ≤ δ := (abs_nonneg _).trans (hs.normalized p hp)
  by_cases he : ∀ z, residual t (miss t p) x.vocab z = 0
  · obtain ⟨hlen, h⟩ := empty_miss ht hn hp hs he
    have hne : t.children p ≠ [] := List.length_pos_iff.mp hlen
    change _ * (uniforms x.nodes).real {_u | ∀ z, residual t (miss t p) x.vocab z = 0}
      ≤ (if t.children p = [] then 0 else δ) + _
    rw [ite_eq_right hne]
    exact (mul_le_of_le_one_right measureReal_nonneg measureReal_le_one).trans h
  · dsimp only
    simp only [t] at he
    simp [he]
    split <;> positivity

theorem exhausted (ht : (x.tree b).Valid x.nodes x.vocab) (hn : x.nodes ≤ 1024)
    (hs : Sampling x b K δ)
    (hr : ∀ p < x.nodes, ∀ i ∈ (x.tree b).children p, 0 < i ∧ i < x.nodes ∧
      rank p < rank i ∧ (x.tree b).token i < x.vocab)
    (hp : p < x.nodes) :
    let t := x.tree b
    let E := walkEvent t x.single x.acc x.vocab d p (n := x.nodes)
      (fun _ _ r _ => ∀ z, r z = 0)
    let m := remaining t rank x.nodes p
    (uniforms x.nodes).real E ≤ (min d m : Nat) * δ + (m : ℝ) / 2^24 := by
  let t := x.tree b
  let R := remaining t rank x.nodes
  let E := fun d p => walkEvent t x.single x.acc x.vocab d p (n := x.nodes)
      (fun _ _ r _ => ∀ z, r z = 0)
  have hd : 0 ≤ δ := (abs_nonneg _).trans (hs.normalized p hp)
  change (uniforms x.nodes).real (E d p) ≤ (min d (R p) : Nat) * δ + (R p : ℝ) / 2^24
  induction d generalizing p with
  | zero =>
    simp [E, walkEvent, walk, t, full_nonempty hp hs]
    positivity
  | succ d ih =>
    let pr := fun c => (uniforms x.nodes).real (branch t x.single x.acc p c)
    let k := (t.children p).length
    let tail := R p - k
    let bound := ((min d tail : Nat) : ℝ) * δ + (tail : ℝ) / 2^24
    have hk : k ≤ R p := remaining_here hp
    have hpr : ∑ i ∈ (t.children p).toFinset, pr (some i) ≤ 1 := by
      have h : pr none + ∑ i ∈ (t.children p).toFinset, pr (some i) = 1 :=
        branch_total hr hp
      exact le_trans (le_add_of_nonneg_left measureReal_nonneg) h.le
    have hchild :
        ∑ i ∈ (t.children p).toFinset, pr (some i) * (uniforms x.nodes).real (E d i)
          ≤ bound := by
      calc
        _ ≤ ∑ i ∈ (t.children p).toFinset, pr (some i) * bound := by
          refine Finset.sum_le_sum fun i hi => mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
          obtain ⟨_,hn,hpi,_⟩ := hr p hp i (List.mem_toFinset.mp hi)
          have h : k + R i ≤ R p := remaining_step hp hpi
          have hle : R i ≤ tail := by unfold tail; omega
          exact (ih hn).trans (by unfold bound; gcongr)
        _ ≤ bound := by
          rw [← Finset.sum_mul]
          exact mul_le_of_le_one_left (by unfold bound; positivity) hpr
    unfold E
    rw [walk_probability (rank := rank) hr hp (fun _ _ r _ => ∀ z, r z = 0)
      (fun _ _ r => constMeas (∀ z, r z = 0))]
    refine (add_le_add (miss_prob ht hn hp hs) hchild).trans ?_
    have hsum : (k : ℝ) + tail = R p := by exact_mod_cast (Nat.add_sub_of_le hk)
    have he : (if t.children p = [] then 0 else δ) +
        ((min d tail : Nat) : ℝ) * δ ≤ ((min (d+1) (R p) : Nat) : ℝ) * δ := by
      split
      · rw [zero_add]
        have h : min d tail ≤ min (d+1) (R p) := by unfold tail; omega
        gcongr
      · rename_i h
        have hk' : 0 < k := List.length_pos_iff.mpr h
        have h' : 1 + min d tail ≤ min (d+1) (R p) := by unfold tail; omega
        conv_lhs => lhs; rw [← one_mul δ]
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast h') hd
    change ((if t.children p = [] then 0 else δ) + (k : ℝ) / 2^24) + bound ≤ _
    unfold bound
    linarith

end Lachesis.SpeculativeTree.Zero
