import Kernels.SpeculativeTree.Spec

/-! The two fallbacks search backwards. A failed search in the first
crossing chunk means that every included subtotal is zero, which could
only cross a negative threshold. -/

namespace Lachesis.SpeculativeTree
namespace Zero
variable {r : Nat → Nat} {v : Nat} {u : Coins}

private theorem sum_zero {f : Nat → Nat} {xs : List Nat} (h : ∀ i ∈ xs, f i = 0) :
    xs.foldl (fun a i => fp .add a (f i)) 0 = 0 := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    rw [List.foldl_cons, h _ List.mem_cons_self, show fp .add 0 0 = 0 by rfl]
    exact ih fun j hj => h j (List.mem_cons_of_mem _ hj)

private theorem tree_zero {a h : Nat} (hr : ∀ z < 2^h, r (a+z) = 0) :
    balanced r h a = 0 := by
  induction h generalizing a with
  | zero => exact hr 0 (by decide)
  | succ h ih =>
    rw [pow_succ] at hr
    rw [balanced, ih (fun z hz => hr z (by omega)), ih (a := a+2^h)]
    · rfl
    · intro z hz
      rw [Nat.add_assoc]
      exact hr _ (by omega)

private theorem prefix_zero {m j : Nat} (hr : ∀ z < 4096*j, r z = 0) :
    ((List.range m).scanl (fun a c => fp .add a (chunkSum r c)) 0)[j]?.getD 0 = 0 := by
  rw [List.getElem?_scanl]
  split
  · apply sum_zero
    intro c hc
    rw [List.take_range, List.mem_range] at hc
    apply sum_zero
    intro w hw
    rw [List.mem_range] at hw
    apply tree_zero
    intro z hz
    exact hr _ (by norm_num at hz; omega)
  · rfl

private theorem last_none {n : Nat}
    (h : ¬below 0 (r (((List.range n).reverse.find? fun z => below 0 (r z)).getD (v-1)))) :
    ((List.range n).reverse.find? fun z => below 0 (r z)).getD (v-1) = v-1 ∧
    ∀ z < n, ¬below 0 (r z) := by
  cases e : (List.range n).reverse.find? fun z => below 0 (r z) with
  | none =>
    exact ⟨rfl, fun z hz => List.find?_eq_none.mp e _ (by simpa using hz)⟩
  | some z =>
    rw [e] at h
    exact (h (List.find?_some (p := fun z => below 0 (r z)) e)).elim

/-- Deterministically identify the token. A nonnegative threshold
strengthens this to complete exhaustion of the residual. -/
theorem draw_zero (hr : ∀ z, (¬below 0 (r z)) → r z = 0)
    (hout : ∀ z, v ≤ z → r z = 0) (h : ¬below 0 (r (draw r v u))) :
    draw r v u = v - 1 ∧
    let m := (v + 4095) / 4096
    let s := ((List.range m).scanl (fun a c => fp .add a (chunkSum r c)) 0)[m]?.getD 0
    (¬below (u.scale s) 0) → ∀ z, r z = 0 := by
  let m := (v + 4095) / 4096
  let before := fun c : Nat =>
    ((List.range m).scanl (fun a i => fp .add a (chunkSum r i)) 0)[c]?.getD 0
  let y := u.scale (before m)
  let last := fun n => ((List.range n).reverse.find? fun z => below 0 (r z)).getD (v-1)
  rw [draw] at h ⊢
  dsimp only at h ⊢
  cases e : (List.range m).find? (fun c => below y (before (c+1))) with
  | none =>
    rw [e] at h
    obtain ⟨he, hm⟩ := last_none (r := r) (v := v) (n := v) h
    exact ⟨he, fun _ z => if hz : z < v then hr z (hm z hz) else hout z (not_lt.mp hz)⟩
  | some c =>
    rw [e] at h
    let stop := min v (4096*(c+1))
    let test := fun z => below 0 (r z) && below y (fp .add (before c) (inclusive r z))
    have hc : below y (before (c+1)) := List.find?_some (p := fun c => below y (before (c+1))) e
    change ¬below 0 (r (((List.range' (4096*c) (stop - 4096*c)).find? test).getD (last stop))) at h
    change ((List.range' (4096*c) (stop - 4096*c)).find? test).getD (last stop) = _ ∧ _
    cases f : (List.range' (4096*c) (stop - 4096*c)).find? test with
    | some z =>
      rw [f] at h
      exact (h (Bool.and_eq_true_iff.mp (List.find?_some (p := test) f)).1).elim
    | none =>
      rw [f] at h
      obtain ⟨he, hm⟩ := last_none (r := r) (v := v) (n := stop) h
      refine ⟨he, fun hy => ?_⟩
      have hz : before (c+1) = 0 := by
        apply prefix_zero
        intro z hz
        exact if hv : z < v then hr z (hm z (lt_min hv hz)) else hout z (not_lt.mp hv)
      rw [hz] at hc
      exact (hy hc).elim

end Zero
end Lachesis.SpeculativeTree
