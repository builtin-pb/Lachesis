import Proofs.Kit.Realizable.Values

/-! # Host byte extraction, following TopkMask.RangeInit

Keep the little-endian expansion generic until the call to slice.
-/

namespace Lachesis.Router.History

private theorem pack (d n : Nat) (g : Nat → Nat) :
    ((List.range n).map fun i => g i * d ^ i).sum =
      ((List.range n).map g).foldr (fun w v => w + d * v) 0 := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    have scale (l : List Nat) :
        (l.map fun i => g (i + 1) * d ^ (i + 1)).sum =
          d * (l.map fun i => g (i + 1) * d ^ i).sum := by
      induction l with
      | nil => simp
      | cons i l hi =>
        rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, hi, Nat.mul_add,
          Nat.pow_succ', Nat.mul_left_comm (g (i + 1)) d]
    rw [List.range_succ_eq_map]
    simp only [List.map_cons, List.sum_cons, List.foldr_cons, List.map_map, Function.comp_def,
      Nat.pow_zero, Nat.mul_one]
    rw [← ih (fun i => g (i + 1))]
    exact congrArg (g 0 + ·) (scale _)

/-- The host packs four bytes in the order of the execution's value parts. -/
theorem byte_of_sum (f : Nat → Option (Fin 256)) (hw : ∀ i < 4, (f i).isSome)
    {b : Nat} (hb : b < 4) :
    (f b).map Fin.val = some (bits (((List.range 4).map fun i =>
      ((f i).map Fin.val).getD 0 * 256 ^ i).sum) (8 * b) 8) := by
  let g := fun i => ((f i).map Fin.val).getD 0
  let ws := (List.range 4).map g
  have h : ∀ w ∈ ws, w < 2 ^ 8 := by
    intro w h
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp h
    obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hw _ (List.mem_range.mp hi))
    unfold g; rw [ha]; exact a.isLt
  obtain ⟨a, ha⟩ := Option.isSome_iff_exists.mp (hw b hb)
  have hv : ws[b]? = some a.val := by simp [ws, g, hb, ha]
  have hx := congrArg (fun n => bits n (8 * b) 8) (pack 256 4 g)
  exact (congrArg (Option.map Fin.val) ha).trans
    (congrArg some (hx.trans (Realizable.slice _ _ h _ _ hv)).symm)

end Lachesis.Router.History
