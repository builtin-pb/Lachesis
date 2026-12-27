import Kernels.GatedDelta.Rules

/-! # Local temporaries

Stepping through a straight-line group can add many registers.
The continuation names the new ones it needs. Prove just one
range test for all the registers inherited from before the group. -/

namespace Lachesis.GatedDelta.Walk
open Front Flow

variable {e : Env Nat Loc} {pc m n : Nat} {q : Tree}
  {b base keep : Regs} {cut bound : Nat}

private theorem below {x v : Nat} (lim : base.all (fun z => z.1 < bound) = true)
    (hx : base.lookup x = some v) : x < bound := by
  obtain ⟨l, r, rfl, -⟩ := List.lookup_eq_some_iff.mp hx
  exact of_decide_eq_true (List.all_eq_true.mp lim (x,v) (by simp))

private theorem over {x : Nat} (lim : b.all (fun z => bound ≤ z.1) = true)
    (hx : x < bound) : b.lookup x = none := by
  cases hv : b.lookup x with
  | none => rfl
  | some v =>
    obtain ⟨l, r, rfl, -⟩ := List.lookup_eq_some_iff.mp hv
    exact (Nat.not_le_of_lt hx (of_decide_eq_true (List.all_eq_true.mp lim (x,v) (by simp)))).elim

theorem select (cut bound : Nat) (cont : Walk e n pc m (keep ++ base) q)
    (low : base.all (fun z => z.1 < bound) = true)
    (high : (b.take cut).all (fun z => bound ≤ z.1) = true)
    (tail : b.drop cut = base)
    (saved : Keeps b keep) : Walk e n pc m b q := by
  intro s hs
  refine cont s ⟨hs.pc, hs.mt, ?_, trivial⟩
  intro x v hx
  apply hs.kn
  rw [List.lookup_append] at hx
  cases h : keep.lookup x with
  | some y =>
    rw [h, Option.some_or] at hx
    cases hx
    exact saved.lookup h
  | none =>
    rw [h, Option.none_or] at hx
    have key := over high (below low hx)
    calc
      _ = (b.take cut ++ b.drop cut).lookup x := by rw [List.take_append_drop]
      _ = _ := by rw [List.lookup_append, key, Option.none_or, tail]; exact hx

end Lachesis.GatedDelta.Walk
