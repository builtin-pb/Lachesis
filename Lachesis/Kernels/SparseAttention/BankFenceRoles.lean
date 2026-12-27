import Kernels.SparseAttention.BankFenceIssuer

namespace Lachesis.SparseAttention.Memory.Fences.Checks
open Front

variable {k : KLaunch} {t : Thread k} {q : Tree} {c r l p i j : Nat} {xs : List Nat}

private theorem tile (more : Checks q) : Checks (Tree.rotaryTile k c r l p i j q) := by
  have copies : Checks (Tree.rotaryCopies k c r l j (Tree.rotaryArrive c (i+j) l q)) :=
    batch (fun _ _ _ h => plain rfl h) (.step (by rintro _ _ _ _ _ rfl; rfl) (fun _ _ => .nil) (fun _ _ => more))
  unfold Tree.rotaryTile Tree.rotarySlots
  refine batch (fun _ _ _ h => plain rfl h) ?_
  split
  · exact .step (by intro h; cases h) (fun _ _ => .wait (.fence .nil)) fun _ _ =>
      .step (by intro h; cases h) (fun _ _ => .fence .nil) fun _ _ => plain rfl copies
  · exact .step (by intro h; cases h) (fun _ _ => .fence .nil) fun _ _ => plain rfl copies

theorem rotary : Checks (Tree.rotary t xs) := by
  iterate 7 refine plain rfl ?_
  suffices ∀ r p i, Checks (Tree.rotaryRows k t.1 (t.2.val-320) r p i xs) from this _ _ _
  induction xs with
  | nil => exact fun _ _ _ => exit
  | cons x xs ih =>
    intro r p i
    rw [Tree.rotaryRows]
    exact plain rfl (batch (fun _ _ _ h => tile h) (response (ih _ _ _)))


theorem program (hw : wp t = 8 ∨ 10 ≤ wp t) : Checks (Tree.program t xs) := by
  unfold Tree.program Tree.prologue Tree.prepare
  iterate 2 refine plain rfl ?_
  rw [if_neg (by omega),if_neg (by omega),if_neg (by omega)]
  refine plain rfl ?_
  unfold Tree.dispatch Tree.producers
  split_ifs <;> first | omega | exact issuer | exact rotary

end Lachesis.SparseAttention.Memory.Fences.Checks

