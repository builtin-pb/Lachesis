import Kernels.SparseAttention.MmaProfileLoop

/-! # The 64 rotary issuers in a visit -/

namespace Lachesis.SparseAttention
open Front

variable {mark : Nat → MbOp → Prop} {k : KLaunch} {t : Thread k} {rs : List Rec} {r p I a L s m j g : Nat} {jobs : List Nat}

namespace Rotary
open Lachesis.SparseAttention.Tree

def width (j : Nat) := if j = 0 then 20 else 19
def atCopy (j g : Nat) := Tree.offset width j + (10+(if j = 0 then 1 else 0)+g)

abbrev Profile (t : Thread k) (rs : List Rec) (r p I : Nat) :=
  Blocks rs (tiles k r) (rotaryTile k t.1 r (t.2.val-320) p I) width

set_option maxRecDepth 8192
set_option maxHeartbeats 800000
set_option pp.maxSteps 180

private theorem line (k : KLaunch) (c r l p I j : Nat) (q : Tree) :
    Flat (rotaryTile k c r l p I j q) q (width j) := by
  unfold rotaryTile width
  split
  · iterate 20 refine .step rfl ?_
    exact .nil
  · iterate 19 refine .step rfl ?_
    exact .nil

private theorem rows (v : Visit k s a L jobs r p I)
    (tr : Traced rs mark m (rotaryRows k t.1 (t.2.val-320) s a L jobs)) :
    ∃ w : Profile t rs r p I, Tree.Stamped mark w.items w.pos := by
  induction v with
  | @here r p I raw rest =>
    rw [rotaryRows] at tr
    exact (Traced.blocks (line k t.1 r (t.2.val-320) p I) tr.next).1
  | @later s a L raw next r p I rest ans _ ih =>
    rw [rotaryRows,ans] at tr
    have endAt := (Traced.blocks (line k t.1 s (t.2.val-320) a L) tr.next).2
    exact ih endAt.next.next.next

theorem copy (w : Profile t rs r p I) (hj : j < tiles k r) (hg : g < 8) :
    Soft.Site w.items (atCopy j g) w.m
      (rotaryCopy k t.1 (t.2.val-320) g (slot k r (index j (t.2.val-320) g)) .done) := by
  unfold atCopy
  refine w.sites j hj _ (by unfold width; split <;> omega) _ ?_
  intro tail
  unfold rotaryTile
  split <;> interval_cases g <;> rfl

theorem wait (w : Profile t rs r p I) (hj : j < tiles k r) :
    Soft.Site w.items (Tree.offset width j+8) w.m (Tree.wait t.1 229456 (I+j) .done) :=
  w.sites j hj _ (by unfold width; split <;> decide) _ (fun _ => rfl)

theorem arrive (w : Profile t rs r p I) (hj : j < tiles k r) :
    Soft.Site w.items (Tree.offset width j+(width j-1)) w.m
      (rotaryArrive t.1 (I+j) (t.2.val-320) .done) := by
  refine w.sites j hj _ (by unfold width; split <;> decide) _ ?_
  intro tail
  unfold width rotaryTile
  split <;> rfl

end Rotary

theorem Visit.rotary (v : Visit k t.1 0 0 jobs r p I)
    (tr : Tree.Traced rs mark 0 (Tree.program t jobs)) (hw : 10 ≤ wp t) :
    ∃ w : Rotary.Profile t rs r p I, Tree.Stamped mark w.items w.pos := by
  unfold Tree.program at tr
  have p := tr.prologue
  rw [Tree.dispatch,ite_eq_right (by omega : ¬wp t < 4),ite_eq_right (by omega : ¬wp t < 8),
    Tree.producers,ite_eq_right (by omega : wp t ≠ 9),ite_eq_right (by omega : wp t ≠ 8),
    Tree.rotary] at p
  exact Rotary.rows v p.next.next.next.next.next.next.next

end Lachesis.SparseAttention
#print axioms Lachesis.SparseAttention.Visit.rotary
