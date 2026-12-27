import Kernels.SparseAttention.MmaProfileLoop

/-! # The four gather issuers in a visit
The free-stage waits add one action on tile 1 and tile 2. A skipped
group issues two completion signals instead of 32 gather4 copies. -/

namespace Lachesis.SparseAttention
open Front

variable {mark : Nat → MbOp → Prop} {k : KLaunch} {t : Thread k} {rs : List Rec} {r p I a L s m j g i : Nat} {jobs : List Nat}

namespace Gather
open Lachesis.SparseAttention.Tree

def free (j : Nat) := if j = 2 then 1 else if j = 1 then 1 else 0
def width (k : KLaunch) (r u j : Nat) :=
  5+free j + if skipped k r j u then 2 else 32

def atCopy (k : KLaunch) (r u j g i : Nat) :=
  Tree.offset (width k r u) j + (5+free j+16*(i/4)+4*g+i%4)

abbrev Profile (t : Thread k) (rs : List Rec) (r p I : Nat) :=
  Blocks rs (tiles k r) (gTile k t.1 r p I (wp t-4)) (width k r (wp t-4))

set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option pp.maxSteps 180

private theorem payFlat {c u phase : Nat} {q : Tree} :
    Flat (gPay k c r j s u phase q) q (if skipped k r j u then 2 else 32) := by
  unfold gPay
  split
  · exact .step rfl (.step rfl .nil)
  · iterate 32 refine .step rfl ?_
    exact .nil

private theorem line (k : KLaunch) (c r p I u j : Nat) (q : Tree) :
    Flat (gTile k c r p I u j q) q (width k r u j) := by
  unfold gTile width gFree free
  dsimp only
  split
  · refine Flat.join ?_ (payFlat (c := c) (s := (I+j)%3) (phase := (I+j)/3))
    iterate 6 refine .step rfl ?_
    exact .nil
  split
  · refine Flat.join ?_ (payFlat (c := c) (s := (I+j)%3) (phase := (I+j)/3))
    iterate 6 refine .step rfl ?_
    exact .nil
  · refine Flat.join ?_ (payFlat (c := c) (s := (I+j)%3) (phase := (I+j)/3))
    iterate 5 refine .step rfl ?_
    exact .nil

private theorem rows (v : Visit k s a L jobs r p I) (he : elected t)
    (tr : Traced rs mark m (gRows t (wp t-4) s a L jobs)) : ∃ w : Profile t rs r p I, Tree.Stamped mark w.items w.pos := by
  induction v generalizing m with
  | @here r p I raw rest =>
    rw [gRows] at tr
    simp only [gElect,ite_eq_left he] at tr
    exact (Traced.blocks (line k t.1 r p I (wp t-4)) tr.next.next).1
  | @later s a L raw next r p I rest ans _ ih =>
    rw [gRows,ans] at tr
    simp only [gElect,ite_eq_left he] at tr
    have endAt := (Traced.blocks (line k t.1 s a L (wp t-4)) tr.next.next).2
    dsimp only [gDone] at endAt
    split at endAt
    · exact ih endAt.next.next.next.next.next.next
    · exact ih endAt.next.next.next.next.next

theorem copy (w : Profile t rs r p I) (hj : j < tiles k r) (hg : g < 4) (hi : i < 8)
    (active : skipped k r j (wp t-4) = false) :
    Soft.Site w.items (atCopy k r (wp t-4) j g i) w.m
      (gather k t.1 r j ((I+j)%3) (wp t-4) g i ((I+j)/3) .done) := by
  unfold atCopy
  refine w.sites j hj _ (by simp only [width,active,Bool.false_eq_true,↓reduceIte]; omega) _ ?_
  intro tail
  unfold gTile free gFree
  dsimp only
  simp only [gPay,active,Bool.false_eq_true,↓reduceIte]
  split_ifs <;> interval_cases g <;> interval_cases i <;> rfl

theorem wait (w : Profile t rs r p I) (hj : j < tiles k r) :
    Soft.Site w.items (Tree.offset (width k r (wp t-4)) j+(4+free j)) w.m
      (Tree.wait t.1 (229464+8*((I+j)%3)) ((I+j)/3) .done) := by
  refine w.sites j hj _ (by unfold width; split <;> omega) _ ?_
  intro tail
  unfold gTile free gFree
  dsimp only
  split_ifs <;> rfl

end Gather

theorem Visit.gather (v : Visit k t.1 0 0 jobs r p I)
    (tr : Tree.Traced rs mark 0 (Tree.program t jobs))
    (hw : 4 ≤ wp t ∧ wp t < 8) (he : elected t) : ∃ w : Gather.Profile t rs r p I, Tree.Stamped mark w.items w.pos := by
  unfold Tree.program at tr
  have p := tr.prologue
  rw [Tree.dispatch,ite_eq_right (by omega : ¬wp t < 4),ite_eq_left hw.2,Tree.g] at p
  exact Gather.rows v he p.next.next.next.next.next.next

end Lachesis.SparseAttention
#print axioms Lachesis.SparseAttention.Visit.gather
