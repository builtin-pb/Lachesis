import Kernels.SparseAttention.SoftPositions
import Kernels.SparseAttention.SoftTrace
import Kernels.SparseAttention.SoftLoop
import Kernels.SparseAttention.GeometryTrace

/-! # Consecutive softmax tiles in one lane

The next tile inherits three words, the next meeting number, and
the record position just past the preceding tile's publication. -/

namespace Lachesis.SparseAttention
open Front

namespace Soft

structure Segment where
  items : List Tree.Item
  pos : Nat → Nat

def Segment.start (s : Segment) := s.pos 0
def Segment.stop (s : Segment) := s.pos s.items.length

structure Entry where
  top : Nat
  total : Nat
  center : Nat
  m : Nat
  start : Nat

structure Stage where
  tile : Tile
  m : Nat
  body : Segment
  send : Segment

def Stage.after (x : Stage) (j : Nat) : Entry :=
  ⟨x.tile.lane.top,x.tile.lane.total,x.tile.lane.center,
    x.m+7+scaleMeets j x.tile.moves,x.send.stop⟩

structure Stage.Valid {k : KLaunch} (x : Stage) (t : Thread k) (rs : List Rec)
    (r I j : Nat) (s : Entry) : Prop where
  count : x.m = s.m
  start : x.body.start = s.start
  body : Tree.Positions rs x.body.items x.body.pos
  sites : x.tile.Sites t (I+j) x.m x.body.items
  facts : x.tile.Facts k s.top s.total s.center
  joined : x.send.start = x.body.stop
  send : Tree.Positions rs x.send.items x.send.pos
  handoff : Handoff t (I+j) j x.tile.lane.factor x.tile.moves x.tile.q (x.m+7) x.send.items

def Stage.Stamped (x : Stage) (mark : Nat → MbOp → Prop) :=
  Tree.Stamped mark x.body.items x.body.pos ∧ Tree.Stamped mark x.send.items x.send.pos

end Soft

namespace Tree.Trace
open Soft
variable {k : KLaunch} {t : Thread k} {rs : List Rec} {xs : List Tree.Item}
  {pos : Nat → Nat} {r I j len n : Nat} {last : Nat → Nat → Nat → Tree}

set_option maxRecDepth 4096
set_option maxHeartbeats 950000
set_option pp.maxSteps 240

theorem softTiles {mark : Nat → MbOp → Prop} (s : Entry) (idx : s.start = pos 0) (placed : Tracked rs mark xs pos)
    (tr : Trace s.m (Tree.softTiles t r last (I+j) j len s.top s.total s.center) xs n .done)
    (positive : 0 < len) :
    ∃ (part : Nat → Stage) (tail : Entry) (ys : List Tree.Item) (p : Nat → Nat),
      (∀ z, j ≤ z → z < j+len → (part z).Valid t rs r I z
        (if z = j then s else (part (z-1)).after (z-1)) ∧ (part z).Stamped mark) ∧
      tail = (part (j+len-1)).after (j+len-1) ∧
      tail.start = p 0 ∧ Tracked rs mark ys p ∧
      Trace tail.m (last tail.top tail.total tail.center) ys n .done := by
  induction len generalizing j s xs pos with
  | zero => omega
  | succ len ih =>
    rw [Tree.softTiles] at tr
    obtain ⟨front,xs,a,rfl,_,sites,facts,tr⟩ := tr.softTile
    obtain ⟨back,ys,rfl,hand,tr⟩ := tr.handoff
    let next := fun i => pos (front.length+i)
    let p := fun i => next (back.length+i)
    let x : Stage := ⟨a,s.m,⟨front,pos⟩,⟨back,next⟩⟩
    have first : x.Valid t rs r I j s ∧ x.Stamped mark :=
      ⟨⟨rfl,idx.symm,placed.left.placed,sites,facts,rfl,placed.right.left.placed,hand⟩,
        placed.left.stamp,placed.right.left.stamp⟩
    have rest : Tracked rs mark ys p := placed.right.right
    have origin : (x.after j).start = p 0 := rfl
    by_cases stop : len = 0
    · subst len
      rw [Tree.softTiles] at tr
      refine ⟨fun _ => x,x.after j,ys,p,?_,?_,origin,rest,tr⟩
      · intro z lo hi
        have : z = j := by omega
        subst z
        rw [ite_eq_left rfl]
        exact first
      · rw [show j+Nat.succ 0-1 = j by omega]
    rw [Nat.add_assoc I j 1] at tr
    obtain ⟨part,tail,zs,q,valid,finish,more⟩ :=
      ih (j := j+1) (x.after j) origin rest tr (by omega)
    let all := fun i => if i = j then x else part i
    refine ⟨all,tail,zs,q,?_,?_,more⟩
    · intro z lo hi
      unfold all
      by_cases eq : z = j
      · subst z
        simp only [↓reduceIte]
        exact first
      rw [ite_eq_right eq,ite_eq_right eq]
      have v := valid z (by omega) (by omega)
      by_cases e : z = j+1
      · rw [ite_eq_left e] at v
        rwa [show z-1 = j by omega,ite_eq_left rfl]
      · rw [ite_eq_right e] at v
        rwa [ite_eq_right (show z-1 ≠ j by omega)]
    · unfold all
      rw [ite_eq_right (show j+len.succ-1 ≠ j by omega),show j+len.succ-1 = j+1+len-1 by omega]
      exact finish

end Tree.Trace
end Lachesis.SparseAttention
#print axioms Lachesis.SparseAttention.Tree.Trace.softTiles
