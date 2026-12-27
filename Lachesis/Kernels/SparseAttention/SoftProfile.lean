import Kernels.SparseAttention.SoftStages
import Kernels.SparseAttention.SoftTraceFinish
import Kernels.SparseAttention.OutputTrace

/-! # The stages, statistics and output of one row in one thread -/

namespace Lachesis.SparseAttention
open Front
variable {k : KLaunch} {t : Thread k} {rs : List Rec} {r p I m : Nat}

namespace Soft

structure Profile where
  stage : Nat → Stage
  last : Ending
  stats : Segment
  output : Segment
  acc : Nat → Nat → Nat
  vs : Nat → Nat → Nat

namespace Profile

def finalStage (w : Profile) (k : KLaunch) (r : Nat) := w.stage (tiles k r-1)

def terminal (w : Profile) (k : KLaunch) (r : Nat) :=
  (w.finalStage k r).after (tiles k r-1)

def after (w : Profile) (t : Thread k) (r : Nat) :=
  (w.terminal k r).m + 2 + Output.meets t w.last.live

structure Valid (w : Profile) (t : Thread k) (rs : List Rec) (r I m : Nat) : Prop where
  steps : ∀ j < tiles k r, (w.stage j).Valid t rs r I j
    (if j = 0 then ⟨negInf,0,0xf149f2ca,m,(w.stage 0).body.start⟩ else
      (w.stage (j-1)).after (j-1))
  ready : w.stats.start = (w.terminal k r).start
  stats : Tree.Positions rs w.stats.items w.stats.pos
  endSites : w.last.Sites t r (w.terminal k r).m w.stats.items (w.finalStage k r).tile.lane
  facts : w.last.Facts t (w.finalStage k r).tile.lane
  joined : w.output.start = w.stats.stop
  output : Tree.Positions rs w.output.items w.output.pos
  outSites : Output.Sites t r (I+tiles k r-1) w.last.recip ((w.terminal k r).m+2)
    w.last.live w.output.items w.acc w.vs

structure Stamped (w : Profile) (k : KLaunch) (r : Nat) (mark : Nat → MbOp → Prop) : Prop where
  steps : ∀ j < tiles k r, (w.stage j).Stamped mark
  stats : Tree.Stamped mark w.stats.items w.stats.pos
  output : Tree.Stamped mark w.output.items w.output.pos

end Profile
end Soft

namespace Tree.Trace
open Soft

variable {xs : List Tree.Item} {pos : Nat → Nat} {q : Tree} {n : Nat}
set_option maxRecDepth 8192
set_option maxHeartbeats 1200000
set_option pp.maxSteps 230

theorem softRow {mark : Nat → MbOp → Prop} (placed : Tracked rs mark xs pos)
    (tr : Trace m (Tree.softRow t r p I q) xs n .done) :
    ∃ (w : Profile) (ys : List Tree.Item) (f : Nat → Nat),
      w.Valid t rs r I m ∧ w.Stamped k r mark ∧ Tracked rs mark ys f ∧
      Trace (w.after t r) q ys n .done := by
  unfold Tree.softRow at tr
  obtain ⟨u,xs,rfl,-,tr⟩ := tr.uncons
  obtain ⟨v,xs,rfl,-,tr⟩ := tr.uncons
  obtain ⟨a,xs,rfl,-,tr⟩ := tr.uncons
  obtain ⟨b,xs,rfl,-,tr⟩ := tr.uncons
  let head := [u,v,a,b]
  change Tracked rs mark (head ++ xs) pos at placed
  let s : Entry := ⟨negInf,0,0xf149f2ca,m,pos head.length⟩
  have size := two_le_tiles k r
  obtain ⟨part,endpt,ys,f,valid,hend,hix,placed,tr⟩ :=
    softTiles (I := I) (j := 0) (r := r) s rfl placed.right tr (by omega)
  rw [Nat.zero_add] at valid hend
  subst endpt
  have first : (part 0).body.start = s.start := (valid 0 le_rfl (by omega)).1.start
  let l := (part (tiles k r-1)).tile.lane
  have width : l.top < 2^32 :=
    AluOp.gives_f32_lt (valid (tiles k r-1) (by omega) (by omega)).1.facts.top
  obtain ⟨stats,ys,fin,rfl,_,sites,facts,tr⟩ := softFinish (x := l) tr width
  obtain ⟨out,zs,acc,vs,rfl,_,output,tr⟩ := tr.output
  let g := fun i => f (stats.length+i)
  let w : Profile := ⟨part,fin,⟨stats,f⟩,⟨out,g⟩,acc,vs⟩
  refine ⟨w,zs,fun i => g (out.length+i),?_,
    ⟨fun j hj => (valid j (by omega) hj).2,placed.left.stamp,placed.right.left.stamp⟩,
    placed.right.right,tr⟩
  refine ⟨?_,hix.symm,placed.left.placed,sites,facts,rfl,placed.right.left.placed,output⟩
  intro j hj
  change (part j).Valid t rs r I j
    (if j = 0 then ⟨negInf,0,0xf149f2ca,m,(part 0).body.start⟩ else
      (part (j-1)).after (j-1))
  rw [first]
  exact (valid j (by omega) hj).1

end Tree.Trace
end Lachesis.SparseAttention
#print axioms Lachesis.SparseAttention.Tree.Trace.softRow
