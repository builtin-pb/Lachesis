import Kernels.FA4SplitContext.MatrixRingPath
import Kernels.FA4SplitContext.CorrReadTransfer
import Kernels.FA4SplitContext.CorrQueryFill

/-! # Q in the elected matrix lane

A fill names the phase of one of the two Q words, and the completion
which reports it. The initial 49,152-byte phase must already be complete
at the wait. This remains true when the loader has rearmed the word.
The after-fence of each score group carries that acquisition to its
reads, including the later visits with a different key tile. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix
open Front Flow Exec Prepare Classical
open Dispatch (Location Record)
open Corr.Fix (Block)
open Corr.Fix.Overlay (QueryWord QueryFill)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {B : Block c} {x u i j k d n : Nat}
  {z q w e : H.E} {v : Val}

namespace Query

def Fill (H : History c S p f a) (x u : Nat) (w : H.E) :=
  ∃ C, QueryWord H x u C ∧ ∃ s ∈ C, H.X.CompletedBy w s ∧ H.X.rel s

theorem from_signal {C : Finset H.E} {s : H.E} {b : Access Location H.E .unit}
    (word : QueryWord H x u C) (send : s ∈ C)
    (issue : H.X.ev z=.own t (t,i) k (.issue .bulkMb)) (unit : H.X.ev w=.unit z b)
    (plain : H.X.obj w=false)
    (sig : H.X.ev s=.unit z (.signal (shared x (8*u) 8) (.mb 0 (-16384)) v)) :
    Fill H x u w := by
  have data : b.op.obj=false := (obj_unit unit).symm.trans plain
  exact ⟨C,word,s,send,(Copy.unit_completes issue rfl unit data sig rfl).2,
    by rw [rel,acc?,sig] <;> rfl⟩

theorem stage (fill : QueryFill H x w) : ∃ u<2, Fill H x u w := by
  obtain ⟨u,hu,C,word,_,_,_,_,_,_,_,_,issue,unit,kind,_,sig,send⟩ := fill
  refine ⟨u,hu,from_signal word send issue unit ?_ sig⟩
  rw [obj,acc?,unit]
  rcases kind with ⟨_,rfl⟩|rfl <;> rfl

theorem Fill.acquired (fill : Fill H x u w)
    (wait : H.X.ev q=.own t (t,i) 1 (.acc ⟨shared x (8*u) 8,
      .read (.strong .acquire .cta) (.wait (.parity false)) v⟩)) :
    H.X.BaseCause w q := by
  obtain ⟨C,⟨D,init,da,dt,obj,fp,arr,bytes,four,one,extra⟩,s,sc,done,release⟩ := fill
  have sub : C ⊆ D := by
    rcases extra with rfl|⟨z,_,_,_,_,_,_,eq,_⟩
    · exact Finset.Subset.refl _
    rw [eq]
    exact Finset.subset_insert _ _
  have loc : H.X.SameFp q init := by
    intro l
    rw [In,In,W15.shared_fp wait,fp]
  have strong := obj.strong s (sub sc) q
    (by simp [Exec.Reads,acc?,wait,Op.reads]) loc (not_init_own wait)
  have seen : H.X.Obs s q := by
    rcases extra with eq|⟨z,d,td,rd,kd,fd,vd,eq,za,zt,drain,ds,po⟩
    · subst D
      exact (q_phase H.ok obj arr bytes four one wait loc).2.2 s sc
    subst D
    exact (q_rearmed H.ok obj arr bytes four one za zt drain ds po wait loc).2.2 s sc
  have write := (arr s (sub sc)).2.1
  have sync := LemSync.handoff_sync write release wait
    (by simp [acq,acc?,wait,Op.acq]) seen strong
  exact done.reach.path (sync.base (LemSync.not_restrictedFence_of_writes write)
    (not_restrictedFence_acc wait))

end Query

private theorem query_at (E : Env Reg Location) (x : Nat) (hu : u<2) :
    (visit E E.lane x 0 0 n)[20*u]?=
      some (observe (1608+94*u) (shared x (8*u) 8) false) := by
  simp only [visit,initialScores,nextScores,give,scores,products,
    List.range'_succ,List.range'_zero,List.flatMap_cons,List.flatMap_nil,only,if_pos rfl,
    List.cons_append,List.nil_append]
  interval_cases u <;> rfl

namespace Reader
open Leader (base)

theorem query_before (R : Reader H B t) (hu : u<2) (hj : j<Soft.size B) {col dims ws}
    (pt : Combine.Point R.path i (base c p t B.b + Index.q u j d))
    (ev : H.X.ev z=.own t (t,i) 0 (.issue (.mma col dims ws)))
    (edge : H.X.IssueEdge z e) (fill : Query.Fill H t.2.1.val u w) :
    H.X.BaseCause w e := by
  have lead : 20*u < Index.q u j 0-1 := by unfold Index.q;split <;> omega
  have use : Index.q u j 0-1 < Index.q u j d := by unfold Index.q;split <;> omega
  obtain ⟨lt,_,hr,⟨_,v,rfl⟩,_⟩ := pt.prior (Nat.add_lt_add_left (lead.trans use) _)
    (R.get (query_at (S.prog.env t) t.2.1.val hu))
  obtain ⟨q,wait⟩ := H.earlier ev (.inl lt) (n:=1) (j:=0)
    (z:=.acc ⟨shared t.2.1.val (8*u) 8,
      .read (.strong .acquire .cta) (.wait (.parity false)) v⟩)
    (by rw [ownAt,hr] <;> rfl)
  obtain ⟨_,get⟩ := Index.score_fence (S.prog.env t) t.2.1.val hu (by omega : j≤Soft.size B-1)
  obtain ⟨before,_,hf,rfl,_⟩ := pt.prior (Nat.add_lt_add_left use _) (R.get get)
  obtain ⟨_,fe⟩ := H.earlier ev (.inl before) (n:=0) (j:=0) (z:=.fence .tcAfter)
    (by rw [ownAt,hf] <;> rfl)
  have carried := path_after fe (H.po wait fe (.inl (R.strict lead))) (H.po fe ev (.inl before))
    (by rw [tcgen05,ev] <;> rfl) (Exec.not_allocator (by rw [tcgen05,wait] <;> rfl))
  exact (fill.acquired wait).path (carried.trans edge.base)

theorem query_after (R : Reader H B t) (C : Corr.Fix.Certified H)
    (issued : H.X.ev z=.own t (t,i) 0 (.issue (.mma (64*u) (128,64) false)))
    (unit : H.X.ev e=.unit z ⟨qBytes t.2.1.val u d,.read .weak (.feed .src) v⟩)
    (wr : H.X.Writes w) (ordinary : H.X.IsThread w) (overlap : H.X.Overlap e w) :
    H.X.BaseCause e w := by
  have cause := Corr.Fix.Overlay.read_first R.frame R.domains R.setup R.receipt C
    R.lane.1 R.lane.2.2 issued unit wr ordinary overlap
  rcases cause with kept|⟨_,obs,_⟩|⟨_,s,grid,path,_⟩|⟨⟨_,_,_,_,_,init⟩,_⟩
  · exact kept.reach
  · have bad := Obs.writes H.ok obs
    rw [Writes,acc?,unit] at bad
    contradiction
  · exact ⟨s,.single (.inr (.inr (.inr grid))),path⟩
  cases unit.symm.trans init

end Reader
end Lachesis.FA4SplitContext.Tile.Matrix
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Reader.query_before
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Reader.query_after
