import Kernels.SparseAttention.OutputProjectionRow
import Kernels.SparseAttention.OutputSchedule

/-! # Projecting an entire softmax path onto the scheduled rows -/

namespace Lachesis.SparseAttention.Output.Projects
open Front Lachesis.SparseAttention.Tree

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {q : Tree} {ls : List (List Loc)}
    {r p I m n : Nat} {xs : List Nat} {ts : List (Option Tree.Item)} {runs : Thread k → List Rec}

set_option maxRecDepth 4096
set_option maxHeartbeats 800000
set_option pp.maxSteps 150

local macro "silentNode" : tactic =>
  `(tactic| (refine quiet ?_ (fun _ _ => ?_); · intro m u v r h; cases h; rfl))

theorem ended : Projects (softExit t) [] := by
  silentNode
  split
  · refine meet fun _ _ => ?_
    silentNode
    exact done
  · silentNode
    exact done

theorem scheduled (H : Setup k d) (hr : r < rows k) (jobs : Jobs k r xs) :
    Projects (softRows t r p I xs) ((r :: gains k xs).flatMap (rowBytes t)) := by
  induction jobs generalizing p I with
  | stop _ a =>
    rw [softRows,List.flatMap_cons]
    apply row H hr
    iterate 3 silentNode
    rw [softRows]
    simpa [gains,List.filterMap_cons,a] using (ended (t := t))
  | @next r raw j tail _ a valid _ ih =>
    rw [softRows,List.flatMap_cons]
    apply row H hr
    iterate 3 silentNode
    simp only [a,Option.bind_some,id_eq,Option.getD_some]
    have eq : gains k (raw :: tail) = j :: gains k tail := by
      simp [gains,a]
    rw [eq]
    exact ih valid

theorem placed {pc : Nat} {ws : List (Nat × MbCount)} (rest : Projects q ls) :
    Projects (Tree.publish t pc ws q) ls := by
  refine meet fun _ _ => ?_
  split
  · induction ws with
    | nil =>
      silentNode
      exact rest
    | cons x xs ih =>
      silentNode
      exact ih
  · exact rest

theorem entered (rest : Projects q ls) : Projects (Tree.prologue t q) ls := by
  refine meet fun _ _ => meet fun _ _ => ?_
  have joined : Projects (Tree.bar t 125 .start q) ls := meet fun _ _ => rest
  unfold prepare
  split
  · refine quiet ?_ (fun _ _ => ?_)
    · intro m u v r h
      rw [h.1,meetRecord]
      split <;> rfl
    refine meet fun _ _ => ?_
    silentNode
    exact meet fun _ _ => joined
  split
  · exact placed joined
  split
  · exact placed joined
  exact joined

theorem program_order (H : Setup k d) (sch : (k.prog d).Scheduled runs)
    (hw : wp t < 4) :
    Projects (program t (tasks k runs t.1)) ((route k runs t.1).flatMap (rowBytes t)) := by
  apply entered
  rw [dispatch,ite_eq_left hw]
  silentNode
  exact scheduled H (H.cta t) (H.tasks_jobs sch t.1)

theorem project (H : Setup k d) (sch : (k.prog d).Scheduled runs)
    (hw : wp t < 4) (path : (plan (env k d t)).Path 0
      (program t (tasks k runs t.1)) (runs t) ts n .done) :
    (runs t).filterMap footprint = (route k runs t.1).flatMap (rowBytes t) := by
  exact (program_order H sch hw).path path

end Lachesis.SparseAttention.Output.Projects
#print axioms Lachesis.SparseAttention.Output.Projects.project
