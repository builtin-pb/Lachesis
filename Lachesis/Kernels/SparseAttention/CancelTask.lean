import Kernels.SparseAttention.CancelOrdinal
import Kernels.SparseAttention.Prefix

/-! # Matching a tagged request to its job -/

namespace Lachesis.SparseAttention
open Front Flow
variable {k : KLaunch} {d : KDecoded} {runs : Thread k → List Rec} {t : Thread k}
    {rs : List Rec} {ts : List (Option Tree.Item)} {e : Env Nat Loc}
    {q soft : Tree} {m n i p raw : Nat}

theorem Jobs.width {r : Nat} {xs : List Nat} (jobs : Jobs k r xs) (mem : raw ∈ xs) :
    raw < 2^128 := by
  induction jobs with
  | stop w _ => rw [List.mem_singleton] at mem; exact mem.symm ▸ w
  | next w _ _ _ ih =>
    rcases List.mem_cons.mp mem with rfl | rest
    · exact w
    · exact ih rest

theorem CLC.reply_check {u : Told} (p : Pick) (h : u.own 0 = .num raw)
    (width : raw < 2^128) : ∀ j < 1, values 16 u p j = raw := by
  intro j hj
  have : j = 0 := by omega
  subst j
  rw [values,h,Val.loaded]
  exact Nat.mod_eq_of_lt width

theorem Setup.request_task (h : Setup k d) (hw : wp t = 9) (hl : ln t = 8)
    (pre : rs <+: runs t)
    (path : (Tree.plan e).Path m (Tree.prologue t (Tree.dispatch t (tasks k runs t.1) soft))
      rs ts n q)
    {x : Tree.Item} (hi : ts[i]? = some (some x)) (ha : askOf x.recd = some raw)
    (hp : x.act.tick = some (.arrive 229624 p 1)) :
    (tasks k runs t.1)[p]? = some raw := by
  obtain ⟨hr,he,_,next,before,_⟩ := Tree.position path hi
  obtain ⟨bound,tick⟩ := Tree.scheduler_phase hw hl before he ha
  rw [hp] at tick
  cases tick
  obtain ⟨rest,eq⟩ := pre
  have lt := (List.getElem?_eq_some_iff.mp hr).1
  exact h.task_of_request hw hl (by rw [← eq,List.getElem?_append_left lt]; exact hr)
    ha (by rw [← eq,List.take_append_of_le_length lt.le]) bound

private theorem requests_length (rs : List Rec) :
    (rs.filterMap askOf).length = rs.countP (fun r => (askOf r).isSome) := by
  induction rs with
  | nil => rfl
  | cons a rs ih =>
    rw [List.countP_cons]
    cases h : askOf a <;> simp [List.filterMap_cons,h,ih]

/-- A complete scheduler can have neither a synthetic failure nor
an extra request after the first failed response. -/
theorem Setup.tasks_at_exit (h : Setup k d) (hw : wp t = 9) (hl : ln t = 8)
    (path : (Tree.plan e).Path m (Tree.prologue t (Tree.dispatch t (tasks k runs t.1) soft))
      (runs t) ts n .done) :
    tasks k runs t.1 = answers k runs t.1 := by
  have same : (tasks k runs t.1).length = (answers k runs t.1).length := by
    rw [h.answers_eq,h.scheduler_eq hw hl,requests_length,Tree.scheduler_count hw hl path]
  refine List.ext_getElem same ?_
  intro j hj hj'
  have get : (tasks k runs t.1)[j]? = some ((answers k runs t.1).getD j 0) := get_replies hj
  rw [List.getElem?_eq_getElem hj,List.getD_eq_getElem _ _ hj'] at get
  exact Option.some.inj get

end Lachesis.SparseAttention
