import Kernels.SparseAttention.GuidePath

/-! # The performed path before a pending instruction

Only earlier records have to pass their checks. The pending record
need only be the effect of the next node. -/

namespace Lachesis.SparseAttention.History
open Front CLC

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d}
    {i j m n p : Nat} {r : Rec} {cs : List Call} {q last next : Tree}
    {rs : List Rec} {ts : List (Option Tree.Item)} {tag : Option Tree.Item} {e : Env Nat Loc}

private theorem extendPath (h : (Tree.plan e).Path m q rs ts n last)
    (step : (Tree.plan e).does n last r tag p next) :
    (Tree.plan e).Path m q (rs ++ [r]) (ts ++ [tag]) p next := by
  induction h with
  | nil => exact .does step .nil
  | skip h _ _ => cases h
  | does h _ ih => exact .does h (ih step)

theorem Script.prefixPath (script : H.Script t cs) (past : H.Past t i)
    (len : i ≤ (H.runs t).length) :
    ∃ ts m q, (Tree.plan (env k d t)).Path 0 (Tree.program t (tasks k H.runs t.1))
      ((H.runs t).take i) ts m q ∧ H.Cursor t i m q := by
  induction i with
  | zero => exact ⟨[],0,_,.nil,H.program t⟩
  | succ i ih =>
    obtain ⟨tags,m,tree,path,cursor⟩ := ih (past.mono (Nat.le_succ _)) (by omega)
    have hi : i < (H.runs t).length := len
    have hr := List.getElem?_eq_getElem hi
    rw [List.take_add_one,hr,Option.toList_some]
    have quiet (empty : (H.runs t)[i] = ⟨[],[]⟩) (cont : H.Cursor t (i+1) m tree) :
        ∃ ts m q, (Tree.plan (env k d t)).Path 0 (Tree.program t (tasks k H.runs t.1))
          ((H.runs t).take i ++ [(H.runs t)[i]]) ts m q ∧ H.Cursor t (i+1) m q :=
      ⟨_,_,_,extendPath path (tag := none) ⟨empty,rfl,rfl⟩,cont⟩
    cases tree with
    | done =>
      obtain ⟨empty,cont⟩ := cursor.finished hr
      exact quiet empty cont
    | ask a child =>
      rcases cursor.step hr with ⟨empty,cont⟩|⟨x,node,cont⟩
      · exact quiet empty cont
      have good : x.Good := by
        refine script.check path ?_ ?_ ?_ rfl node
        · intro j y hy
          rw [List.getElem?_take] at hy
          split at hy
          · exact hy
          · contradiction
        · rw [List.length_take,min_eq_left hi.le]; exact hr
        · rw [List.length_take,min_eq_left hi.le]; exact past.here
      exact ⟨_,_,_,extendPath path (tag := some x) ⟨a,child,rfl,node,good,rfl,rfl⟩,cont good⟩

theorem Script.locate (script : H.Script t cs) (past : H.Past t i)
    (hr : (H.runs t)[i]? = some r) (visible : r ≠ ⟨[],[]⟩) :
    ∃ ts m a next, ∃ x : Tree.Item,
      (Tree.plan (env k d t)).Path 0 (Tree.program t (tasks k H.runs t.1))
        ((H.runs t).take i) ts m (.ask a next) ∧ x.AtNode m a r := by
  obtain ⟨tags,m,tree,path,cursor⟩ :=
    script.prefixPath past (List.getElem?_eq_some_iff.mp hr).1.le
  cases tree with
  | done => exact (visible (cursor.finished hr).1).elim
  | ask a child =>
    obtain ⟨x,node,_⟩ := (cursor.step hr).resolve_left (fun h => visible h.1)
    exact ⟨_,_,_,_,_,path,node⟩

end Lachesis.SparseAttention.History
#print axioms Lachesis.SparseAttention.History.Script.locate
