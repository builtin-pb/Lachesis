import Kernels.SparseAttention.Tree

/-! # The paths before and after an action

Both cuts retain silent records, so their indices are the ones used
by the execution's event names. -/

namespace Lachesis.SparseAttention.Tree
open Front Flow
variable {e : Env Nat Loc} {q q' : Tree} {m n i : Nat}
    {rs : List Rec} {ts : List (Option Item)} {x : Item}

theorem position (path : (plan e).Path m q rs ts n q') (hi : ts[i]? = some (some x)) :
    rs[i]? = some x.recd ∧ x.act.effect x.m x.told x.pick x.recd ∧ x.Good ∧
      ∃ next : Told → Pick → Tree,
        (plan e).Path m q (rs.take i) (ts.take i) x.m (.ask x.act next) ∧
        (plan e).Path (x.m + x.act.meets) (next x.told x.pick)
          (rs.drop (i+1)) (ts.drop (i+1)) n q' := by
  induction path generalizing i with
  | nil => simp at hi
  | skip h _ _ => exact False.elim h
  | @does m q r tag _ _ rs ts _ _ hd rest ih =>
    cases i with
    | zero =>
      have et : tag = some x := Option.some.inj hi
      subst tag
      obtain ⟨a,next,rfl,⟨rfl,rfl,rfl,he⟩,ok,rfl,rfl⟩ := hd
      exact ⟨rfl,he,ok,next,.nil,rest⟩
    | succ i =>
      obtain ⟨hr,he,ok,next,pre,post⟩ := ih (i := i) hi
      exact ⟨hr,he,ok,next,.does hd pre,post⟩

end Lachesis.SparseAttention.Tree
