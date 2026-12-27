import Kernels.SparseAttention.SharedOFrame

/-! # Every checked prefix carries the counters up to its final instruction -/

namespace Lachesis.SparseAttention.Memory.Panel
open Front Named

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {i j m n : Nat} {q last : Tree} {rs : List Rec} {ts : List (Option Tree.Item)}
    {frame : Frame} {cursor : Cursor} {a : Action} {next : Told → Pick → Tree}

private theorem pass (h : Holds H t i cursor frame) (ch : Checks H t frame q)
    (path : (Tree.plan (env k d t)).Path m q rs ts n last)
    (read : ∀ j r, rs[j]? = some r → (H.runs t)[i+j]? = some r) :
    ∃ s, Holds H t (i+rs.length) (cursor.scan ts) s ∧ Checks H t s last := by
  induction path generalizing i frame cursor with
  | nil => exact ⟨_,h,ch⟩
  | skip bad _ _ => cases bad
  | @does m q r tag f tail rs ts n last step _ ih =>
    have hr := read 0 r rfl
    have rest : ∀ j y, rs[j]? = some y → (H.runs t)[i+1+j]? = some y := by
      intro j y hy
      rw [show i+1+j = i+(j+1) by omega]
      exact read (j+1) y hy
    rw [show i+(r::rs).length = i+1+rs.length by simp;omega]
    cases tag with
    | none =>
      obtain ⟨rfl,rfl,rfl⟩ := step
      have quiet : Quiet t ⟨[],[]⟩ := by simp [Quiet,Mark]
      have old := idle quiet (by simp [Chunk]) (by simp [Bulk])
        (nonstore frame (by simp [Door]) rfl) (H := H) h hr
      exact ih old ch rest
    | some x =>
      obtain ⟨_,next_,rfl,⟨_,rfl,rfl,eff⟩,good,rfl,rfl⟩ := step
      cases ch with
      | ask rule more => exact ih ((rule _ _ _ _ eff).2 good.1 h hr) (more _ _) rest

theorem through {x : Tree.Item} (clock : Bank.Clock H)
    (check : Checks H t (rowEnd 0 0) (Tree.program t (tasks k H.runs t.1)))
    (path : (Tree.plan (env k d t)).Path 0 (Tree.program t (tasks k H.runs t.1))
      ((H.runs t).take i) ts m (.ask a next))
    (hr : (H.runs t)[i]? = some x.recd) (node : x.AtNode m a x.recd) :
    ∃ s c, Holds H t i c s ∧ Prior H t i c ∧ Report H t s a.tick x.recd := by
  obtain ⟨s,h,ch⟩ := pass (initial H t) check path (by
    intro j r hj
    rw [List.getElem?_take] at hj
    rw [Nat.zero_add]
    split at hj
    · exact hj
    · contradiction)
  rw [List.length_take,min_eq_left (List.getElem?_eq_some_iff.mp hr).1.le,Nat.zero_add] at h
  cases ch with
  | ask rule _ => exact ⟨s,_,h,prior clock path,(rule _ _ _ _ node.2.2.2).1⟩

end Lachesis.SparseAttention.Memory.Panel
#print axioms Lachesis.SparseAttention.Memory.Panel.through
