import Kernels.SparseAttention.BankClock

/-! # Every earlier pipeline position has a performed instruction -/

namespace Lachesis.SparseAttention.Bank
open Front Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
  {rs : List Rec} {ts : List (Option Tree.Item)} {m n i j : Nat}
  {tree last : Tree} {a b : MbOp}

theorem Clock.prefix (C : Clock H)
    (path : (Tree.plan (env k d t)).Path 0 (Tree.program t (tasks k H.runs t.1))
      ((H.runs t).take i) ts n last) :
    (ticks ts).filter kept = (line H t).take (place H t i) := by
  obtain ⟨rest,eq,_⟩ := (C.course t).ticks path
  rw [line,← project,eq,List.filter_append,place,(C.packets t).count path,List.take_left]

theorem Clock.earlier (C : Clock H)
    (path : (Tree.plan (env k d t)).Path 0 (Tree.program t (tasks k H.runs t.1))
      ((H.runs t).take i) ts n last)
    (lt : j < place H t i) (at_ : (line H t)[j]? = some a) : ∃ l < i, H.AtTick t l a := by
  have h : a ∈ (ticks ts).filter kept := by
    rw [C.prefix path]
    exact List.mem_of_getElem? (i := j) (by rw [List.getElem?_take,ite_eq_left lt]; exact at_)
  obtain ⟨z,hz,he⟩ := List.mem_filterMap.mp (List.mem_filter.mp h).1
  cases z with
  | none => contradiction
  | some x =>
    obtain ⟨l,hl⟩ := List.mem_iff_getElem?.mp hz
    obtain ⟨hr,e,_,next,pre,_⟩ := Tree.position path hl
    rw [List.getElem?_take] at hr
    split at hr
    · rename_i low
      rw [List.take_take,min_eq_left low.le] at pre
      exact ⟨l,low,_,_,_,_,_,pre,hr,⟨rfl,rfl,rfl,e⟩,he⟩
    · contradiction

end Lachesis.SparseAttention.Bank
