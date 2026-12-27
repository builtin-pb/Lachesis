import Kernels.SparseAttention.BankFenceRoles
import Kernels.SparseAttention.BankFenceSeen
import Kernels.SparseAttention.BankPassed
import Kernels.SparseAttention.BankUnique

/-! # The prefix at an issue contains the earlier wait and its fences -/

namespace Lachesis.SparseAttention.Memory.Fences
open Front Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {i j m n o p : Nat} {q last : Tree} {rs : List Rec} {ts : List (Option Tree.Item)}
    {fs : List Fence} {a : Action} {next : Told → Pick → Tree}
    {op : AsyncOp} {e : H.E}

theorem between (clock : Bank.Clock H) (hw : wp t = 8 ∨ 10 ≤ wp t)
    (tick : H.AtTick t i (.wait o p)) (cell : Bank.Cell o) (lt : i < j)
    (he : H.X.ev e = .own t (t,j) 0 (.issue op)) :
    Seen H t j (i+1) (need (some (.wait o p))) := by
  obtain ⟨_,_,idx,own⟩ := H.own he
  cases idx
  obtain ⟨r,hr,hm⟩ := Option.bind_eq_some_iff.mp own
  obtain ⟨st,hs,hx⟩ := Option.bind_eq_some_iff.mp hm
  obtain ⟨_,script⟩ := H.scripts t
  obtain ⟨ts,m,a,next,x,path,node⟩ := script.locate (H.past_of he) hr (by rintro rfl; simp at hs)
  have issued : AboutToIssue (.ask a next) :=
    ⟨m,x.told,x.pick,r,node.2.2.2,st,List.mem_of_getElem? hs,op,List.mem_of_getElem? hx⟩
  have seen : MbOp.wait o p ∈ (ticks ts).filter Bank.kept := by
    rw [clock.prefix path]
    exact List.mem_of_getElem? (i := Bank.place H t i) (by
      rw [List.getElem?_take,ite_eq_left (clock.before tick cell lt)]
      exact clock.at_line tick cell)
  obtain ⟨z,hz,eq⟩ := List.mem_filterMap.mp (List.mem_filter.mp seen).1
  cases z with
  | none => contradiction
  | some y =>
    obtain ⟨l,hl⟩ := List.mem_iff_getElem?.mp hz
    obtain ⟨hy,eff,_,nxt,pre,tail⟩ := Tree.position path hl
    rw [List.getElem?_take] at hy
    split at hy
    · rename_i low
      rw [List.take_take,min_eq_left low.le] at pre
      change y.act.tick = some (.wait o p) at eq
      have site : H.AtTick t l (.wait o p) := ⟨_,_,_,_,_,pre,hy,⟨rfl,rfl,rfl,eff⟩,eq⟩
      have same := clock.at_unique site tick cell
      subst l
      cases (Checks.program hw).suffix pre with
      | step _ ready _ =>
        have ahead := ready y.told y.pick
        rw [eq] at ahead
        apply ahead.seen tail issued (H.past_of he)
        · obtain ⟨hj,_⟩ := List.getElem?_eq_some_iff.mp hr
          simp only [List.length_drop,List.length_take]
          omega
        · intro b s hit
          rw [List.getElem?_drop,List.getElem?_take] at hit
          split at hit <;> first | exact hit | contradiction
    · contradiction

end Lachesis.SparseAttention.Memory.Fences
