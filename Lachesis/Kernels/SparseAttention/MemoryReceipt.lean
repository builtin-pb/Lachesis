import Kernels.SparseAttention.MemorySync
import Kernels.SparseAttention.MemoryTime
import Kernels.SparseAttention.MemoryCommit
import Kernels.SparseAttention.BankValue

/-! # A completed wait recovers the actual producer

The sender need not have reached the end of its row. Ring2 supplies
the event from the requested contribution. Its seat determines the
thread, and the static check distinguishes a commit from a release. -/

namespace Lachesis.SparseAttention.Memory
open Front Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {s t : Thread k}
    {m n i j p o seat : Nat} {z : Job} {a w : H.E} {v : Val}

structure Order (H : History k d) : Prop where
  clock : Bank.Clock H
  rules : ∀ c, (Bank.plan H c).Rules H.X
  sync : Bank.Synced H

theorem Order.paid (O : Order H) (same : s.1 = t.1) (cell : Bank.Cell o)
    (hz : z ∈ work k H.runs s.1) (give : Pulse s z (Progress.give m o p seat))
    (atW : H.AtTick t j (.wait o (p+1)))
    (wait : H.X.ev w = .own t (t,j) 1 (CLC.waited t.1 o (p+1) v)) :
    ∃ i a b, Bank.Seat H s i o p b a seat := by
  obtain ⟨_,_,tag,_⟩ := O.clock.tag atW
  have align : o%8 = 0 := by cases tag with | wait h => exact h.2.2
  let addr : Bank.Address := ⟨o,cell,align⟩
  have done : (Bank.plan H s.1).wait addr (p+1) w := ⟨t,j,v,same.symm,atW,wait⟩
  obtain ⟨b,index⟩ := Bank.required_index (give.owes hz)
  obtain ⟨a,⟨u,i,r,eq,paid⟩,_⟩ := ((O.rules s.1).good H.ok w).wait done |>.reached p
    (Nat.lt_succ_self _) b index.bound
  change Bank.Seat H u i o p b a r at paid
  have raw := paid.index
  rw [eq] at raw
  obtain rfl := raw.raw index
  obtain ⟨_,rank⟩ := O.clock.ranked paid.site cell
  obtain ⟨_,_,other⟩ := rank.when_
  obtain rfl := (other.author_of cell).unique (give.author_of cell) eq
  exact ⟨i,a,b,paid⟩

private theorem marked (site : H.AtTick s i (.arrive o p 0)) (box : 229416 ≤ o ∧ o < 229488) :
    ∃ r, (H.runs s)[i]? = some r ∧ r.own = [[.issue .commit]] := by
  obtain ⟨_,_,_,_,x,path,hr,node,tick⟩ := site
  have jobs := H.setup.tasks_jobs H.issued.2.2 s.1
  cases (Checks.program (s := ⟨none,0,0,false⟩) H.setup jobs).after path with
  | step pay _ _ => exact ⟨_,hr,pay o p tick box.1 box.2 _ _ _ _ node.2.2.2⟩

private theorem head {x : Ev Loc}
    (site : H.AtTick s i (.arrive o p 0)) (box : 229416 ≤ o ∧ o < 229488)
    (ev : H.X.ev a = .own s (s,i) 0 x) : x = .issue .commit := by
  obtain ⟨_,hr,eq⟩ := marked site box
  obtain ⟨_,j,e,h⟩ := H.own ev
  cases e
  rw [own_at hr,eq] at h
  cases j <;> simp at h
  exact h.symm

theorem Order.commit (O : Order H) (same : s.1 = t.1) (box : 229416 ≤ o ∧ o < 229488)
    (hz : z ∈ work k H.runs s.1) (give : Pulse s z (Progress.give m o p 0))
    (atW : H.AtTick t j (.wait o (p+1)))
    (wait : H.X.ev w = .own t (t,j) 1 (CLC.waited t.1 o (p+1) v)) :
    ∃ i a u x, H.AtTick s i (.arrive o p 0) ∧ H.X.ev a = .own s (s,i) 0 (.issue .commit) ∧
      H.X.ev u = .unit a (.signal (mb s.1 o) (.mb 1 0) x) ∧ H.X.Sync u w := by
  have cell : Bank.Cell o := by unfold Bank.Cell; omega
  obtain ⟨i,u,b,site,index,paid⟩ := O.paid same cell hz give atW wait
  rw [index.committed box] at paid
  cases paid with
  | own ev _ => cases head site box ev
  | signal ea eu =>
    cases head site box ea
    exact ⟨_,_,_,_,site,ea,eu,(Bank.Synced.matrix O.sync).commit same cell site atW _ _ _ _ _ ea eu wait⟩

end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.Order.commit
