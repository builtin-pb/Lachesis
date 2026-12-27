import Kernels.SparseAttention.MemoryReceipt

/-! # Lane releases observed at the matrix issuer -/

namespace Lachesis.SparseAttention.Memory
open Front Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {s t : Thread k}
    {m i j p o seat b : Nat} {z : Job} {a w : H.E} {v : Val}

private theorem releases (clock : Bank.Clock H) (site : H.AtTick s i (.arrive o p seat))
    (box : 229544 ≤ o ∧ o < 229624) :
    ∃ r x, (H.runs s)[i]? = some r ∧ r.own = [[Mma.arrival s.1 o x]] := by
  obtain ⟨_,hr,tag,_⟩ := clock.tag site
  cases tag with
  | arrive =>
    rw [show Bank.pledge o = 0 by unfold Bank.pledge; split_ifs <;> omega] at hr
    exact ⟨_,_,hr,rfl⟩
  | _ => omega

private theorem given {x : Ev Loc}
    (clock : Bank.Clock H) (site : H.AtTick s i (.arrive o p seat))
    (box : 229544 ≤ o ∧ o < 229624) (ev : H.X.ev a = .own s (s,i) 0 x) :
    ∃ y, x = Mma.arrival s.1 o y := by
  obtain ⟨_,y,hr,eq⟩ := releases clock site box
  obtain ⟨_,j,e,h⟩ := H.own ev
  cases e
  rw [own_at hr,eq] at h
  cases j <;> simp at h
  exact ⟨y,h.symm⟩

theorem Order.release (O : Order H) (same : s.1 = t.1) (box : 229544 ≤ o ∧ o < 229624)
    (hz : z ∈ work k H.runs s.1) (give : Pulse s z (Progress.give m o p seat))
    (atW : H.AtTick t j (.wait o (p+1)))
    (wait : H.X.ev w = .own t (t,j) 1 (CLC.waited t.1 o (p+1) v)) :
    ∃ i a x, H.AtTick s i (.arrive o p seat) ∧ H.X.ev a = .own s (s,i) 0 (Mma.arrival s.1 o x) ∧
      H.X.Sync a w := by
  have cell : Bank.Cell o := by unfold Bank.Cell; omega
  obtain ⟨i,a,b,site,index,paid⟩ := O.paid same cell hz give atW wait
  cases paid with
  | own ev _ =>
    obtain ⟨x,hx⟩ := given O.clock site box ev
    rw [hx] at ev
    exact ⟨_,_,_,site,ev,(Bank.Synced.matrix O.sync).arrive same cell site atW _ _ _ _ ev wait⟩
  | signal ea _ =>
    obtain ⟨_,h⟩ := given O.clock site box ea
    cases h

end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.Order.release
