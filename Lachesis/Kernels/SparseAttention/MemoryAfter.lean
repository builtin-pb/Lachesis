import Kernels.SparseAttention.MemoryTensor

/-! # Every use of a Tensor Memory cell has an entry fence -/

namespace Lachesis.SparseAttention.Memory
open Front
variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {s : Cursor} {c i w p I h z : Nat} {e issue : H.E} {op : AsyncOp}
    {x : Option AsyncOperand} {b : Bool}

theorem Cell.mark (site : Cell t w p I h z s op x b) :
    s.seen = true ∧ ∃ a, s.mark = some a ∧ Bank.Cell a.offset := by
  cases site with
  | copy => unfold queryPos; split <;> exact ⟨rfl,_,rfl,by simp only [Bank.Cell,MbOp.offset,pvMark]; omega⟩
  | query | score =>
    unfold scorePos
    split <;> exact ⟨rfl,_,rfl,by simp only [Bank.Cell,MbOp.offset,pvMark]; omega⟩
  | _ => exact ⟨rfl,_,rfl,by simp only [Bank.Cell,MbOp.offset,pvMark]; omega⟩

theorem tensor_after (clock : Bank.Clock H) (hit : H.X.In e (.cell c h z))
    (issued : H.X.issueOf e = some issue)
    (head : H.X.ev issue = .own t (t,i) 0 (.issue op)) :
    ∃ f j, H.start t ≤ j ∧ j < i ∧ H.X.ev f = .own t (t,j) 0 (.fence .tcAfter) := by
  obtain ⟨u,n,w,p,I,s,a,x,b,_,_,at_⟩ := tensor clock hit (by rw [issued]; nofun)
  obtain ⟨other,h,eq⟩ := at_.body.head
  obtain rfl := Option.some.inj (eq.symm.trans issued)
  cases h.symm.trans head
  obtain ⟨seen,mark,hm,cell⟩ := at_.site.mark
  exact at_.enter.after clock hm cell seen h

end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.tensor_after
