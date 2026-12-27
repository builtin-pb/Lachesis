import Kernels.SparseAttention.MemorySpanMatrix
import Kernels.SparseAttention.MemorySafe
import Proofs.Kit.ByLocation

/-! # Identifying an actual matrix issue by its position -/

namespace Lachesis.SparseAttention.Memory
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t l : Thread k}
    {i j m n u v w p I h z c : Nat} {a : MbOp} {S : Cursor} {ls : List Loc}
    {x : Option AsyncOperand} {b : Bool} {e y : H.E} {op op' : AsyncOp} {data : Op H.E .unit}

private theorem empty (hw : wp t = 8) (site : Cell t w p I h z S op x b) :
    S.stores = 0 := by
  cases site with
  | copy => unfold queryPos;split <;> rfl
  | query | score => unfold scorePos;split <;> rfl
  | product => rfl
  | _ => omega

theorem UnitOf.place (a : UnitOf H e l j op' x b)
    (head : H.X.ev y = .own t (t,i) 0 (.issue op))
    (he : H.X.ev e = .unit y ⟨ls,data⟩) :
    t = l ∧ i = j ∧ op = op' ∧ data.operand? = x ∧ data.writes = b := by
  obtain ⟨_,ho,eq⟩ := a.head
  rw [Exec.issueOf,he] at eq
  cases eq
  cases ho.symm.trans head
  have hw := a.writes
  have ox := a.operand
  rw [Exec.Writes,he,Exec.acc?,he] at hw
  rw [Exec.operand?,Exec.acc?,he] at ox
  exact ⟨rfl,rfl,rfl,ox,Bool.eq_iff_iff.mpr hw⟩

theorem AtIssue.matrix (clock : Bank.Clock H)
    (vis : Visit k t.1 0 0 (tasks k H.runs t.1) w p I) (hw : wp t = 8)
    (idx : AtIssue H t i S) (head : H.X.ev y = .own t (t,i) 0 (.issue op))
    (he : H.X.ev e = .unit y ⟨ls,data⟩) (hit : Loc.cell t.1 h z ∈ ls)
    (site : Cell t w p I h z S op data.operand? data.writes) :
    Use H t.1 h z e t i w p I S op data.operand? data.writes := by
  have issued : H.X.issueOf e = some y := by rw [Exec.issueOf,he]
  have access : (⟨.unit,data⟩ : Sigma (Op H.E)) ∈ H.X.acc? e := by rw [Exec.acc?,he];rfl
  obtain ⟨ni,mem⟩ := Exec.acc_mem access
  have here : Here H t.1 h z e := ⟨mem,by rw [Exec.In,Exec.fp,he];exact hit,ni⟩
  obtain ⟨_,_,_,_,_,T,_,_,_,other⟩ := here.read (by rw [issued];nofun) clock
  obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := other.body.place head he
  obtain ⟨a,ha,span⟩ := idx
  obtain ⟨seen,_,hm,cell⟩ := site.mark
  obtain rfl := Option.some.inj (hm.symm.trans ha)
  obtain ⟨seen',_,hm',cell'⟩ := other.site.mark
  obtain ⟨rfl,count⟩ := span.recover clock other.prior cell hm' cell'
  have mark := hm.trans hm'.symm
  have stores := (empty hw site).trans (empty hw other.site).symm
  have view := seen.trans seen'.symm
  obtain rfl : S = T := by
    cases S; cases T
    rw [Cursor.mk.injEq]
    exact ⟨mark,count.symm,stores,view⟩
  exact ⟨⟨vis,other.body,site,other.prior,other.enter,other.issue,other.one⟩,here,rfl⟩

end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.AtIssue.matrix
