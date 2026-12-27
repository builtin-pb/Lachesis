import Kernels.SparseAttention.MemoryCompare
import Kernels.SparseAttention.MmaProfileRank

/-! # Contested uses of a physical cell

Each tag carries the original unit and its prior mark. A tile is
identified by the sum of its row origin and its local index. -/

namespace Lachesis.SparseAttention.Memory
open Front Progress

variable {k : KLaunch} {d : KDecoded} {H : History k d} {s t : Thread k}
    {i j w p I h z c w' p' J : Nat} {e f : H.E} {op op' : AsyncOp}
    {x y : Option AsyncOperand} {b b' : Bool} {S T : Cursor}

structure Here (H : History k d) (c h z : Nat) (e : H.E) : Prop where
  mem : H.X.IsMemOp e
  hit : H.X.In e (.cell c h z)
  ni : ¬H.X.IsInit e

structure Use (H : History k d) (c h z : Nat) (e : H.E) (t : Thread k)
    (i w p I : Nat) (S : Cursor) (op : AsyncOp) (x : Option AsyncOperand) (b : Bool) :
    Prop extends Tensor H e t i w p I h z S op x b, Here H c h z e where
  cta : c = t.1.val

theorem Here.read (site : Here H c h z e) (issued : H.X.issueOf e ≠ none)
    (clock : Bank.Clock H) :
    ∃ t i w p I S op x b, Use H c h z e t i w p I S op x b := by
  obtain ⟨_,_,_,_,_,_,_,_,_,cta,_,body⟩ := tensor clock site.hit issued
  exact ⟨_,_,_,_,_,_,_,_,_,body,site,cta⟩

theorem Use.cta_eq (a : Use H c h z e s i w p I S op x b)
    (g : Use H c h z f t j w' p' J T op' y b') : s.1 = t.1 :=
  Fin.ext (a.cta.symm.trans g.cta)

theorem Use.route (a : Use H c h z e t i w p I S op x b) :
    (⟨w,p,I⟩ : Job) ∈ work k H.runs t.1 := on_route a.visit

theorem Use.compare (a : Use H c h z e s i w p I S op x b)
    (g : Use H c h z f t j w' p' J T op' y b') :
    (p = p' ∧ w = w' ∧ I = J) ∨
    (p < p' ∧ I+tiles k w ≤ J) ∨ (p' < p ∧ J+tiles k w' ≤ I) := by
  have v := a.visit
  rw [a.cta_eq g] at v
  exact v.compare g.visit

theorem Use.elected (a : Use H c h z e s i w p I S op x b)
    (g : Use H c h z f t j w' p' J T op' y b') (hs : Issuer s) (ht : Issuer t) : s = t :=
  History.same_elected (a.cta_eq g) (hs.1.trans ht.1.symm) hs.2 ht.2

theorem Use.sameLane (a : Use H c h z e s i w p I S op x b)
    (g : Use H c h z f t j w' p' J T op' y b') (hs : s.2.val = h) (ht : t.2.val = h) : s = t :=
  Prod.ext (a.cta_eq g) (Fin.ext (hs.trans ht.symm))

theorem Use.alone (clock : Bank.Clock H) (a : Use H c h z e t i w p I S op x b)
    (g : Use H c h z f t j w' p' J S op' y b')
    (wr : H.X.Writes e) (wr' : H.X.Writes f) : e = f := by
  obtain rfl := a.toTensor.same clock g.toTensor
  exact a.toTensor.equal clock g.body a.hit g.hit wr wr'

end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.Use.alone
