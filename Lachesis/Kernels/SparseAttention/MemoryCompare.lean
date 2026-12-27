import Kernels.SparseAttention.MemoryPhase
import Kernels.SparseAttention.MemorySame
import Kernels.SparseAttention.MemoryReturn

/-! # Comparing issues in and across Tensor Memory intervals -/

namespace Lachesis.SparseAttention.Memory.Tensor
open Front Progress Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {i j m n p I h z c w w' p' J : Nat} {e f : H.E} {op op' : AsyncOp}
    {x y : Option AsyncOperand} {l l' : Bool} {S T : Cursor} {a : MbOp}

theorem index (left : Tensor H e t i w p I h z S op x l) (mark : S.mark = some a) :
    Index H t i a Cursor.isIssue S.issues := by
  obtain ⟨_,_,eq,cell⟩ := left.site.mark
  obtain rfl := Option.some.inj (eq.symm.trans mark)
  obtain ⟨_,hr,yes⟩ := left.issue
  exact left.prior.issue eq cell hr yes

theorem same (clock : Bank.Clock H) (left : Tensor H e t i w p I h z S op x l)
    (right : Tensor H f t j w' p' J h z S op' y l') : i = j := by
  obtain ⟨_,a,eq,cell⟩ := left.site.mark
  exact (left.index eq).same (unique clock cell) (right.index eq)

theorem before (clock : Bank.Clock H) (left : Tensor H e t i w p I h z S op x l)
    (right : Tensor H f t j w' p' J h z T op' y l') (mark : S.mark = T.mark)
    (lt : S.issues < T.issues) : i < j := by
  obtain ⟨_,a,eq,cell⟩ := left.site.mark
  exact (left.index eq).before (unique clock cell) (right.index (mark.symm.trans eq)) lt

theorem pipe (left : Tensor H e t i w p I h z S op x l)
    (right : Tensor H f t j w' p' J h z T op' y l')
    (hit : H.X.In e (.cell c h z)) (hit' : H.X.In f (.cell c h z))
    (lt : i < j) (order : pipes (op,x) (op',y) = true) : H.X.Cause e f :=
  left.body.pipe right.body lt hit hit' order left.site.noMap right.site.noMap

theorem flow (clock : Bank.Clock H) (left : Tensor H e t i w p I h z S op x l)
    (right : Tensor H f t j w' p' J h z T op' y l')
    (hit : H.X.In e (.cell c h z)) (hit' : H.X.In f (.cell c h z))
    (first : Stamp H t S m) (last : Stamp H t T n)
    (lt : m < n) (order : pipes (op,x) (op',y) = true) : H.X.Cause e f :=
  left.pipe right hit hit' (first.before clock last left.prior right.prior lt) order

end Lachesis.SparseAttention.Memory.Tensor
#print axioms Lachesis.SparseAttention.Memory.Tensor.flow
