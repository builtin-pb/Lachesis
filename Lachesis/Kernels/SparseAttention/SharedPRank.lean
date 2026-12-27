import Kernels.SparseAttention.SharedPBefore
import Kernels.SparseAttention.SharedPCover

/-! # Safe reuse of the single P buffer, including launch prefixes -/

namespace Lachesis.SparseAttention.Memory.Publication
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d}
    {m n c z : Nat} {x y : H.E}

theorem Use.alone (O : Order H) (left : Use H c z x m) (right : Use H c z y n)
    (eq : m = n) (wr : H.X.Writes x) : x = y := by
  cases left with
  | load s => exact (s.readOnly wr).elim
  | write s =>
    cases right with
    | load => omega
    | write t => exact s.alone O.clock t (by omega)

theorem Use.earlier (O : Order H) (left : Use H c z x m) (right : Use H c z y n)
    (writes : H.X.Writes x ∨ H.X.Writes y) (lt : m < n) : H.X.Cause x y := by
  cases left with
  | load s =>
    cases right with
    | load t => exact (writes.elim s.readOnly t.readOnly).elim
    | write t => exact s.before O t (by omega)
  | write s =>
    cases right with
    | load t => exact s.publish O t (by omega)
    | write t => exact s.earlier O.clock t (by omega)

def ranked (O : Order H) (lo : 221184 ≤ z) (hi : z < 229376) :
    Mma.Ranked H.X (sm c z) where
  uses := Use H c z
  present := Use.present
  cover _ hm hit hn := .inr (Publication.cover O.clock lo hi hm hit hn)
  alone {_ _ _} a b := a.alone O b rfl
  earlier {_ _ _ _} a b wr lt _ := a.earlier O b wr lt

theorem safe (O : Order H) (c z : Nat) (lo : 221184 ≤ z) (hi : z < 229376) :
    ¬H.X.RaceAt (sm c z) := (ranked O lo hi).safe

end Lachesis.SparseAttention.Memory.Publication
#print axioms Lachesis.SparseAttention.Memory.Publication.safe
