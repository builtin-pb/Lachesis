import Kernels.SparseAttention.SharedOCross
import Kernels.SparseAttention.SharedOTime

/-! # A total order on the writers of an output byte -/

namespace Lachesis.SparseAttention.Memory.Panel
open Front Exec

variable {k : KLaunch} {d : KDecoded} {H : History k d} {s t : Thread k}
    {i j n m w p I B B' a v c z q h : Nat} {e f x y : H.E} {u : Val}
    {R : Rec} {S T : Cursor} {tick : Option MbOp}

private theorem owner (left : Write H c z e B s i p a v) (right : Write H c z f B' t j q n m) :
    s = t ∧ a = n ∧ v = m := by
  obtain ⟨b,eq,head,lane⟩ := left.byte.same (by omega) (by omega) right.byte
  exact ⟨Prod.ext (Fin.ext (left.cta.trans right.cta.symm)) (Fin.ext (by omega)),eq,lane⟩

theorem Write.alone (clock : Bank.Clock H)
    (left : Write H c z e B s i p a v) (right : Write H c z f B t j q n m) : e = f := by
  obtain ⟨rfl,rfl,rfl⟩ := owner left right
  obtain rfl := Index.same (Memory.unique clock (lastCell B)) left.index right.index
  obtain ⟨_,_,ev⟩ := left.event
  obtain ⟨_,_,ev'⟩ := right.event
  obtain ⟨_,hr,_,_,one,_⟩ := left.record
  exact CLC.one_own ev ev' hr ⟨_,one⟩

theorem Write.earlier (clock : Bank.Clock H)
    (left : Write H c z e B s i p a v) (right : Write H c z f B' t j q n m)
    (lt : B < B') : H.X.Cause e f := by
  obtain ⟨rfl,rfl,rfl⟩ := owner left right
  have ij := Station.before clock left.toStation right.toStation lt
  obtain ⟨_,_,ew⟩ := left.event
  obtain ⟨_,_,ey⟩ := right.event
  exact H.ok.po_acc_cause (H.po ew ey (.inl ij)) ew ey
    (by rw [proxy,ew]) (by rw [proxy,ey])

end Lachesis.SparseAttention.Memory.Panel

namespace Lachesis.SparseAttention.Memory.Outgoing
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d}
    {e f : H.E} {c z B B' : Nat} {b b' : Bool}

theorem same (O : Order H)
    (x : Outgoing H c z e B b) (y : Outgoing H c z f B' b')
    (eq : 8*B+4+(!b).toNat = 8*B'+4+(!b').toNat)
    (wr : H.X.Writes e) : e = f := by
  obtain rfl := x.writes.mp wr
  have h : B = B' ∧ b' = true := by cases b' <;> simp at eq ⊢ <;> omega
  obtain ⟨rfl,rfl⟩ := h
  cases x.detail with
  | write l =>
    cases y.detail with
    | write r => exact l.alone O.clock r

theorem earlier (O : Order H)
    (x : Outgoing H c z e B b) (y : Outgoing H c z f B' b')
    (lt : 8*B+4+(!b).toNat < 8*B'+4+(!b').toNat)
    (wr : H.X.Writes e ∨ H.X.Writes f) : H.X.Cause e f := by
  have known := wr.imp x.writes.mp y.writes.mp
  cases x.detail with
  | write l =>
    cases y.detail with
    | write r => exact l.earlier O.clock r (by simp at lt; omega)
    | read r => exact l.publish O.clock r (by simp at lt; omega)
  | read l =>
    cases y.detail with
    | write r => exact l.before O.clock r x.here.2.1 (by simp at lt; omega)
    | read => simp at known

end Lachesis.SparseAttention.Memory.Outgoing
#print axioms Lachesis.SparseAttention.Memory.Outgoing.earlier
