import Kernels.FA4Backward.Main.ComputeValueNumber

/-! # What an event can share with a writer

On equality a second writer is the original event. A same-number
read has either been published by it, or is its paired C input in
the very same unit. -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Exec Issuer

set_option maxHeartbeats 1300000
set_option maxRecDepth 16000

variable {S : Launches} {D : Setup S} {H : History S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {i j x y d r c k n g z : Nat}
  {a e : H.E} {op : AsyncOp} {p : Product t} {slot : Option Nat}

structure Encounter (H : History S) (a e : H.E) (i j : Nat) : Prop where
  left : i < j → H.X.BaseCause a e
  right : j < i → H.X.BaseCause e a
  common : i = j → a = e ∨ H.X.Reads e ∧
    (H.X.BaseCause a e ∨ (H.X.SameUnit a e ∧ H.X.operand? e = some .acc))

theorem ahead (lt : i < j) (h : H.X.BaseCause a e) : Encounter H a e i j :=
  ⟨fun _ => h,fun bad => (lt.asymm bad).elim,fun bad => (lt.ne bad).elim⟩

theorem behind (lt : j < i) (h : H.X.BaseCause e a) : Encounter H a e i j :=
  ⟨fun bad => (lt.asymm bad).elim,fun _ => h,fun bad => (lt.ne' bad).elim⟩

theorem ahead_read (le : i ≤ j) (rd : H.X.Reads e) (h : H.X.BaseCause a e) :
    Encounter H a e i j :=
  ⟨fun _ => h, fun bad => (not_lt_of_ge le bad).elim,fun _ => .inr ⟨rd,.inl h⟩⟩

theorem Encounter.ordered (order : Encounter H a e i j) (ne : a ≠ e)
    (self : H.X.SameUnit a e → (H.X.operand? e).any (· != .acc)) :
    H.X.BaseCause a e ∨ H.X.BaseCause e a := by
  rcases lt_trichotomy i j with lt|eq|gt
  · exact .inl (order.left lt)
  · rcases ((order.common eq).resolve_left ne).2 with edge|⟨same,acc⟩
    · exact .inl edge
    have bad := self same
    rw [acc] at bad
    cases bad
  exact .inr (order.right gt)

theorem Encounter.same (order : Encounter H a e i i) (pay : Payload H e)
    (wr : H.X.Writes e) : a = e :=
  (order.common rfl).resolve_right fun no => pay.2.2 no.1 wr

theorem Matrix.before (x : Matrix D H pos t c r d a z i)
    (y : Matrix D H pos t c r d e z j) (path : Load.Evidence D H pos)
    (lt : i < j) (wr : H.X.Writes a ∨ H.X.Writes e) : H.X.BaseCause a e := by
  obtain ⟨p,slot,_,_,h,rfl,_⟩ := x.source
  have left := x.act.work
  have right := y.act.work
  rw [← h.op] at left right
  apply Product.Work.before (p:=p) left right ((path.emb x.act.active).mono (by unfold site; omega))
  rcases x.rw with ⟨_,wa⟩|⟨ra,wa⟩ <;> rcases y.rw with ⟨_,we⟩|⟨re,we⟩
  · exact .inr ⟨.inl wa,we⟩
  · exact .inl ⟨wa,we⟩
  · exact .inr ⟨.inr wa,we⟩
  exact (wr.elim (x.act.payload.2.2 ra) (y.act.payload.2.2 re)).elim

theorem Matrix.same (x : Matrix D H pos t c r d a z i)
    (y : Matrix D H pos t c r d e z i) (wr : H.X.Writes a) :
    Encounter H a e (2*i) (2*i) := by
  refine ⟨fun no => (lt_irrefl _ no).elim,fun no => (lt_irrefl _ no).elim,?_⟩
  intro _
  obtain ⟨p,slot,_,_,h,rfl,hr,_⟩ := x.source
  have left := x.act.work
  have right := y.act.work
  rw [← h.op] at left right
  have hl := x.act.touch.hit
  have he := y.act.touch.hit
  rcases y.rw with ⟨we,_⟩|⟨rd,operand⟩
  · exact .inl (Product.Work.unique hr right left we wr he hl)
  obtain ⟨_,_,j,mem⟩ := Product.Work.write x.act.active hr left wr hl
  have same := (Product.Work.read x.act.active hr right rd he h.clean mem).2.2.2 a wr hl left
  obtain ⟨o,ev,av⟩ := same
  exact .inr ⟨rd,.inr ⟨⟨o,av,ev⟩,operand⟩⟩

theorem same_stream (x : Matrix D H pos t c r d a z i)
    (y : Matrix D H pos t c r d e z j) (path : Load.Evidence D H pos)
    (wr : H.X.Writes a) : Encounter H a e (2*i) (2*j) := by
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact ahead (by omega) (x.before y path lt (.inl wr))
  · exact x.same y wr
  exact behind (by omega) (y.before x path gt (.inr wr))

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.same_stream
