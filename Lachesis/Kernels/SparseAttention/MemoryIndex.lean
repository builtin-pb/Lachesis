import Kernels.SparseAttention.MemoryOrdinal
import Kernels.SparseAttention.BankStamp

/-! # Record order inside an interval between two mbarriers -/

namespace Lachesis.SparseAttention.Memory
open Front

variable {k : KLaunch} {d : KDecoded} {H : History k d} {t : Thread k}
    {a b : MbOp} {i j m n g : Nat} {s : Cursor} {r : Rec} {f : Rec → Bool}

def Unique (H : History k d) (t : Thread k) (a : MbOp) :=
  ∀ ⦃i j⦄, H.AtTick t i a → H.AtTick t j a → i = j

structure Index (H : History k d) (t : Thread k) (i : Nat) (a : MbOp)
    (f : Rec → Bool) (n : Nat) : Prop where
  start : ∃ j < i, H.AtTick t j a ∧ Bank.place H t i = Bank.place H t j + 1 ∧
    n = (((H.runs t).take i).drop (j+1)).countP f
  hit : ∃ r, (H.runs t)[i]? = some r ∧ f r = true

theorem Prior.issue (p : Prior H t i s) (ha : s.mark = some a) (cell : Bank.Cell a.offset)
    (hr : (H.runs t)[i]? = some r) (issue : Cursor.isIssue r = true) :
    Index H t i a Cursor.isIssue s.issues := by
  obtain ⟨j,lt,stamp,count,_,pos⟩ := p a ha
  exact ⟨⟨_,lt,stamp,pos cell,count⟩,_,hr,issue⟩

theorem Prior.store (p : Prior H t i s) (ha : s.mark = some a) (cell : Bank.Cell a.offset)
    (hr : (H.runs t)[i]? = some r) (store : Cursor.isStore r = true) :
    Index H t i a Cursor.isStore s.stores := by
  obtain ⟨j,lt,stamp,_,count,pos⟩ := p a ha
  exact ⟨⟨_,lt,stamp,pos cell,count⟩,_,hr,store⟩

namespace Index

theorem lt (rigid : Unique H t a) (x : Index H t i a f m) (y : Index H t j a f n)
    (before : i < j) : m < n := by
  obtain ⟨l,lo,h,_,em⟩ := x.start
  obtain ⟨u,_,h',_,en⟩ := y.start
  obtain rfl := rigid h h'
  obtain ⟨r,hr,yes⟩ := x.hit
  have sub := List.take_prefix (i+1) ((H.runs t).take j)
  rw [List.take_take,min_eq_left before] at sub
  obtain ⟨tail,eq⟩ := sub
  have len : l+1 ≤ ((H.runs t).take i).length := by
    rw [List.length_take]
    have := (List.getElem?_eq_some_iff.mp hr).1
    omega
  rw [em,en,← eq,List.take_add_one,hr,Option.toList_some,List.append_assoc,
    List.drop_append_of_le_length len,List.countP_append,List.singleton_append,List.countP_cons]
  simp [yes]

theorem same (rigid : Unique H t a) (x : Index H t i a f n) (y : Index H t j a f n) :
    i = j := by
  rcases lt_trichotomy i j with l|e|l
  · exact (lt_irrefl _ (x.lt rigid y l)).elim
  · exact e
  · exact (lt_irrefl _ (y.lt rigid x l)).elim

theorem before (rigid : Unique H t a) (x : Index H t i a f m) (y : Index H t j a f n)
    (ord : m < n) : i < j := by
  rcases lt_trichotomy i j with l|e|l
  · exact l
  · subst j
    obtain ⟨_,_,h,_,rfl⟩ := x.start
    obtain ⟨_,_,h',_,rfl⟩ := y.start
    rw [rigid h h'] at ord
    exact (lt_irrefl _ ord).elim
  · exact (ord.not_ge (y.lt rigid x l).le).elim

theorem following (clock : Bank.Clock H) (x : Index H t i a f n)
    (other : H.AtTick t j b) (cell : Bank.Cell b.offset)
    (after : ∀ l, H.AtTick t l a → Bank.place H t l < Bank.place H t j)
    (neq : i ≠ j) : i < j := by
  obtain ⟨l,_,stamp,eq,_⟩ := x.start
  have lt := after l stamp
  by_contra bad
  have := clock.before other cell (by omega : j < i)
  omega

end Index
end Lachesis.SparseAttention.Memory
#print axioms Lachesis.SparseAttention.Memory.Index.same
