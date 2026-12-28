import Kernels.MoeDispatch.Combine.Plan
import Kernels.MoeDispatch.Boundary

/-! # Replies to check in combine

The chosen map determines four sorts of scalar reads. The global
index and rank cells are distinct even for the smallest call.
Shared addresses are disjoint by name or offset. No reply to a
vector load is selected here. -/

namespace Lachesis.Dispatch.Combine
open Front
open AllReduce (sharedBytes)

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {a : Routes} {l l' : List Location} {v w : Nat}

inductive Expected (t : S.Thread) (C : Calls) (a : Routes) : List Location → Nat → Prop where
  | index (hn : C.rows (t.1.val/48) (t.1.val%8) ≠ 0) (lane : (t.2.2.val%32) < 8) :
      Expected t C a (cell t.1.val (t.1.val%8) (At.indices C.capacity) t.2.1.val (t.2.2.val%32))
        (a.ticket (t.2.2.val%32))
  | rank (hn : C.rows (t.1.val/48) (t.1.val%8) ≠ 0) (live : a.active (t.2.2.val%32)) :
      Expected t C a (cell t.1.val (t.1.val%8) At.ranks t.2.1.val (t.2.2.val%32))
        (a.rank (t.2.2.val%32))
  | count : Expected t C a (sharedBytes t.1.val t.2.1.val countName 0 4) a.compact.count
  | ptr (k : Nat) (hk : k < a.compact.count) :
      Expected t C a (sharedBytes t.1.val t.2.1.val sourcesName (8*k) 8)
        (pointer C (t.1.val/48) (t.1.val%8) a.compact k)

def allow (t : S.Thread) (C : Calls) (a : Routes) (r : Record) : Prop :=
  ∀ l v x, Expected (S:=S) t C a l v → r = oneRead l x → x = .num v

theorem checks : Checks (allow (S:=S) t C a) := by
  intro r bad
  unfold allow at bad
  push Not at bad
  obtain ⟨l,_,x,_,eq,_⟩ := bad
  exact ⟨l,x,eq⟩

theorem Expected.disjoint (h : Expected (S:=S) t C a l v) (p : Var) (o n : Nat) :
    l ≠ paramBytes (S:=S) t.1 p o n := by
  intro eq
  have first := congrArg (fun xs => xs[0]?) eq
  cases n <;> cases h <;> simp [paramBytes,cell,heapBytes,sharedBytes] at first

theorem Expected.unique (h : Expected (S:=S) t C a l v) (H : History S C)
    (h' : Expected (S:=S) t C a l' w) (eq : l = l') : v = w := by
  have first := congrArg (fun xs => xs[0]?) eq
  have ne : At.indices C.capacity ≠ At.ranks := by
    have lim := H.contract.valid.step (t.1.val/48) (H.contract.bound t.1)
    unfold At.indices At.align At.ranks
    omega
  cases h <;> cases h' <;> try rfl
  all_goals simp [cell,heapBytes,sharedBytes,ne,Ne.symm ne,apart,Ne.symm apart] at first
  congr 1

theorem Expected.known (h : Expected (S:=S) t C a l v) (H : History S C) :
    Known (Follows (S:=S) t.1 (allow (S:=S) t C a)) l v := by
  intro x
  constructor
  · intro good
    exact good.2.2 l _ x h rfl
  rintro rfl
  refine ⟨?_,by simp [oneRead,refused],?_⟩
  · intro idx p o n w _ _ eq
    simp only [argumentRead,oneRead,StepOut.mk.injEq,List.cons.injEq,Ev.acc.injEq,
      Lachesis.Access.mk.injEq,Op.read.injEq,true_and,and_true] at eq
    exact (h.disjoint p o n eq.1).elim
  intro l' w x h' eq
  simp only [oneRead,StepOut.mk.injEq,List.cons.injEq,Ev.acc.injEq,
    Lachesis.Access.mk.injEq,Op.read.injEq,true_and,and_true] at eq
  exact eq.2.symm.trans (congrArg Val.num (h.unique H h' eq.1))

theorem input (H : History S C) (valid : a.Valid (C.slots (t.1.val/48))) :
    Input (S:=S) t C (allow (S:=S) t C a) a := by
  refine ⟨?_,?_,valid,fun hn => ⟨fun h => (Expected.index hn h).known H,
    fun h => (Expected.rank hn h).known H⟩,Expected.count.known H,fun k hk => (Expected.ptr k hk).known H⟩
  · intro p o n v l w x h eq
    simp only [argumentRead,oneRead,StepOut.mk.injEq,List.cons.injEq,Ev.acc.injEq,
      Lachesis.Access.mk.injEq,Op.read.injEq,true_and,and_true] at eq
    exact (h.disjoint p o n eq.1.symm).elim
  intro _ _ _ _ _ _ _ _ _ _ eq
  cases eq

end Lachesis.Dispatch.Combine
#print axioms Lachesis.Dispatch.Combine.input
