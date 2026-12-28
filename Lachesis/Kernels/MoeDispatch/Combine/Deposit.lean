import Kernels.MoeDispatch.Combine.Arrived
import Kernels.MoeDispatch.SharedValue
import Kernels.MoeDispatch.Launch.Lanes

/-! # The writer of each compacted word

The value and the owner lane of a word follow from the agreed mask,
independently of the position at which another lane reads that word. -/

namespace Lachesis.Dispatch.Combine
open Front Lachesis.Flow Exec
open AllReduce (sharedBytes sharedVec)

variable {S : Launches} {C : Calls} {H : History S C} {route : Router}
    {R : Replay H route} {t u : S.Thread} {a : Routes}
    {i j k o n v o' n' v' : Nat} {name name' : String}
    {ok : Record → Prop} {P : H.Prefix t ok}

inductive Deposit (t : S.Thread) (C : Calls) (a : Routes) :
    Nat → String → Nat → Nat → Nat → Prop where
  | count (first : t.2.2.val = 32) :
      Deposit t C a (countStep (S:=S) t) countName 0 4 a.compact.count
  | ptr (warp : t.2.2.val/32 = 1) (live : a.active (t.2.2.val%32)) :
      Deposit t C a (sourceStep (S:=S) t) sourcesName (8*indexOf a (t.2.2.val%32)) 8
        (a.ptr C (t.1.val/48) (t.1.val%8) (t.2.2.val%32))

def outputWord (t : S.Thread) (name : String) (o n v : Nat) : Record :=
  ⟨[[.acc ⟨sharedBytes t.1.val t.2.1.val name o n,.write .weak v⟩]],[]⟩

namespace Deposit

theorem warp (d : Deposit (S:=S) t C a i name o n v) : t.2.2.val/32 = 1 := by
  cases d with
  | count first => omega
  | ptr warp _ => exact warp

theorem span (d : Deposit (S:=S) t C a i name o n v) :
    i < rowsStep (S:=S) t a := by
  have warp := d.warp
  unfold rowsStep mergeAt
  rw [ite_eq_left warp]
  cases d with
  | count first =>
    unfold countStep endWarp publishStart countDone countStart afterIndex
    split_ifs <;> omega
  | ptr _ live =>
    rw [endWarp,ite_eq_left live]
    unfold sourceStep publishStart countDone countStart afterIndex
    split_ifs <;> omega

theorem fits (d : Deposit (S:=S) t C a i name o n v) (H : History S C)
    (valid : a.Valid (C.slots (t.1.val/48))) : v < 2^(8*n) := by
  cases d with
  | count =>
    exact (Routes.compact_valid valid).size.trans_lt (by decide)
  | ptr _ live =>
    exact pointer_lt H t rfl rfl valid live

theorem on_path (d : Deposit (S:=S) t C a i name o n v) (p : Plan P a)
    (hn : active (S:=S) t C) (hv : Votes a p.data.vote) :
    P.recd i = outputWord (S:=S) t name o n v := by
  have warp := d.warp
  have fit := d.fits H p.valid
  cases d with
  | count first =>
    have eq : P.recd (countStep (S:=S) t) = countWrite t.1.val t.2.1.val p.data.vote := by
      exact ((p.middle hn).path.record
        (by simp [compaction,gather,publishCount,first,countStep])).2.2
    rw [eq,countWrite,hv.number]
    change outputWord (S:=S) t countName 0 4 (a.compact.count % 2^(8*4)) = _
    rw [Nat.mod_eq_of_lt fit]
  | ptr _ live =>
    have eq : P.recd (sourceStep (S:=S) t) =
        sourceWrite t.1.val t.2.1.val (place p.data.vote (t.2.2.val%32))
          (a.ptr C (t.1.val/48) (t.1.val%8) (t.2.2.val%32)) := by
      exact ((p.middle hn).path.record
        (by simp [compaction,gather,warp,live,sourceEvents,sourceStep])).2.2
    rw [eq,sourceWrite,hv.place live]
    change outputWord (S:=S) t sourcesName (8*indexOf a (t.2.2.val%32)) 8
      (a.ptr C (t.1.val/48) (t.1.val%8) (t.2.2.val%32) % 2^(8*8)) = _
    rw [Nat.mod_eq_of_lt fit]

theorem unique (d : Deposit (S:=S) t C a i name o n v)
    (d' : Deposit (S:=S) u C a j name' o' n' v') {b b' : Nat}
    (hb : b < n) (hb' : b' < n')
    (same : (some t.1.val,Loc.byte name (some (t.2.1.val,none)) (o+b)) =
      (some u.1.val,Loc.byte name' (some (u.2.1.val,none)) (o'+b'))) :
    t = u ∧ i = j := by
  simp only [Prod.mk.injEq,Option.some.injEq,Loc.byte.injEq,and_true] at same
  obtain ⟨id,key,hx,off⟩ := same
  cases d with
  | count first =>
    cases d' with
    | ptr _ live => exact (apart key).elim
    | count next =>
      obtain rfl := thread_ext id hx (first.trans next.symm)
      exact ⟨rfl,rfl⟩
  | ptr warp live =>
    cases d' with
    | count first => exact (apart key.symm).elim
    | ptr warp' live' =>
      have eq := at_index live
      rw [show indexOf a (t.2.2.val%32) = indexOf a (u.2.2.val%32) by omega,at_index live'] at eq
      have := Option.some.inj eq.symm
      obtain rfl := thread_ext id hx (by omega)
      exact ⟨rfl,rfl⟩

end Deposit
end Lachesis.Dispatch.Combine
#print axioms Lachesis.Dispatch.Combine.Deposit.unique
