import Kernels.MoeDispatch.Send.Resolve
import Kernels.MoeDispatch.Send.Target

/-! # The store selected by the shared pointer

The ticket test alone decides execution. Once a store is known
to have a preceding load, even a prefix cannot use an arbitrary
address for the store. -/

namespace Lachesis.Dispatch.History.Sends
open Front Exec Send
variable {S : Launches} {C : Calls} {H : History S C} (D : H.Sends)
    {t w : S.Thread} {ht : t.1.val/8%6 = 1} {hw : w.1.val/8%6 = 1}
    {d k a i l : Nat} {e : H.E}

theorem loaded {x : Ev Location} (hn : Row (S:=S) C t) (hd : d < 4) (hv : k < iters d t.2.2.val)
    (ha : a < 8) (he : H.X.ev e = .own t (t,i) l x) (before : (D.plan t ht).colStep d k a < i) :
    ∃ f, D.Loaded t ht d k a f :=
  (D.path t).earlier (D.aligned t ht) he ((D.plan t ht).dest_record hn hd hv ha) ⟨0,rfl⟩ (.inl before)

theorem choose (hn : Row (S:=S) C t) (hd : d < 4) (ha : a < 8)
    (read : D.Loaded t ht d k a e) (idx : w.1=t.1) (cta : w.2.1.val=t.2.1.val)
    (lane : w.2.2.val=a) (hw : w.1.val/8%6 = 1) :
    let p := D.plan t ht
    let q := D.plan w hw
    ¬skip (p.ptr d k a) ↔ q.occupied := by
  dsimp only
  have eq := D.resolve hn hd ha read idx cta lane
  rw [skip,pointer,eq,Val.loaded,Nat.mod_mod,Nat.mod_mod,Plan.cellValue]
  by_cases hit : (D.plan w hw).occupied
  · have m := (H.contract.valid.step _ (H.contract.bound w.1)).2.1.trans H.contract.valid.room
    have peer : (D.plan w hw).a.lane.peer w.2.2.val < 8 := ticket_ok (reserved_ok _ _ _ _) m hit
    have bound := cellBounds H w.1 rfl rfl peer hd hit
    rw [ite_eq_left hit,Nat.mod_eq_of_lt ((Nat.le_add_right _ _).trans_lt bound.2)]
    exact iff_of_true (Nat.ne_of_gt bound.1) hit
  rw [ite_eq_right hit,Nat.zero_mod]
  simp [hit]

theorem place (hn : Row (S:=S) C t) (hd : d < 4) (hv : k < iters d t.2.2.val)
    (ha : a < 8) (read : D.Loaded t ht d k a e) (idx : w.1=t.1) (cta : w.2.1.val=t.2.1.val)
    (lane : w.2.2.val=a) (hw : w.1.val/8%6 = 1) (go : ¬skip ((D.plan t ht).ptr d k a)) :
    let p := D.plan t ht
    let q := D.plan w hw
    let dst := q.a.lane.peer w.2.2.val
    let y := q.a.lane.ticket w.2.2.val % 2^32
    dst < 8 ∧ y < C.slots (t.1.val/48) ∧
    vectorStore (S.prog.env t) ((pointer (p.ptr d k a)+byteAt t.2.2.val k)%2^64) (quad (p.input d k)) =
      writeVec (heapVec t.1.val dst (offset C (t.1.val/48) (t.1.val%8) d y+byteAt t.2.2.val k) 4 4)
        .weak 4 (quad (p.input d k)) := by
  dsimp only
  have hit := (D.choose hn hd ha read idx cta lane hw).mp go
  have m := (H.contract.valid.step _ (H.contract.bound w.1)).2.1.trans H.contract.valid.room
  have peer : (D.plan w hw).a.lane.peer w.2.2.val < 8 := ticket_ok (reserved_ok _ _ _ _) m hit
  have bound := cellBounds H w.1 rfl rfl peer hd hit
  have ptr := D.resolve hn hd ha read idx cta lane
  rw [Plan.cellValue,ite_eq_left hit] at ptr
  rw [pointer,ptr,Val.loaded,Nat.mod_mod]
  simp only [Nat.mod_eq_of_lt ((Nat.le_add_right _ _).trans_lt bound.2)]
  have geom := vecOffset hd (iteration.mp hv)
  refine ⟨peer,by rw [← congrArg Fin.val idx]; exact hit,?_⟩
  have same := Send.scatter H t (congrArg (fun κ : Fin S.launches.length => κ.val/48) idx.symm)
    (congrArg (fun κ : Fin S.launches.length => κ.val%8) idx.symm) peer hd hit geom.1 geom.2
    ((D.plan t ht).input d k)
  simpa only [idx] using same

end Lachesis.Dispatch.History.Sends
#print axioms Lachesis.Dispatch.History.Sends.place
