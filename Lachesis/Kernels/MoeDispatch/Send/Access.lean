import Kernels.MoeDispatch.Send.Target
import Kernels.MoeDispatch.Finish.Access
import Kernels.MoeDispatch.Launch.Grid

/-! # Global accesses in the dispatch path

The early accesses read IDs, reserve tickets and fill maps. In the
copy loop the destination lane supplies both the rank and the slot.
The epilogue uses the same thread plan as the copy. -/

namespace Lachesis.Dispatch.History.Sends
open Front Exec Send

variable {S : Launches} {C : Calls} {H : History S C} (D : H.Sends)

inductive Access (t : S.Thread) (hk : t.1.val/8%6 = 1) (i k : Nat) (e : H.E) : Prop where
  | id (live : C.rows (t.1.val/48) (t.1.val%8) ≠ 0) (lane : t.2.2.val < 8)
      (stage : k=0) (ev : H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val 10
        (32*t.2.1.val+4*t.2.2.val) 4,.read .weak .ret ((D.plan t hk).a.lane.id.told.own 0)⟩))
  | add (live : C.rows (t.1.val/48) (t.1.val%8) ≠ 0) (lane : t.2.2.val < 8)
      (won : (D.plan t hk).elected) (pos : i=(D.plan t hk).addStep) (stage : k=0)
      (ev : H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val (t.1.val%8)
        (At.sent (rank ((D.plan t hk).a.lane.expert t.2.2.val))) 4,
        .rmw (.strong (.relaxed,.relaxed) .gpu) (.atom (.alu (.add 32)) [1] 4)
          (some .ret) ((D.plan t hk).a.lane.counter.told.own 0)⟩))
  | map {o v} (live : C.rows (t.1.val/48) (t.1.val%8) ≠ 0) (lane : t.2.2.val < 8)
      (which : (o=At.ranks ∧ v=(D.plan t hk).a.lane.peer t.2.2.val ∧ i=(D.plan t hk).mapStep+6) ∨
          (o=At.indices C.capacity ∧ v=(D.plan t hk).a.lane.ticket t.2.2.val ∧ i=(D.plan t hk).mapStep+10))
      (stage : k=0) (ev : H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val (t.1.val%8)
        (o+(32*t.2.1.val+4*t.2.2.val)) 4,.write .weak (v%2^32)⟩))
  | source {d v b} (live : C.rows (t.1.val/48) (t.1.val%8) ≠ 0) (hd : d < 4)
      (hv : Owns d t.2.2.val v) (hb : b < 4) (pos : i=(D.plan t hk).vecStep v)
      (stage : k=0) (ev : H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val (8+d)
        (t.2.1.val*width d+byteAt t.2.2.val v+4*b) 4,
        .read .weak .ret (((D.plan t hk).a.inputs.atVec v).told.own b)⟩))
  | send {w : S.Thread} {hw d v b q y} (live : C.rows (t.1.val/48) (t.1.val%8) ≠ 0)
      (idx : w.1=t.1) (cta : w.2.1.val=t.2.1.val) (lane : w.2.2.val < 8)
      (hd : d < 4) (hv : Owns d t.2.2.val v) (hb : b < 4)
      (pos : i=(D.plan t hk).storeStep v w.2.2.val)
      (go : ¬skip ((D.plan t hk).a.ptr w.2.2.val))
      (peer : q=(D.plan w hw).a.lane.peer w.2.2.val) (hq : q < 8)
      (ticket : y=(D.plan w hw).a.lane.ticket w.2.2.val%2^32)
      (hy : y < C.slots (t.1.val/48)) (stage : k=0)
      (ev : H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val q
        (Send.offset C (t.1.val/48) (t.1.val%8) d y+byteAt t.2.2.val v+4*b) 4,
        .write .weak (((D.plan t hk).a.inputs.atVec v).get b%2^32)⟩))
  | finish (epilogue : Finish.Access H t (D.plan t hk).triggerAt
      (C.rows (t.1.val/48) (t.1.val%8)) (D.plan t hk).last i k e)

end Lachesis.Dispatch.History.Sends
