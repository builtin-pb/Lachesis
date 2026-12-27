import Kernels.MoeDispatch.Area.Partition
import Kernels.MoeDispatch.Area.Words
import Kernels.MoeDispatch.Send.Access
import Kernels.MoeDispatch.Done.Counter
import Kernels.MoeDispatch.Exchange.Update
import Kernels.MoeDispatch.Exchange.Combine
import Kernels.MoeDispatch.Finish.Side

/-! # The possible writers of a global byte

Only the address guard of a dispatch store is used here. Its slot
can be any in-bounds slot. Similarly a count write can still hit
either bank. This first classification is available before any
read from the workspace has been justified. -/

namespace Lachesis.Dispatch.History.Sends
open Front Exec Exchange

variable {S : Launches} {C : Calls} {H : History S C} (D : H.Sends)

inductive Store (m b : Nat) (e : H.E) : Area → Prop where
  | tick {i} (step : Tick H i m e) : Store m b e .clock
  | reset (which : ∃ j, Reset H j m At.done e) : Store m b e .done
  | done {t : S.Thread} {hk} (rank : t.1.val%8 = m) (lane : t.2.2.val=0)
      (live : C.rows (t.1.val/48) m ≠ 0)
      (step : AtStep H t ((D.plan t hk).triggerAt+9) 0 e) : Store m b e .done
  | sent {q y} (hq : q<8) (hy : y<4) (pos : b=At.sent q+y)
      (which : (∃ j, Reset H j m (At.sent q) e) ∨ ∃ j, Increment H j m (At.sent q) .relaxed e) :
      Store m b e .sent
  | count {t : S.Thread} {i k}
      (act : (t.1.val/8%6=0 ∧ Prepare.Access H t i k e) ∨
        ∃ hk, Finish.Access H t (D.plan t hk).triggerAt (C.rows (t.1.val/48) (t.1.val%8))
          (D.plan t hk).last i k e) : Store m b e .count
  | dispatch {j s y} (hy : y<4) (pos : b=At.dispatch s+y)
      (step : D.Sent j s m e) : Store m b e .dispatch
  | map {t : S.Thread} {hk o v i y}
      (live : C.rows (t.1.val/48) m ≠ 0) (rank : t.1.val%8=m) (lane : t.2.2.val < 8)
      (which : (o=At.ranks ∧ v=(D.plan t hk).a.lane.peer t.2.2.val ∧ i=(D.plan t hk).mapStep+6) ∨
          (o=At.indices C.capacity ∧ v=(D.plan t hk).a.lane.ticket t.2.2.val ∧ i=(D.plan t hk).mapStep+10))
      (hy : y < 4) (pos : b=o+(32*t.2.1.val+4*t.2.2.val)+y)
      (ev : H.X.ev e = .own t (t,i) 0 (.acc ⟨heapBytes t.1.val m
        (o+(32*t.2.1.val+4*t.2.2.val)) 4,.write .weak (v%2^32)⟩)) : Store m b e .maps
  | payload {t : S.Thread} {i k fp v} (low : At.payload C.capacity ≤ b)
      (high : b < At.array C.capacity C.capacity 4)
      (ev : H.X.ev e = .own t (t,i) k (.acc ⟨fp,.write .weak v⟩))
      (act : (∃ hk, D.Access t hk i k e) ∨
        (t.1.val/8%6=2 ∧ t.1.val%8=m ∧ Sanitize.Access H t i k e)) : Store m b e .payload
  | combine {j s y} (hy : y<4) (pos : b=At.combine C.capacity s+y)
      (step : Announced H j s m e) : Store m b e .combine
  | returns {t : S.Thread} {i k fp v}
      (ev : H.X.ev e = .own t (t,i) k (.acc ⟨fp,.write .weak v⟩))
      (rank : t.1.val%8=m) (act : (t.1.val/8%6=3 ∧ Expert.Access H t i k e) ∨
        (t.1.val/8%6=4 ∧ Stage.Access H t i k e)) : Store m b e .returns
  | staging {t : S.Thread} {i k} (idx : t.1.val/8%6=3)
      (rank : m=localMem (t.1.val/48) (t.1.val%8) 5)
      (act : Expert.Access H t i k e) : Store m b e (.tensor 5)
  | output {t : S.Thread} {i k} (idx : t.1.val/8%6=5)
      (rank : m=localMem (t.1.val/48) (t.1.val%8) 6)
      (act : H.Global t i k e) : Store m b e (.tensor 6)

end Lachesis.Dispatch.History.Sends
