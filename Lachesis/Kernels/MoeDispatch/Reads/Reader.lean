import Kernels.MoeDispatch.Area.All
import Kernels.MoeDispatch.Combine.Aligned
import Kernels.MoeDispatch.Exchange.Readers
import Kernels.MoeDispatch.Exchange.Traces
import Kernels.MoeDispatch.Exchange.Receipt

/-! # Readers of a byte in the global address space

The area is independent of the call. For regions whose strides vary
with the call, keep both the actual reader and its local bound.
Atomic increments count as reads as well as writes. -/

namespace Lachesis.Dispatch.History.Sends
open Front Exec Exchange
variable {S : Launches} {C : Calls} {H : History S C} (D : H.Sends)

inductive Load (m b : Nat) (e : H.E) : Area → Prop where
  | phase (rank : m<8) (hb : b<4)
      (read : ∀ (U : Updates H) (cov : TickCoverage H), (U.clock cov).PhaseRead m e) :
      Load m b e .clock
  | done (rank : m<8) (hb : b<8) (wr : H.X.Writes e) : Load m b e .done
  | add {q y} (rank : m<8) (hq : q<8) (hy : y<4) (pos : b=At.sent q+y)
      (wr : H.X.Writes e) : Load m b e .sent
  | sent {t : S.Thread} {hk y} (rank : t.1.val%8=m) (lane : t.2.2.val<8)
      (hy : y<4) (pos : b=At.sent t.2.2.val+y)
      (won : (D.plan t hk).last.bid.chosen)
      (ev : H.X.ev e = .own t (t,Finish.countAt (D.plan t hk).triggerAt
          (C.rows (t.1.val/48) m) t.2.2.val+19) 0
        (.acc ⟨heapBytes t.1.val m (At.sent t.2.2.val) 4,
          .read .weak .ret ((D.plan t hk).last.count.value.told.own 0)⟩)) : Load m b e .sent
  | count {t : S.Thread} {i k q y x} (rank : t.1.val%8=m) (hq : q<8) (hy : y<4)
      (pos : b=At.received x q+y)
      (act : (t.1.val/8%6=2 ∧ Sanitize.Access H t i k e) ∨
        (t.1.val/8%6=4 ∧ Stage.Access H t i k e)) : Load m b e .count
  | dispatch {s y} (rank : m<8) (hs : s<8) (hy : y<4) (pos : b=At.dispatch s+y)
      (read : Test H m (At.dispatch s) e) : Load m b e .dispatch
  | map {t : S.Thread} {i o y v} (code : t.1.val/8%6=5) (rank : t.1.val%8=m)
      (row : t.2.1.val < C.rows (t.1.val/48) m) (lane : t.2.2.val < 8)
      (off : o=At.ranks ∨ o=At.indices C.capacity)
      (hy : y<4) (pos : b=o+(32*t.2.1.val+4*t.2.2.val)+y)
      (past : H.PastGrid e)
      (ev : H.X.ev e = .own t (t,i) 0 (.acc ⟨heapBytes t.1.val m
        (o+(32*t.2.1.val+4*t.2.2.val)) 4,.read .weak .ret v⟩)) : Load m b e .maps
  | payload {t : S.Thread} {i k} (code : t.1.val/8%6=3) (rank : t.1.val%8=m)
      (lo : At.payload C.capacity ≤ b)
      (hi : b < At.array C.capacity (C.slots (t.1.val/48)) 4)
      (access : H.Global t i k e) (act : Expert.Access H t i k e) : Load m b e .payload
  | combine {s y} (rank : m<8) (hs : s<8) (hy : y<4) (pos : b=At.combine C.capacity s+y)
      (read : Test H m (At.combine C.capacity s) e) : Load m b e .combine
  | returns {t : S.Thread} {i k} (code : t.1.val/8%6=5) (peer : m<8)
      (lo : At.contributions C.capacity ≤ b) (hi : b < At.size C.capacity)
      (access : H.Global t i k e) (act : Combine.Access H t i k e) : Load m b e .returns
  | input {j r p} (call : j<C.count) (rank : r<8) (hp : p<5)
      (idx : m=localMem j r p) : Load m b e (.tensor p)
  | staging {t : S.Thread} {i k} (code : t.1.val/8%6=4)
      (rank : m=localMem (t.1.val/48) (t.1.val%8) 5)
      (hi : b < 8*C.slots (t.1.val/48)*rowBytes)
      (access : H.Global t i k e) (act : Stage.Access H t i k e) : Load m b e (.tensor 5)

end Lachesis.Dispatch.History.Sends
