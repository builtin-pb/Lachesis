import Kernels.MoeDispatch.Finish.Data
import Kernels.MoeDispatch.Global

/-! # Places in global memory used by the dispatch epilogue

Keep the replies, instruction positions, and election result visible
before relying on the order of the block counter. -/

namespace Lachesis.Dispatch.Finish
open Front Exec

variable {S : Launches} {C : Calls}

def countAt (i n u : Nat) := passAt i n u+1
def postAt (i n u : Nat) := flagAt (countAt i n u) u

inductive Access (H : History S C) (t : S.Thread) (base n : Nat) (a : Data)
    (i k : Nat) (e : H.E) : Prop where
  | done (lane : t.2.2.val = 0) (live : n ≠ 0)
      (pos : i = base+9) (stage : k = 0)
      (ev : H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val (t.1.val%8) At.done 4,
        .rmw (.strong (.relaxed,.release) .gpu) (.atom (.alu (.add 32)) [1] 4)
          (some .ret) (a.bid.done.told.own 0)⟩))
  | countPhase (lane : t.2.2.val < 8) (won : a.bid.chosen)
      (pos : i = countAt base n t.2.2.val+4) (stage : k = 0)
      (ev : H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val (t.1.val%8) 0 4,
        .read .weak .ret (a.count.phase.told.own 0)⟩))
  | sent (lane : t.2.2.val < 8) (won : a.bid.chosen)
      (pos : i = countAt base n t.2.2.val+19) (stage : k = 0)
      (ev : H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val (t.1.val%8) (At.sent t.2.2.val) 4,
        .read .weak .ret (a.count.value.told.own 0)⟩))
  | received (lane : t.2.2.val < 8) (won : a.bid.chosen)
      (pos : i = countAt base n t.2.2.val+23) (stage : k = 0)
      (ev : H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val t.2.2.val
        (At.received (bank (a.count.phase.get 0)) (t.1.val%8)) 4,
        .write .weak (a.count.value.get 0%2^32)⟩))
  | flagPhase (lane : t.2.2.val < 32) (won : a.bid.chosen)
      (pos : i = postAt base n t.2.2.val+3) (stage : k = 0)
      (ev : H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val (t.1.val%8) 0 4,
        .read .weak .ret (a.flag.phase.told.own 0)⟩))
  | signal (lane : t.2.2.val < 8) (won : a.bid.chosen)
      (pos : i = postAt base n t.2.2.val+13) (stage : k = 0)
      (ev : H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val t.2.2.val (At.dispatch (t.1.val%8)) 4,
        .write (.strong .relaxed .sys) (a.flag.phase.get 0%2^32)⟩))
  | poll {v : Val} {op : Use .thread} (lane : t.2.2.val < 8) (won : a.bid.chosen)
      (pos : i = postAt base n t.2.2.val+23)
      (stage : (k = 0 ∧ op = .test (.cmp .ne 32 true (a.flag.phase.get 0) true)) ∨
        (k = 1 ∧ op = .wait (.cmp .ne 32 true (a.flag.phase.get 0) true)))
      (ev : H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val (t.1.val%8)
        (At.dispatch t.2.2.val) 4,.read (.strong .relaxed .sys) op v⟩))

end Lachesis.Dispatch.Finish
