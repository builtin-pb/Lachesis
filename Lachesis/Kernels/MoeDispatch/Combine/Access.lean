import Kernels.MoeDispatch.Combine.Announce
import Kernels.MoeDispatch.Global
import Kernels.MoeDispatch.Bar.Rounds

/-! # The seven places in combine that access global memory

All positions refer to a launch's own address space. Keep both the
announcement and the poll's stage number for the two-rank handshake.
The read of a contribution has already crossed the first barrier. -/

namespace Lachesis.Dispatch.Combine
open Front Exec

variable {S : Launches} {C : Calls}

inductive Access (H : History S C) (t : S.Thread) (i k : Nat) (e : H.E) : Prop where
  | phase {v} (lane : t.2.2.val < 32) (pos : i = entry t.1.val + 14 + 5) (stage : k = 0)
      (ev : H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val (t.1.val%8) 0 4,
        .read .weak .ret v⟩))
  | signal {v} (lane : t.2.2.val < 8) (block : t.2.1.val = 0)
      (pos : i = entry t.1.val + 14 + 18) (stage : k = 0)
      (ev : H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val t.2.2.val
        (At.combine C.capacity (t.1.val%8)) 4,.write (.strong .release .sys) v⟩))
  | poll {v : Val} {z : Nat} {op : Use .thread} (lane : t.2.2.val < 8)
      (pos : i = pollStart t.2.1.val t.2.2.val (entry t.1.val+14)+8)
      (stage : (k = 0 ∧ op = .test (.cmp .ne 32 true z true)) ∨
        (k = 1 ∧ op = .wait (.cmp .ne 32 true z true)))
      (ev : H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val (t.1.val%8)
        (At.combine C.capacity t.2.2.val) 4,.read (.strong .relaxed .sys) op v⟩))
  | index {v} (lane : t.2.2.val < 8) (row : t.2.1.val < C.rows (t.1.val/48) (t.1.val%8))
      (stage : k = 0) (ev : H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val (t.1.val%8)
        (At.indices C.capacity + (32*t.2.1.val + 4*t.2.2.val)) 4,.read .weak .ret v⟩))
  | rank {v} (lane : t.2.2.val < 8) (row : t.2.1.val < C.rows (t.1.val/48) (t.1.val%8))
      (stage : k = 0) (ev : H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val (t.1.val%8)
        (At.ranks + (32*t.2.1.val + 4*t.2.2.val)) 4,.read .weak .ret v⟩))
  | pull {v q s a w} (peer : q < 8) (ticket : s < C.slots (t.1.val/48)) (vec : a < 896)
      (word : w < 4) (row : t.2.1.val < C.rows (t.1.val/48) (t.1.val%8)) (stage : k = 0)
      (bar : H.barAt t (barAt t.2.1.val t.2.2.val (entry t.1.val+14)))
      (later : barAt t.2.1.val t.2.2.val (entry t.1.val+14) < i)
      (ev : H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val q
        (At.contributions C.capacity + returnRow C (t.1.val/48) (t.1.val%8) s + 16*a + w*4) 4,
        .read .weak .ret v⟩))
  | output {v a w} (vec : a < 896) (word : w < 4)
      (row : t.2.1.val < C.rows (t.1.val/48) (t.1.val%8)) (stage : k = 0)
      (ev : H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val 8
        (t.2.1.val*rowBytes + 16*a + w*4) 4,.write .weak v⟩))

end Lachesis.Dispatch.Combine
