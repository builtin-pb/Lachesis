import Kernels.MoeDispatch.Launch.Records

/-! # Global-memory events on the local paths

The launch still owns each footprint here. The same staging tensor is
allocation 9 for the expert and allocation 8 for stage. A vector access
names its component and keeps the reply from that very path.
-/

namespace Lachesis.Dispatch
open Front Exec
variable {S : Launches} {C : Calls}

namespace Prepare

inductive Access (H : History S C) (t : S.Thread) (i k : Nat) (e : H.E) : Prop
  | previous {P : H.Prefix t (fun _ => True)} (pa : P.Aligned)
      (p : Plan P (t.1.val%8) t.2.2.val)
      (zero : t.2.2.val = 0)
      (at_ : i = entry t.1.val+15) (stage : k = 0)
      (past : H.PastGrid e)
      (ev : H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val (t.1.val%8) 0 4,
         .read .weak .ret (p.prev.told.own 0)⟩))
  | advance {P : H.Prefix t (fun _ => True)} (pa : P.Aligned)
      (p : Plan P (t.1.val%8) t.2.2.val)
      (zero : t.2.2.val = 0)
      (at_ : i = entry t.1.val+17) (stage : k = 0)
      (past : H.PastGrid e)
      (ev : H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val (t.1.val%8) 0 4,
         .write .weak ((p.prev.get 0+1)%2^32)⟩))
  | done {P : H.Prefix t (fun _ => True)} (pa : P.Aligned)
      (p : Plan P (t.1.val%8) t.2.2.val)
      (zero : t.2.2.val = 0)
      (at_ : i = entry t.1.val+19) (stage : k = 0)
      (past : H.PastGrid e)
      (ev : H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val (t.1.val%8) At.done 4,
         .write .weak 0⟩))
  | sent {P : H.Prefix t (fun _ => True)} (pa : P.Aligned)
      (p : Plan P (t.1.val%8) t.2.2.val)
      (at_ : i = joinAt (entry t.1.val) t.2.2.val+7) (stage : k = 0)
      (past : H.PastGrid e)
      (ev : H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val (t.1.val%8) (At.sent t.2.2.val) 4,
         .write .weak 0⟩))
  | phase {P : H.Prefix t (fun _ => True)} (pa : P.Aligned)
      (p : Plan P (t.1.val%8) t.2.2.val)
      (at_ : i = joinAt (entry t.1.val) t.2.2.val+8) (stage : k = 0)
      (past : H.PastGrid e)
      (ev : H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val (t.1.val%8) 0 4,
         .read .weak .ret (p.phase.told.own 0)⟩))
  | received {P : H.Prefix t (fun _ => True)} (pa : P.Aligned)
      (p : Plan P (t.1.val%8) t.2.2.val)
      (at_ : i = joinAt (entry t.1.val) t.2.2.val+18) (stage : k = 0)
      (past : H.PastGrid e)
      (ev : H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val (t.1.val%8) (At.received (1-bank (p.phase.get 0)) t.2.2.val) 4,
         .write .weak (2^32-1)⟩))

end Prepare

namespace Sanitize

inductive Access (H : History S C) (t : S.Thread) (i k : Nat) (e : H.E) : Prop
  | phase {P : H.Prefix t (fun _ => True)} (pa : P.Aligned)
      (p : Plan P (t.1.val%8) (C.slots (t.1.val/48)) (256*t.2.1.val+t.2.2.val))
      (live : (256*t.2.1.val+t.2.2.val) < 8*(C.slots (t.1.val/48)))
      (at_ : i = entry t.1.val+22) (stage : k = 0)
      (ev : H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val (t.1.val%8) 0 4,
         .read .weak .ret (p.phase.told.own 0)⟩))
  | count {P : H.Prefix t (fun _ => True)} (pa : P.Aligned)
      (p : Plan P (t.1.val%8) (C.slots (t.1.val/48)) (256*t.2.1.val+t.2.2.val))
      (live : (256*t.2.1.val+t.2.2.val) < 8*(C.slots (t.1.val/48)))
      (at_ : i = entry t.1.val+30) (stage : k = 0)
      (ev : H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val (t.1.val%8) (At.received (bank (p.phase.get 0)) ((256*t.2.1.val+t.2.2.val)/(C.slots (t.1.val/48)))) 4,
         .read .weak .ret (p.count.told.own 0)⟩))
  | clear {P : H.Prefix t (fun _ => True)} (pa : P.Aligned)
      (p : Plan P (t.1.val%8) (C.slots (t.1.val/48)) (256*t.2.1.val+t.2.2.val))
      (live : (256*t.2.1.val+t.2.2.val) < 8*(C.slots (t.1.val/48)))
      (pad : ¬used (256*t.2.1.val+t.2.2.val) (C.slots (t.1.val/48)) p.count)
      (a : Nat) (ha : a < 2)
      (b : Nat) (hb : b < 4)
      (at_ : i = entry t.1.val+57+a) (stage : k = 0)
      (ev : H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val (t.1.val%8) (At.array C.capacity (C.slots (t.1.val/48)) 2+32*(256*t.2.1.val+t.2.2.val)+16*a+4*b) 4,
         .write .weak (2^32-1)⟩))

end Sanitize

namespace Expert

inductive Access (H : History S C) (t : S.Thread) (i k : Nat) (e : H.E) : Prop
  | input {P : H.Prefix t (fun _ => True)} (pa : P.Aligned)
      (p : Plan P (t.1.val%8) (C.slots (t.1.val/48)) (256*t.2.1.val+t.2.2.val) (C.direct (t.1.val/48) (t.1.val%8)))
      (active : (256*t.2.1.val+t.2.2.val) < 8*(C.slots (t.1.val/48))*widths.sum/16)
      (b : Nat) (hb : b < 4)
      (at_ : i = entry t.1.val+10) (stage : k = 0)
      (ev : H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val (t.1.val%8) (At.payload C.capacity+16*(256*t.2.1.val+t.2.2.val)+4*b) 4,
         .read .weak .ret (p.received.own b)⟩))
  | source {P : H.Prefix t (fun _ => True)} (pa : P.Aligned)
      (p : Plan P (t.1.val%8) (C.slots (t.1.val/48)) (256*t.2.1.val+t.2.2.val) (C.direct (t.1.val/48) (t.1.val%8)))
      (b : Nat) (hb : b < 4)
      (at_ : i = after (entry t.1.val) (C.slots (t.1.val/48)) (256*t.2.1.val+t.2.2.val)+4) (stage : k = 0)
      (ev : H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val 8 (16*(256*t.2.1.val+t.2.2.val)+4*b) 4,
         .read .weak .ret (p.y.told.own b)⟩))
  | send {P : H.Prefix t (fun _ => True)} (pa : P.Aligned)
      (p : Plan P (t.1.val%8) (C.slots (t.1.val/48)) (256*t.2.1.val+t.2.2.val) (C.direct (t.1.val/48) (t.1.val%8)))
      (b : Nat) (hb : b < 4)
      (at_ : i = after (entry t.1.val) (C.slots (t.1.val/48)) (256*t.2.1.val+t.2.2.val)+5) (stage : k = 0)
      (ev : H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val (if (C.direct (t.1.val/48) (t.1.val%8)) then (t.1.val%8) else 9)
          ((if (C.direct (t.1.val/48) (t.1.val%8)) then At.contributions C.capacity+16*(256*t.2.1.val+t.2.2.val) else 16*(256*t.2.1.val+t.2.2.val))+4*b) 4,
         .write .weak (p.y.get b % 2^32)⟩))

end Expert

namespace Stage

inductive Access (H : History S C) (t : S.Thread) (i k : Nat) (e : H.E) : Prop
  | phase {P : H.Prefix t (fun _ => True)} (pa : P.Aligned)
      (p : Plan P (t.1.val%8) (C.slots (t.1.val/48)) t.2.1.val t.2.2.val (C.direct (t.1.val/48) (t.1.val%8)))
      (at_ : i = entry t.1.val+15) (stage : k = 0)
      (past : H.PastGrid e)
      (ev : H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val (t.1.val%8) 0 4,
         .read (.strong .relaxed .gpu) .ret (p.phase.told.own 0)⟩))
  | advance {P : H.Prefix t (fun _ => True)} (pa : P.Aligned)
      (p : Plan P (t.1.val%8) (C.slots (t.1.val/48)) t.2.1.val t.2.2.val (C.direct (t.1.val/48) (t.1.val%8)))
      (zero : t.2.1.val = 0 ∧ t.2.2.val = 0)
      (at_ : i = entry t.1.val+26) (stage : k = 0)
      (past : H.PastGrid e)
      (ev : H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val (t.1.val%8) 0 4,
         .write (.strong .relaxed .gpu) ((p.phase.get 0+1)%2^32)⟩))
  | count {P : H.Prefix t (fun _ => True)} (pa : P.Aligned)
      (p : Plan P (t.1.val%8) (C.slots (t.1.val/48)) t.2.1.val t.2.2.val (C.direct (t.1.val/48) (t.1.val%8)))
      (staged : (C.direct (t.1.val/48) (t.1.val%8)) = false)
      (at_ : i = after (entry t.1.val) t.2.1.val t.2.2.val+10) (stage : k = 0)
      (past : H.PastGrid e)
      (ev : H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val (t.1.val%8) (At.received (bank (p.phase.get 0)) (t.2.1.val/(C.slots (t.1.val/48)))) 4,
         .read .weak .ret (p.count.told.own 0)⟩))
  | source {P : H.Prefix t (fun _ => True)} (pa : P.Aligned)
      (p : Plan P (t.1.val%8) (C.slots (t.1.val/48)) t.2.1.val t.2.2.val (C.direct (t.1.val/48) (t.1.val%8)))
      (staged : (C.direct (t.1.val/48) (t.1.val%8)) = false)
      (live : used t.2.1.val (C.slots (t.1.val/48)) p.count)
      (a : Nat) (ha : a < if t.2.2.val < 128 then 4 else 3)
      (b : Nat) (hb : b < 4)
      (at_ : i = readAt (after (entry t.1.val) t.2.1.val t.2.2.val) t.2.2.val a) (stage : k = 0)
      (past : H.PastGrid e)
      (ev : H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val 8 (t.2.1.val*rowBytes+16*t.2.2.val+4096*a+4*b) 4,
         .read .weak .ret ((p.vs a).told.own b)⟩))
  | send {P : H.Prefix t (fun _ => True)} (pa : P.Aligned)
      (p : Plan P (t.1.val%8) (C.slots (t.1.val/48)) t.2.1.val t.2.2.val (C.direct (t.1.val/48) (t.1.val%8)))
      (staged : (C.direct (t.1.val/48) (t.1.val%8)) = false)
      (live : used t.2.1.val (C.slots (t.1.val/48)) p.count)
      (a : Nat) (ha : a < if t.2.2.val < 128 then 4 else 3)
      (b : Nat) (hb : b < 4)
      (at_ : i = readAt (after (entry t.1.val) t.2.1.val t.2.2.val) t.2.2.val a+2) (stage : k = 0)
      (past : H.PastGrid e)
      (ev : H.X.ev e = .own t (t,i) k (.acc ⟨heapBytes t.1.val (t.1.val%8) (At.contributions C.capacity+(t.2.1.val*rowBytes+16*t.2.2.val+4096*a)+4*b) 4,
         .write .weak ((p.vs a).get b % 2^32)⟩))

end Stage

end Lachesis.Dispatch
