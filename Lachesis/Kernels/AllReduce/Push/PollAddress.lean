import Kernels.AllReduce.Push.Send
import Kernels.AllReduce.Ring.Layout
import Kernels.AllReduce.Poll.Result

/-! # From the two turn words to the addresses of a poll -/

namespace Lachesis.AllReduce.Push
open Front

variable {S : Launches} {C : Calls} {t : S.Thread} {j r n x q lane : Nat} {w : Turn}

/-- The offsets used by the push after a correct turn read, for writes
and reads alike. -/
theorem Turn.shard_eq (H : History S C)
    (turn : w.first.get 0 = (C.turn+j)%3) (size : w.first.get 2 = C.size)
    (hx : x < 2048) (hq : q < 8) (hl : lane < 896) :
    w.shard x q lane = C.shardSlot j x q lane := by
  have bound := H.contract.room.2.2
  have := H.contract.slot_in (j:=j) (p:=0) (row:=x/8*8+q) (by decide) (by omega) hl
  have base : w.base = ((C.turn+j)%3*2) * (C.size/2) := by
    unfold base half twice
    rw [turn,size,Nat.mod_eq_of_lt bound,Nat.mod_eq_of_lt (by omega),Nat.mul_comm]
  rw [shard,base]
  change C.shardSlot j x q lane % 2^64 = _
  have fit : C.shardSlot j x q lane + 16 ≤ 3*C.size := this.1
  exact Nat.mod_eq_of_lt (by omega)

def Turn.ptr (w : Turn) (C : Calls) (r x lane q : Nat) : Nat :=
  (C.buffer r r + w.shard x q lane)%2^64

/-- Both address forms used by the scalar test and vector reload. -/
private theorem locate {count : Nat} {v off : Nat → Nat} (H : History S C)
    (hl : Launch C t.1.val j r n S.launches[t.1]) (hr : r < 8)
    (addr : ∀ q < count, v q %2^64 = C.buffer r r + off q)
    (bound : ∀ q < count, off q + 16 ≤ 3*C.size ∧ 16 ∣ off q) :
    Poll.Located (S.prog.env t) count v (fun q d => heapBytes t.1.val r (off q + 4*d) 4) := by
  have g := hl.buffers_at (H.admits t.1) hr
  have := g.bound
  have := H.contract.aligned.1 r r
  constructor
  · intro q hq
    obtain ⟨fit,align⟩ := bound q hq
    rw [addr q hq, H.elems_heap t (.inl rfl) g (by decide) (by omega) fit]
    rfl
  · intro q hq d hd
    obtain ⟨fit,align⟩ := bound q hq
    rw [← Nat.mod_add_mod,addr q hq,Nat.add_assoc,Nat.mod_eq_of_lt (by omega)]
    exact H.bytes_heap t (.inl rfl) g (by decide) (by omega) (by omega)

theorem located (H : History S C) (hl : Launch C t.1.val j r n S.launches[t.1])
    (hr : r < 8) (hx : x < 2048) (lane' : lane < 896)
    (turn : w.first.get 0 = (C.turn+j)%3) (size : w.first.get 2 = C.size) :
    Poll.Located (S.prog.env t) 8 (w.ptr C r x lane)
      (fun q d => heapBytes t.1.val r (C.shardSlot j x q lane + 4*d) 4) := by
  have bound (q : Nat) (hq : q < 8) :
      C.shardSlot j x q lane + 16 ≤ 3*C.size ∧ 16 ∣ C.shardSlot j x q lane :=
    H.contract.slot_in (p:=0) (row:=x/8*8+q) (by decide) (by omega) lane'
  refine locate (off:=fun q => C.shardSlot j x q lane) H hl hr ?_ bound
  intro q hq
  have := (hl.buffers_at (H.admits t.1) hr).bound
  have := (bound q hq).1
  rw [Turn.ptr,Turn.shard_eq H turn size hx hq lane',Nat.mod_mod,Nat.mod_eq_of_lt (by omega)]

theorem norm_located (H : History S C) (hl : Launch C t.1.val j r n S.launches[t.1])
    (hr : r < 8) (hx : x < 2048) (lane' : lane < 896) :
    Poll.Located (S.prog.env t) 1 (fun _ => C.buffer r r + C.sumSlot j x lane)
      (fun _ d => heapBytes t.1.val r (C.sumSlot j x lane + 4*d) 4) := by
  have bound : C.sumSlot j x lane + 16 ≤ 3*C.size ∧ 16 ∣ C.sumSlot j x lane :=
    H.contract.slot_in (p:=1) (by decide) hx lane'
  have := (hl.buffers_at (H.admits t.1) hr).bound
  exact locate (off:=fun _ => C.sumSlot j x lane) H hl hr
    (fun _ _ => Nat.mod_eq_of_lt (by omega)) (fun _ _ => bound)

end Lachesis.AllReduce.Push
