import Kernels.MoeDispatch.Send.Locate

/-! # A nonnull pointer designates one complete row

The ticket guard, even before identifying its counter value, suffices
to bound every vector in the row. All offsets are relative to the
destination's workspace, including the source-rank stride. -/

namespace Lachesis.Dispatch.Send
open Front

def offset (C : Calls) (j r d y : Nat) :=
  At.array C.capacity (C.slots j) d + (r*C.slots j+y)*width d

variable {S : Launches} {C : Calls} {H : History S C} {t : S.Thread}
    {j r q y d v : Nat}

theorem within (hr : r < 8) (hd : d < 4) (hy : y < C.slots j) :
    offset C j r d y + width d ≤ At.array C.capacity (C.slots j) (d+1) := by
  have h := Nat.mul_le_mul_right (C.slots j) (show r+1 ≤ 8 from hr)
  rw [Nat.succ_mul] at h
  have := Nat.mul_le_mul_right (width d) (show r*C.slots j+y+1 ≤ 8*C.slots j by omega)
  rw [Nat.succ_mul] at this
  rw [← At.array_end hd,offset]
  omega

theorem aligned (C : Calls) (j r d y : Nat) (hd : d < 4) : 16 ∣ offset C j r d y :=
  (At.array_aligned ..).add (dvd_mul_of_dvd_right (dvd_trans (by decide : 16 ∣ 32) (width_block hd)) _)

theorem scatter (H : History S C) (t : S.Thread) (hj : t.1.val/48=j) (hr : t.1.val%8=r)
    (hq : q < 8) (hd : d < 4) (hy : y%2^32 < C.slots j) (hv : v+16 ≤ width d) (hal : v%16=0)
    (x : VectorRead) :
    vectorStore (S.prog.env t) ((destCell C j r q y d+v)%2^64) (quad x) =
      writeVec (heapVec t.1.val q (offset C j r d (y%2^32)+v) 4 4) .weak 4 (quad x) := by
  have g := H.buffers_at t.1 hq
  rw [hr] at g
  have bound := (cellBounds H t.1 hj hr hq hd hy).2
  have m := (H.contract.valid.step _ (hj ▸ H.contract.bound t.1 : j < C.count)).2.1
  have ht := within (C:=C) (j:=j) (show r < 8 by omega) hd hy
  rw [← At.array_end hd] at ht
  have al : (C.buffer r q+(offset C j r d (y%2^32)+v)) % (4*4) = 0 :=
    Nat.mod_eq_zero_of_dvd ((dvd_trans (by decide : 4*4 ∣ 128)
      (H.contract.valid.buffer_aligned (by omega : r < 8) q)).add
      ((aligned C j r d (y%2^32) hd).add (Nat.dvd_of_mod_eq_zero hal)))
  have mem := H.elems_heap t (.inl rfl) g (k:=4) (u:=4) (by decide) al
    (by have := At.array_size m hd; omega)
  have target : destCell C j r q y d = C.buffer r q + offset C j r d (y%2^32) := by
    rw [destCell,ite_eq_left hy,offset,Nat.add_assoc]
  rw [Nat.mod_eq_of_lt (show destCell C j r q y d + v < 2^64 by omega),target,Nat.add_assoc]
  unfold vectorStore
  rw [show (quad x).length = 4 from rfl,mem]

end Lachesis.Dispatch.Send
#print axioms Lachesis.Dispatch.Send.scatter
