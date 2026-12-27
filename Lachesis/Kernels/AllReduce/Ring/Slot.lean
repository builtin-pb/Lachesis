import Kernels.AllReduce.Ring.Layout

/-! # Sender identity, phase and dirty intervals of the payload words -/

namespace Lachesis.AllReduce
open Front

namespace Calls
variable (C : Calls) {j n : Nat}

theorem next_base (r : C.rows[j]? = some n) (p : Nat) :
    (C.prior (j+1)).clearBase p = ((C.turn+j)%3*2+p)*(C.size/2) := by
  rw [C.prior_succ r]
  change (((C.turn + (j+1))%3 + 2)%3 * 2 + p) * (C.size/2) = _
  rw [show ((C.turn + (j+1))%3 + 2)%3 = (C.turn+j)%3 by omega]

/-- An active word enters the corresponding dirty prefix. This step
does not need the lower or upper bound on the tensor's row count. -/
theorem slot_due (r : C.rows[j]? = some n) {p row lane w : Nat} (hp : p < 2)
    (hr : row < if p = 0 then (n+7)/8*8 else n) (hl : lane < 896) (hw : w < 4) :
    Due (C.prior (j+1)) (C.slot j p row lane + 4*w) := by
  let a := C.slot j p row lane + 4*w
  refine ⟨p,by rwa [C.prior_parts r],?_⟩
  change (C.prior (j+1)).clearBase p ≤ a ∧ a < (C.prior (j+1)).clearBase p + _
  rw [C.next_base r, C.prior_due r]
  unfold a slot
  omega

theorem shard_due (r : C.rows[j]? = some n) {row q lane w : Nat} (hr : row < n) (hq : q < 8)
    (hl : lane < 896) (hw : w < 4) :
    Due (C.prior (j+1)) (C.shardSlot j row q lane + 4*w) :=
  C.slot_due r (by decide) (by simp; omega) hl hw

theorem sum_due (r : C.rows[j]? = some n) {row lane w : Nat} (hr : row < n)
    (hl : lane < 896) (hw : w < 4) :
    Due (C.prior (j+1)) (C.sumSlot j row lane + 4*w) :=
  C.slot_due r (by decide) hr hl hw

end Calls

namespace Contract

variable {C : Calls} {S : Launches} {ds : List KDecoded} (hc : Contract C S ds)
    {j k row row' p p' q q' lane lane' w w' : Nat}
include hc

/-- Recover the half number by dividing the physical address by half a buffer. -/
theorem slot_half (j p : Nat) (hr : row < 2048) (hl : lane < 896) (hw : w < 4) :
    (C.slot j p row lane + 4*w) / (C.size/2) = (C.turn+j)%3*2+p := by
  have := hc.slot_fit hr hl
  have := hc.room.1
  rw [Calls.slot, Nat.add_assoc, Nat.add_assoc, Nat.add_comm,
    Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt (by omega), Nat.zero_add]

theorem slot_phase (j : Nat) (hp : p < 2) (hr : row < 2048) (hl : lane < 896) (hw : w < 4) :
    j%3 = C.phase (C.slot j p row lane + 4*w) := by
  have := hc.room.2.1
  have := hc.turns.1
  unfold Calls.phase
  have div (b : Nat) : b/C.size = b/(C.size/2)/2 := by
    rw [Nat.div_div_eq_div_mul, show C.size/2*2 = C.size by omega]
  rw [div, hc.slot_half j p hr hl hw]
  omega

theorem slot_unique
    (hp : p < 2) (hr : row < 2048) (hl : lane < 896) (hw : w < 4)
    (hp' : p' < 2) (hr' : row' < 2048) (hl' : lane' < 896) (hw' : w' < 4)
    (eq : C.slot j p row lane + 4*w = C.slot k p' row' lane' + 4*w') :
    p = p' ∧ row = row' ∧ lane = lane' ∧ w = w' := by
  have half := hc.slot_half j p hr hl hw
  rw [eq, hc.slot_half k p' hr' hl' hw'] at half
  unfold Calls.slot at eq
  rw [half] at eq
  omega

/-- Equal first-half addresses in a fixed memory come from the same
tensor row and the same sending rank, even in different calls. -/
theorem shard_unique
    (hr : row < 2048) (hq : q < 8) (hl : lane < 896) (hw : w < 4)
    (hr' : row' < 2048) (hq' : q' < 8) (hl' : lane' < 896) (hw' : w' < 4)
    (owner : row%8 = row'%8)
    (eq : C.shardSlot j row q lane + 4*w = C.shardSlot k row' q' lane' + 4*w') :
    q = q' ∧ row = row' ∧ lane = lane' ∧ w = w' := by
  obtain ⟨-,rows,lanes,words⟩ := hc.slot_unique
    (by decide) (by omega) hl hw (by decide) (by omega) hl' hw' eq
  omega

end Contract
end Lachesis.AllReduce
