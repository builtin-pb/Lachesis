import Kernels.MoeDispatch.Send.Maps

/-! # Dispatch rank and ticket arithmetic

The all-ones sentinel is a negative rank in the table-address calculation.
The unsigned ticket test disables the loads from that address. Even for
an as-yet-unjustified atomic reply, a ticket passing the test is below
the launch stride. -/

namespace Lachesis.Dispatch.Send
open Front Lachesis.Flow

def extends32 (y : Nat) := ofInt 64 (toInt 32 y)
def signedRank (q : Nat) := ofInt 64 (toInt 32 q * 32)

def tableBase (q : Nat) := if q = invalid then 524256 else 524288+32*q

def rowIndex (r m y : Nat) := (r*m+extends32 y)%2^64

def destCell (C : Calls) (j r q y p : Nat) :=
  if y%2^32 < C.slots j then
    C.buffer r q + At.array C.capacity (C.slots j) p + (r*C.slots j+y%2^32)*width p
  else 0

def pairOK (q y : Nat) : Prop := q < 8 ∨ (q = invalid ∧ y = invalid)

theorem reserved_ok (x u prior : Nat) (a : VectorRead) :
    pairOK (destination x u prior) (slot x u prior a) := by
  unfold pairOK destination slot
  split
  next h => exact .inl (rank_lt h.1)
  exact .inr ⟨rfl,rfl⟩

theorem base_eq {q : Nat} (hq : q < 8) : tableBase q = 524288+32*q :=
  ite_eq_right (by unfold invalid; omega)

theorem base_lt {q y : Nat} (ok : pairOK q y) : tableBase q ≤ 524512 := by
  rcases ok with h|⟨rfl,_⟩
  · rw [base_eq h]; omega
  · decide

theorem base_add {q y : Nat} (ok : pairOK q y) :
    AluOp.apply (.add 64) [524288,signedRank q] = tableBase q := by
  rcases ok with h|⟨rfl,_⟩
  · rw [base_eq h,a_add,signedRank,positive32 (by omega),show (q : Int) * 32 = ↑(q * 32 : Nat) by omega,
      ofInt_nat (by omega),Nat.mod_eq_of_lt (by omega),Nat.mul_comm q]
  · decide

theorem extend_small {y : Nat} (hy : y%2^32 < 2^31) : extends32 y = y%2^32 := by
  have h : toInt 32 y = ↑(y%2^32 : Nat) := by unfold toInt; split <;> omega
  rw [extends32,h,ofInt_nat (by omega)]

theorem row_eq {r m y : Nat} (hr : r < 8) (hm : m ≤ 16384) (hy : y%2^32 < m) :
    rowIndex r m y = r*m+y%2^32 := by
  have := Nat.mul_le_mul hr.le hm
  rw [rowIndex,extend_small (by omega),Nat.mod_eq_of_lt (by omega)]

theorem ticket_ok {m q y : Nat} (h : pairOK q y) (hm : m ≤ 16384) (hy : y%2^32 < m) : q < 8 := by
  rcases h with h|⟨rfl,rfl⟩
  · exact h
  · unfold invalid at hy; omega

theorem cellBounds {S : Launches} {C : Calls} (H : History S C) (κ : Fin S.launches.length)
    {j r q y p : Nat} (hj : κ.val/48 = j) (hr : κ.val%8 = r)
    (hq : q < 8) (hp : p < 4) (hy : y%2^32 < C.slots j) :
    0 < destCell C j r q y p ∧ destCell C j r q y p + width p < 2^64 := by
  have g := (H.buffers_at κ hq).bound
  rw [hr] at g
  have hm := (H.contract.valid.step j (hj ▸ H.contract.bound κ)).2.1
  have he := At.array_size hm hp
  have ha := At.payload_le C.capacity (C.slots j) p
  have hb := At.indices_le C.capacity
  have hc := At.control_le C.capacity
  have ri := Nat.mul_le_mul_right (C.slots j) (show r+1 ≤ 8 by omega)
  rw [Nat.succ_mul] at ri
  have row := Nat.mul_le_mul_right (width p)
    (show r*C.slots j+y%2^32+1 ≤ 8*C.slots j by omega)
  rw [Nat.succ_mul] at row
  rw [destCell,ite_eq_left hy]
  omega

end Lachesis.Dispatch.Send
