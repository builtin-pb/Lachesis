import Kernels.TopkMask.RadixRing

/-! # The meeting count in registers

Row i spans labels 5i through 5i+4, with just the first present on the
copy path. The rank of a label among the actual meetings is the value
tested by the leaders, divided by three and counted from zero. -/

namespace Lachesis.TopkMask.Radix
set_option Elab.async false

variable (ordinary : Nat → Bool)

/-- Register r400 on entry to row i, initially zero at K102. -/
def meetingsBefore : Nat → Nat
  | 0 => 0
  | i + 1 => meetingsBefore i + if ordinary i then 5 else 1

theorem meetings_le (i : Nat) : meetingsBefore ordinary i ≤ 5*i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih =>
    rw [meetingsBefore]
    split <;> omega

/-- Empty labels of a copy row are mapped to the same meeting. -/
def meeting (j : Nat) :=
  meetingsBefore ordinary (j/5) + if ordinary (j/5) then j%5 else 0

theorem meeting_mono : Monotone (meeting ordinary) := by
  refine monotone_nat_of_le_succ fun j => ?_
  unfold meeting
  by_cases step : (j+1)/5 = j/5
  · rw [step]
    split <;> omega
  · rw [show (j+1)/5 = j/5 + 1 by omega, meetingsBefore]
    split_ifs <;> omega

theorem first_meeting (i : Nat) : meeting ordinary (5*i) = meetingsBefore ordinary i := by
  unfold meeting
  rw [show 5*i / 5 = i by omega, show 5*i % 5 = 0 by omega]
  simp

end Lachesis.TopkMask.Radix

#print axioms Lachesis.TopkMask.Radix.meeting_mono
