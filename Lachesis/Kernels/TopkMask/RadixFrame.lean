import Kernels.TopkMask.LanePivot
import Kernels.TopkMask.RadixCopy

/-! # Registers live across histogram phases

The scan consumes the slot address and the leader flag. The next
digit carries only the two counters and the row's original bank. -/

namespace Lachesis.TopkMask.Radix
open Front Flow

variable {S : Launches} (t : S.Thread) (state i phase r d p rank : Nat)

def carry : Regs := (305,phase+d)::(304,d)::Lane.work t state i phase r

def frame : Regs :=
  (316,(4*i+d)%3)::(312,rank)::(311,p)::(310,24-8*d)::(309,8*d)::(308,4*i+d)::
    (306,ind (255 < t.2.2.val))::carry t state i phase r d

def addressed : Regs :=
  (362, groupBase t state + Scan.offset t ((4*i+d)%3))::frame t state i phase r d p rank

def flagged : Regs :=
  (374, ind (t.2.2.val ≠ 0))::addressed t state i phase r d p rank

theorem carry_live : Keeps (carry t state i phase r d) (carry t state i phase r d) := by
  exact ⟨rfl, rfl, Lane.Count.restore (bound := 173) 2 rfl rfl
    (Lane.live_work t state i phase r)⟩

theorem frame_live : Keeps (frame t state i phase r d p rank) (frame t state i phase r d p rank) := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, Lane.Count.restore (bound := 306) 7 rfl rfl
    (carry_live t state i phase r d)⟩

theorem addressed_live : Keeps (addressed t state i phase r d p rank)
    (addressed t state i phase r d p rank) := by
  exact ⟨rfl, Lane.Count.restore (bound := 317) 1 rfl rfl
    (frame_live t state i phase r d p rank)⟩

theorem flagged_live : Keeps (flagged t state i phase r d p rank)
    (flagged t state i phase r d p rank) := by
  exact ⟨rfl, Lane.Count.restore (bound := 363) 1 rfl rfl
    (addressed_live t state i phase r d p rank)⟩

private theorem low {b : Regs} {x v : Nat} (hl : b.all (fun z => Nat.blt z.1 381))
    (hv : b.lookup x = some v) : x < 381 := by
  induction b with
  | nil => cases hv
  | cons z b ih =>
    rw [List.lookup_cons] at hv
    rw [List.all_cons, Bool.and_eq_true, Nat.blt_eq] at hl
    split at hv
    · rename_i hz
      rw [beq_iff_eq.mp hz]
      exact hl.1
    · exact ih hl.2 hv

theorem scan_inputs : Scan.Inputs t (flagged t state i phase r d p rank) :=
  ⟨rfl, rfl, rfl, fun _ _ hv => low rfl hv⟩

end Lachesis.TopkMask.Radix
