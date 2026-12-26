import Kernels.MegaMoe.Told11

/-! # The experts' rows, as lanes wait for them

In each block 128 lanes count each its own row, by experts; a block's count is told to the device's word by one atomic add, with 2^32 for the block itself. So who reads 147 blocks there is the last, and stores the total. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

namespace World
/-- Lanes that wait for a total before their block's first barrier, and the scheduler's, read the host's count. -/
theorem told_lanes (W : World k d C) : Lanes W (rowsOf C (rows k)) := by
  obtain ⟨-, b1, b2, b3, b4, r1, r2⟩ := total_waits
  have low : ∀ (n : Nat), (n + 4294967296) % 2 ^ 32 = n % 2 ^ 32 := fun n => by omega
  refine ⟨fun t i hi hp hpc => ?_, fun t i hi hp hpc => ?_, rows_small W.set⟩
  · have hc := (W.way t).passed1 (i := i) (p := 1199) (q := 1195) (r := 884) (u := 1201) hi.le hpc (by decide) b3 (by decide) b1 b2 (by decide)
    simp only [Term.eval, op_gt, op_mov, ln_num hi.le] at hc
    have hln : ln t < 16 := by by_contra h; have := ln_lt t; rw [ite_eq_left (by omega)] at hc; cases hc
    have hrole := role hi (hp.mono (Nat.le_succ i)) (by omega)
    rw [hpc, r1] at hrole
    have hw : wp t = 7 := by
      have key : ∀ j < 32, Nat.testBit 16384 j = true → j = 14 := by decide
      have := key (2 * wp t + rk t) (by have := W.wp_lt t; have := rk_lt t; omega) hrole
      have := rk_lt t; omega
    rw [ans_is W hi (by decide) (by rw [hpc]; decide), hpc, (total_waits.1 _ (.tail _ (.head _))).1]
    change ((W.st t (i + 1)).regs 889).getD 0 % 2 ^ 32 = _
    rw [total_waited (.tail _ (.head _)) hi hp hpc (fore_seven hi hw hpc) hln, Option.getD_some, low]
    exact Nat.mod_eq_of_lt ((rows_le W).trans_lt (by decide))
  · obtain ⟨⟨b5, b6⟩, -⟩ := pull_tests
    have hc := (W.way t).passed1 (i := i) (p := 346) (q := 342) (r := 243) (u := 348) hi.le hpc (by decide) b4 (by decide) b5 b6 (by decide)
    simp only [Term.eval, op_gt, op_mov, ln_num hi.le] at hc
    have hln : ln t < 16 := by by_contra h; have := ln_lt t; rw [ite_eq_left (by omega)] at hc; cases hc
    have hrole := role hi (hp.mono (Nat.le_succ i)) (by omega)
    rw [hpc, r2] at hrole
    have hw : wp t < 4 := by
      have key : ∀ j < 32, Nat.testBit 255 j = true → j < 8 := by decide
      have := key (2 * wp t + rk t) (by have := W.wp_lt t; have := rk_lt t; omega) hrole
      omega
    rw [ans_is W hi (by decide) (by rw [hpc]; decide), hpc, (total_waits.1 _ (.head _)).1]
    change ((W.st t (i + 1)).regs 248).getD 0 % 2 ^ 32 = _
    rw [total_waited (.head _) hi hp hpc (fore_low hi hw (by omega)) hln, Option.getD_some, low]
    exact Nat.mod_eq_of_lt ((rows_le W).trans_lt (by decide))
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.told_lanes
