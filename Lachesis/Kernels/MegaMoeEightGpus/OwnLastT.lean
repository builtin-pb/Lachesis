import Kernels.MegaMoeEightGpus.OutCopy
import Kernels.MegaMoeEightGpus.OwnFull

/-! # The last copies' lines: tables, and the plan of their barriers

A warp uses its two slots by turns. Round `n` is phase `n / 2` of the barrier of slot `n % 2`: one arrival, one copy, and every lane's wait. The arrival and the copy are made ahead of the round, at 5892 and 5893 for a half row's first, else at 6047 and 6048. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Iv Exec.Ring

set_option maxRecDepth 100000

theorem last_heads : headOf 6361 = 6053 ∧ headOf 6060 = 6053 := by decide +kernel

theorem lastMb_at {i : Nat} : lastMb (8 + i / 2) (i % 2) = 229600 + 8 * i := by unfold lastMb; omega
theorem lastMb_is {w s i : Nat} (h : lastMb w s = 229600 + 8 * i) (hw : 8 ≤ w) (hs : s < 2) : w = 8 + i / 2 ∧ s = i % 2 := by unfold lastMb at h; omega

/-- Who adds to a barrier in a round: the line, its seat, how much it arrives, and how many bytes it announces or brings. -/
def lastSeats : List (Nat × Nat × Nat × Int) := [(5893, 0, 1, 7168), (6048, 0, 1, 7168), (5892, 1, 0, -7168), (6047, 1, 0, -7168)]
theorem lastSeat {p q a1 : Nat} {x : Int} (h : (p, q, a1, x) ∈ lastSeats) : (p = 5893 ∨ p = 6048) ∧ q = 0 ∧ a1 = 1 ∧ x = 7168 ∨ (p = 5892 ∨ p = 6047) ∧ q = 1 ∧ a1 = 0 ∧ x = -7168 := by
  simp only [lastSeats, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h; omega

variable {k : Job} {C : Calls}
/-- **The phases of barrier `i` of the last copies**, slot `i % 2` of warp `8 + i / 2`: each second round's arrival and copy, and the waits for them, line 6060. -/
noncomputable def lastP (W : World k C) (c i : Nat) : Rota Unit W.E where
  mode _ _ := .ring 1 [7168]
  arr _ m p a := ∃ (t : Thread k) (j a1 : Nat) (x : Int) (i0 : W.E), t.1.val = c ∧ wp t = 8 + i / 2 ∧ j < (W.runs t).length ∧ W.Past t j ∧ bringL W t j = 2 * m + i % 2 ∧ (W.pc t j, p, a1, x) ∈ lastSeats ∧ Adds W t j c (229600 + 8 * i) a1 x a i0
  wait _ m q := ∃ (t : Thread k) (j : Nat) (v : Val), t.1.val = c ∧ wp t = 8 + i / 2 ∧ j < (W.runs t).length ∧ W.pc t j = 6060 ∧ 2 * m + i % 2 = trnL W t j + 2 ∧ W.H.ev q = .own t (t, j) 1 (.acc ⟨mb k c (229600 + 8 * i), .read (.strong .acquire .cta) (.wait (.parity (m % 2 == 0))) v⟩)
end Lachesis.MegaMoeEightGpus
