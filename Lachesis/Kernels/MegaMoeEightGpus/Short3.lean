import Kernels.MegaMoeEightGpus.Short2
import Kernels.MegaMoeEightGpus.Pull3
import Kernels.MegaMoeEightGpus.Late
import Kernels.MegaMoeEightGpus.Pull2

/-! # The pull's loops, and the combine's -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem step_loops : loopOk 548 547 569 106145 1 [(549, 570)] = true ∧ loopOk 544 543 781 105889 592 [(545, 782), (6487, 6492)] = true := by decide +kernel
theorem scan_test : passOk 569 551 409 570 (.binary (.setp .gt 32 false) (.binary (.add 32) (.var 106145) (.lit 1)) (.lit 47)) = true := by decide +kernel

theorem level_ok : domOk 595 [(596, 605), (6487, 6492)] = true ∧ predT 595 = [594, 6491] ∧ (cutOf 595).isSome ∧ headOfVar 107168 = some 595 ∧ (107168, some (Term.binary (.add 32) (.var 4908) (.var 107168))) ∈ edge 6491 595 := by decide +kernel
/-- What is left without the copy just taken: the seventh first, else the lowest. -/
def dropT : Term := .binary (.xor 32) (.binary (.shl 32) (.lit 1) (.ternary .selp (.unary (.bfind 32 false true) (.unary (.brev 32) (.var 165394))) (.lit 6) (.binary (.setp .lt 32 false) (.var 165394) (.lit 64)))) (.var 165394)
theorem drop_less : ∀ m < 128, m ≠ 0 → (dropT.eval fun _ => m) < m := by decide +kernel
theorem copy_ok : domOk 6016 [(6017, 6367)] = true ∧ predT 6016 = [6015, 6366] ∧ (cutOf 6016).isSome ∧ headOfVar 165394 = some 6016 ∧ (165394, some (Term.unary .mov (.var 165792))) ∈ edge 6366 6016 ∧ domOk 6053 [(6054, 6367)] = true ∧ headOfVar 165792 = some 6053 ∧ predT 6053 = [6019, 6052] ∧
    (165792, some dropT) ∈ edge 6052 6053 ∧ line 6365 = (some (5384, true), .bra 6367) ∧ look (bankAt 6365) 5384 = some (.binary (.setp .eq 32 false) (.var 165394) (.lit 0)) := by decide +kernel
theorem copy_skip : line 6019 = (some (5355, true), .bra 6053) ∧ look (bankAt 6019) 5355 = some (.binary (.setp .eq 32 false) (.var 165394) (.lit 0)) := by decide +kernel
theorem scan_num {a : Nat} (h : (if 47 % 2 ^ 32 < (a + 1) % 2 ^ 32 % 2 ^ 32 then 1 else 0) = 0) : (a + 1) % 2 ^ 32 < ((a + 1) % 2 ^ 32 + 1) % 2 ^ 32 := by
  have : ¬47 % 2 ^ 32 < (a + 1) % 2 ^ 32 % 2 ^ 32 := fun hc => by rw [ite_eq_left hc] at h; cases h
  omega

namespace World
/-- The scan over the 48 experts. -/
theorem scans (t : Thread k) : cnt (W.st t) 548 (W.runs t).length ≤ 2 ^ 32 * cnt (W.st t) 547 (W.runs t).length := by
  refine loop_by step_loops.1 (fun x => (x + 1) % 2 ^ 32) (fun x => Nat.mod_lt _ (by decide)) fun i hi h1 h2 => ?_
  have h := pass_ok scan_test hi.le h1
  simp only [Term.eval, op_gt, op_add] at h
  exact scan_num h

variable (P : ∀ t i, W.Past t i)
include P

/-- The turns of the pull: every 592nd of 98,304 rows at most. -/
theorem pulls (S : Sums W) (t : Thread k) : cnt (W.st t) 544 (W.runs t).length ≤ 2 ^ 32 * cnt (W.st t) 543 (W.runs t).length := by
  refine next_turn step_loops.2 (fun i => W.ρ t i 105889 % 2 ^ 32) (fun i => Nat.mod_lt _ (by decide)) fun {i j} b1 b2 b3 b4 b5 b6 e1 e2 => ?_
  have b3 : W.pc t j = 544 := b3
  have h5 := ((scan_ok S (i := j) (by omega) (by rw [b3]; decide) (by rw [b3]; decide) (P t j)).come (by rw [b3]; simp)).num
  change _ < W.ρ t (i + 1) 105889 % 2 ^ 32
  rw [e2]; omega

/-- The levels of a warp's search: each has a height of its own. -/
theorem levels (S : Sums W) (R : CountsRead W) (t : Thread k) : cnt (W.st t) 595 (W.runs t).length ≤ 2 ^ 32 * cnt (W.st t) 594 (W.runs t).length := by
  obtain ⟨a1, a2, a3, a4, a5⟩ := level_ok
  have T := W.way t
  refine T.turns a1 a2 ⟨a3, by decide, by decide, by decide, by decide⟩ (fun i => W.ρ t i 107168 % 2 ^ 32) (fun i _ _ => Nat.mod_lt _ (by decide)) (fun {i j} b1 b2 b3 b4 b5 b6 => ?_) le_rfl
  have hi : i < (W.runs t).length := by omega
  have e1 : W.ρ t i 107168 = W.ρ t j 107168 := T.same a4 (by decide) b1 (by omega) fun m m1 m2 m3 => by have := b6 m m1 m2; rw [m3] at this; revert this; decide
  have e2 : W.ρ t (i + 1) 107168 = _ := edge_far W hi b4 b5 rfl a5 (by decide)
  obtain ⟨h1, h2⟩ := level_up S R hi (P t i) b4
  simp only [Term.eval, op_add] at e2
  change W.ρ t j 107168 % 2 ^ 32 < W.ρ t (i + 1) 107168 % 2 ^ 32
  have e3 : W.ρ t i (ans 601 0) = W.ρ t i 4908 := rfl
  rw [e3] at h1 h2
  rw [← e1, e2]; omega

/-- The copies of a row that are left: one fewer each turn. -/
theorem copies_turn (t : Thread k) : cnt (W.st t) 6016 (W.runs t).length ≤ 128 * cnt (W.st t) 6015 (W.runs t).length := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10⟩ := copy_ok
  have T := W.way t
  refine T.turns a1 a2 ⟨a3, by decide, by decide, by decide, by decide⟩ (fun i => 127 - W.ρ t i 165394) (fun i _ _ => by omega) (fun {i j} b1 b2 b3 b4 b5 b6 => ?_) le_rfl
  have hi : i < (W.runs t).length := by omega
  have b3 : W.pc t j = 6016 := b3
  have b4 : W.pc t i = 6366 := b4
  have keep : ∀ m, j ≤ m → m ≤ i → W.ρ t m 165394 = W.ρ t j 165394 := fun m m1 m2 => T.same a4 (by decide) m1 (by omega) fun q q1 q2 q3 => by have := b6 q q1 (by omega); rw [q3] at this; revert this; decide
  have e2 : W.ρ t (i + 1) 165394 = W.ρ t i 165792 := edge_far W hi b4 b5 rfl a5 (by decide)
  have hne : W.ρ t i 165394 ≠ 0 := fun h0 => by
    have h := T.passed1 (i := i) (p := 6366) (q := 6365) hi.le b4 (by decide) (by decide +kernel) (by decide) a10.1 a10.2 (by decide)
    simp only [Term.eval, op_eq, h0] at h; cases h
  obtain ⟨m, m1, m2, m3⟩ := T.since_dom a6 hi.le (show within _ (W.pc t i) = true by rw [b4]; decide) (by rw [show (W.st t i).pc = 6366 from b4]; decide)
  have m2 : W.pc t m = 6053 := m2
  have hjm : j < m := by
    rcases Nat.lt_trichotomy m j with h | h | h
    · have h7 : within [(6054, 6367)] (W.pc t j) = true := m3 j h b1
      rw [b3] at h7; exact absurd h7 (by decide)
    · rw [h, b3] at m2; cases m2
    · exact h
  obtain ⟨m, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  have hm : m < (W.runs t).length := by omega
  have e3 : W.ρ t i 165792 = W.ρ t (m + 1) 165792 := T.same a7 (by decide) m1.le hi.le fun q q1 q2 q3 => by have := m3 q q1 q2; rw [q3] at this; revert this; decide
  have hpr := came_from W hm m2 (by decide) (by decide) (by decide +kernel)
  rw [a8] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  have h64 := mask_le (t := t) (i := j) (by omega) (P t j) (by rw [b3]; decide)
  have h128 : W.ρ t j 165394 < 128 := by omega
  have k0 := keep m (by omega) (by omega)
  have ki := keep i b1 le_rfl
  change 127 - W.ρ t j 165394 < 127 - W.ρ t (i + 1) 165394
  rcases hpr with h | h
  · exfalso
    have hb := (took_br hm h copy_skip.1 copy_skip.2).1 (by rw [m2]; decide)
    simp only [Term.eval, op_eq] at hb
    rw [k0, ← ki] at hb
    refine hb (ite_eq_right ?_)
    rw [ki]
    rw [ki] at hne
    omega
  · have e4 := edge_far W hm h m2 rfl a9 (by decide)
    have e4 : W.ρ t (m + 1) 165792 = dropT.eval (W.ρ t m) := e4
    rw [e2, e3, e4]
    have e5 : dropT.eval (W.ρ t m) = dropT.eval fun _ => W.ρ t m 165394 := one_eval (v := 165394) rfl
    rw [e5, k0]
    rw [ki] at hne
    have := drop_less _ h128 hne
    omega
end World
end Lachesis.MegaMoeEightGpus
