import Kernels.MegaMoe.Short2
import Kernels.MegaMoe.Places3
import Kernels.MegaMoe.Pull3
import Kernels.MegaMoe.PlainT
import Kernels.MegaMoe.Plain

/-! # The pull's loops, and those that go round once -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

/-- The shape of a loop that goes round once: its head, the line before it, the line that would lead back, its lines. -/
def loneOk (H F G : Nat) (D : List (Nat × Nat)) : Bool := domOk H D && decide (predT H = [F, G]) && (cutOf H).isSome && !within D H && within D G && Nat.blt H len && Nat.blt 0 H
theorem lone_loops : loneOk 258 257 277 [(259, 278)] = true ∧ loneOk 313 312 339 [(314, 340)] = true ∧ loneOk 634 633 5928 [(635, 678), (5924, 5929)] = true ∧ loneOk 5582 5581 5805 [(5583, 5806)] = true := by decide +kernel
theorem step_loops : loopOk 399 398 415 105376 1 [(400, 416)] = true ∧ loopOk 5454 5453 5871 160416 1184 [(5455, 5872)] = true := by decide +kernel
theorem lone_tests : backOk 277 195 258 (.binary (.setp .lt 32 false) (.binary (.add 32) (.var 103072) (.lit 18944)) (.var 2084)) = true ∧ backOk 339 242 313 (.binary (.setp .lt 32 false) (.binary (.add 32) (.var 104096) (.lit 18944)) (.var 2084)) = true ∧
    passOk 415 402 297 416 (.binary (.setp .gt 32 false) (.binary (.add 32) (.var 105376) (.lit 1)) (.lit 15)) = true ∧ passOk 5805 5804 5081 5806 (.var 162720) = true ∧
    domOk 5620 [(5621, 5806)] = true ∧ (162720, some (Term.lit 1)) ∈ edge 5586 5620 := by decide +kernel

theorem no_second {a b : Nat} (ha : a ≤ 18912) (hb : b ≤ 17280) (h : (if (a + 18944) % 2 ^ 32 % 2 ^ 32 < b % 2 ^ 32 then 1 else 0) ≠ 0) : False := by
  rw [ite_eq_right (by omega)] at h; exact h rfl

namespace World
theorem goes_once {H F G : Nat} {D : List (Nat × Nat)} (ok : loneOk H F G D = true) {t : Thread k} (never : ∀ i < (W.runs t).length, W.pc t i = G → W.pc t (i + 1) ≠ H) : cnt (W.st t) H (W.runs t).length ≤ cnt (W.st t) F (W.runs t).length := by
  unfold loneOk at ok
  simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq, blt_dec] at ok
  obtain ⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩ := ok
  have := (W.way t).turns h1 h2 ⟨h3, h4, h5, h6, h7⟩ (B := 1) (fun _ => 0) (fun _ _ _ => Nat.one_pos) (fun {i j} b1 b2 b3 b4 b5 b6 => (never i (by omega) b4 b5).elim) le_rfl
  omega

variable (P : ∀ t i, W.Past t i)
include P

theorem once_loops (TN : Totals W N) (t : Thread k) : ∀ x ∈ [(258, 257), (313, 312), (634, 633), (5582, 5581)], cnt (W.st t) x.1 (W.runs t).length ≤ cnt (W.st t) x.2 (W.runs t).length := by
  obtain ⟨a1, a2, a3, a4⟩ := lone_loops
  obtain ⟨c1, c2, -, c4, c5, c6⟩ := lone_tests
  have rg : ∀ {i v hi s}, i ≤ (W.runs t).length → (v, (⟨0, 0, hi, s, 0⟩ : Iv)) ∈ plainR ++ plainG → W.ρ t i v ≤ hi := fun {i v hi s} hi' hx => by
    obtain ⟨z, e, -, g, -⟩ := (wide plainF_ok plainR_ok plainG_ok hi' (P t i) (plain_given W i hi' (P t i))).1 _ hx
    have e : W.ρ t i v = 0 + z := e
    have g : z ≤ hi := g
    omega
  intro x hx
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  · refine goes_once a1 fun i hi h1 h2 => ?_
    have := back_ok c1 hi h1 h2
    simp only [Term.eval, op_lt, op_add] at this
    exact no_second (rg hi.le (s := 32) (List.mem_append_left _ (by simp [plainR]))) (rg hi.le (s := 1) (List.mem_append_right _ (by simp [plainG]))) this
  · refine goes_once a2 fun i hi h1 h2 => ?_
    have := back_ok c2 hi h1 h2
    simp only [Term.eval, op_lt, op_add] at this
    exact no_second (rg hi.le (s := 32) (List.mem_append_left _ (by simp [plainR]))) (rg hi.le (s := 1) (List.mem_append_right _ (by simp [plainG]))) this
  · refine goes_once a3 fun i hi h1 h2 => ?_
    have := (places TN _ t i le_rfl hi (P t i) (.inr (by rw [h1]; decide))).1
    omega
  · refine goes_once a4 fun i hi h1 h2 => ?_
    have T := W.way t
    have h3 : W.ρ t i 162720 = 0 := pass_ok c4 hi.le h1
    obtain ⟨j, j1, j2, j3⟩ := T.since_dom c5 hi.le (show within _ (W.pc t i) = true by rw [h1]; decide) (T.pc_lt hi)
    have j2 : W.pc t j = 5620 := j2
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := by
      cases j with
      | zero => exact absurd (T.pc0.symm.trans j2) (by decide)
      | succ m => exact ⟨m, rfl⟩
    have hm : m < (W.runs t).length := by omega
    have hpr := came_from W hm j2 (by decide) (by decide +kernel)
    rw [late_heads.2.2.2.2.1] at hpr
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases hpr with h | h
    · have e1 : W.ρ t (m + 1) 162720 = 1 := edge_far W hm h j2 rfl c6 rfl
      have e2 : W.ρ t i 162720 = W.ρ t (m + 1) 162720 := T.same (H := 5620) (by decide +kernel) (by decide) j1.le hi.le fun q q1 q2 q3 => by
        have := j3 q q1 q2; rw [q3] at this; revert this; decide
      omega
    · exact (late_done m hm.le (P t m)).2.2 (by rw [h]; decide)

theorem scans (t : Thread k) : cnt (W.st t) 399 (W.runs t).length ≤ 2 ^ 32 * cnt (W.st t) 398 (W.runs t).length := by
  refine next_turn step_loops.1 (fun i => (W.ρ t i 105376 + 1) % 2 ^ 32) (fun i => Nat.mod_lt _ (by decide)) fun {i j} b1 b2 b3 b4 b5 b6 e1 e2 => ?_
  have h := pass_ok lone_tests.2.2.1 b2.le b4
  simp only [Term.eval, op_gt, op_add, e1] at h
  change _ < (W.ρ t (i + 1) 105376 + 1) % 2 ^ 32
  rw [e2]
  have : ¬15 < (W.ρ t j 105376 + 1) % 2 ^ 32 := fun hc => by rw [ite_eq_left (by omega)] at h; cases h
  omega
theorem out_turns (t : Thread k) : cnt (W.st t) 5454 (W.runs t).length ≤ 2 ^ 32 * cnt (W.st t) 5453 (W.runs t).length := by
  refine next_turn step_loops.2 (fun i => W.ρ t i 160416 % 2 ^ 32) (fun i => Nat.mod_lt _ (by decide)) fun {i j} b1 b2 b3 b4 b5 b6 e1 e2 => ?_
  have h := head5454 (i := j) (by omega) (P t j) b3
  have h' := (out_room W).2.2.2
  change _ < W.ρ t (i + 1) 160416 % 2 ^ 32
  rw [e2]; omega
theorem pulls (TN : Lanes W N) (t : Thread k) : cnt (W.st t) 395 (W.runs t).length ≤ 34 := by
  cases hn : cnt (W.st t) 395 (W.runs t).length with
  | zero => exact Nat.zero_le _
  | succ n =>
    obtain ⟨j, h1, h2, h3, -⟩ := (W.way t).last_visit hn
    have h4 : cnt (W.st t) 395 (j + 1) = n + 1 := by simp only [cnt]; rw [ite_eq_left h2, h3]
    obtain ⟨h5, -, h6⟩ := (turns TN j h1 (P t j)).p (by omega)
    rw [h4] at h5; omega
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.once_loops
#print axioms Lachesis.MegaMoe.World.pulls
