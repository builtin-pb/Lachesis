import Kernels.MegaMoeEightGpus.OwedT
import Kernels.MegaMoeEightGpus.SlicesE
import Kernels.MegaMoeEightGpus.Epi2
import Kernels.MegaMoeEightGpus.OwnTold
import Kernels.MegaMoeEightGpus.TaskLow

/-! # The task of a lane at the first epilogue, and which tensors it stores to -/

namespace Lachesis.MegaMoeEightGpus.Epi
open Lachesis.MegaMoeEightGpus Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t : Thread k}

theorem ways3488 : line 3484 = (some (2776, true), .bra 3488) ∧ look (bankAt 3484) 2776 = some (.binary (.setp .gt 32 false) (.var 27604) (.lit 2)) ∧ headOf 3487 ≤ 3484 := by decide +kernel

/-- **The first products of kind 3 go to the shared expert's tensors, those of kind 1 to the experts'.** -/
theorem base_kind {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : 3489 ≤ W.pc t i ∧ W.pc t i < 5189) :
    2 < W.ρ t i 27604 % 2 ^ 32 ∧ W.ρ t i 144800 = 378477312 ∧ W.ρ t i 144801 = 138240 ∧ W.ρ t i 144802 = 4718592 ∨ W.ρ t i 27604 % 2 ^ 32 ≤ 2 ∧ W.ρ t i 144800 = 1870732032 ∧ W.ρ t i 144801 = 983040 ∧ W.ρ t i 144802 = 2359296 := by
  have T := W.way t
  obtain ⟨dom, p, a1, -, -, b1, -, -, own, d1, -, -⟩ := joins3488'
  obtain ⟨c1, c2, c3⟩ := ways3488
  have wi : ∀ p, within [(3489, 5189), (6492, 6497)] p = true ↔ (3489 ≤ p ∧ p < 5189) ∨ (6492 ≤ p ∧ p < 6497) := fun p => by
    simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]
  obtain ⟨j, hj, hK, hs⟩ := T.since_dom dom hi ((wi _).2 (.inl h)) (by change W.pc t i < tlen; unfold tlen; omega)
  have hK : W.pc t j = 3488 := hK
  have keepv : W.ρ t i 144800 = W.ρ t j 144800 := T.hold (H := 3488) (fun q hq ho => by
      have := List.all_eq_true.1 (List.all_eq_true.1 own _ (.head _)) q (List.mem_range.2 hq); rw [ho] at this; simpa using this)
    (by decide) hj.le hi fun m h1 h2 h3 => by have := (wi _).1 (hs m h1 h2); omega
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := by
    cases j with
    | zero =>
      have h1 : W.pc t 0 = (env k t).entry := T.pc0
      rcases (W.set.text t).cases with ⟨-, h2⟩ | ⟨-, h2⟩ <;> omega
    | succ m => exact ⟨m, rfl⟩
  have hml : m < (W.runs t).length := by omega
  have hpr := (T.came (i := m) hml (by rw [show (W.st t (m + 1)).pc = 3488 from hK]; decide) (by rw [show (W.st t (m + 1)).pc = 3488 from hK]; decide)).2
  rw [show (W.st t (m + 1)).pc = 3488 from hK] at hpr
  replace hpr : W.pc t m ∈ predT 3488 := hpr
  rw [p] at hpr
  -- the kind stays
  have kd : W.ρ t i 27604 = W.ρ t m 27604 := T.hold_ans (K := 3438) (k := 0) (by decide) (by decide) (by omega) hi fun q h1 h2 h3 => by
    have h3 : W.pc t q = 3438 := h3
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
    rcases Nat.lt_or_ge q (m + 2) with h4 | h4
    · have : q = m ∨ q = m + 1 := by omega
      rcases this with rfl | rfl <;> omega
    · have := (wi _).1 (hs q (by omega) h2.le); change _ ∨ _ at this; change 3489 ≤ W.pc t q ∧ _ ∨ 6492 ≤ W.pc t q ∧ _ at this; omega
  rw [kd]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with h1 | h1
  · left
    have e : W.ρ t (m + 1) 144800 = 378477312 := edge_far W hml h1 hK rfl a1 rfl
    have hc := (took_br hml h1 c1 c2).1 (by rw [hK]; decide)
    simp only [Term.eval, op_gt] at hc
    refine ⟨by (by_contra h2; rw [ite_eq_right (by omega)] at hc; exact hc rfl), ?_⟩
    rcases tile_base hi hp h with h2 | h2
    · exact h2
    · rw [keepv, e] at h2; exact absurd h2.1 (by decide)
  · right
    have hc := T.passed1 (i := m) (p := 3487) (q := 3484) (r := 2776) (u := 3488) hml.le h1 (by decide) c3 (by decide) c1 c2 (by decide)
    change Term.eval (W.ρ t m) _ = 0 at hc
    simp only [Term.eval, op_gt] at hc
    refine ⟨by (by_contra h2; rw [ite_eq_left (by omega)] at hc; cases hc), ?_⟩
    have e : W.ρ t (m + 1) 144800 = 1870732032 := by
      rw [T.enters' hml h1 hK rfl b1]
      change (((Instr.dsts (line 3487).2)[2]?).bind (W.st t (m + 1)).regs).getD 0 = _
      rw [d1, Option.bind_some, (left3487 hml (hp.mono (by omega)) h1).1]; rfl
    rcases tile_base hi hp h with h2 | h2
    · rw [keepv, e] at h2; exact absurd h2.1 (by decide)
    · exact h2

/-- A tile of a task is one of the ring's. -/
theorem tile_lt (TN : ToldAll W) : ∀ {i : Nat}, i < (W.runs t).length → W.Past t i → W.ρ t i 27612 ≤ 559 := by
  intro i hi hp
  have key : ∀ j ≤ i, W.ρ t j 27612 ≤ 559 := by
    intro j
    induction j with
    | zero => intro _; rw [zero_at W t (by decide)]; decide
    | succ j ih =>
      intro hj
      by_cases hc : W.ρ t (j + 1) 27612 = W.ρ t j 27612
      · rw [hc]; exact ih (by omega)
      · exact (inIv_zero (starts_ok W t) ((TN t i hi hp).owed.1 j hj (27612, ⟨0, 0, 559, 1, 0⟩) (by unfold owed; find) hc) rfl).2.1
  exact key i le_rfl
theorem first_kind : ∀ x < 5, x &&& 4294967293 = 1 → x = 1 ∨ x = 3 := by decide
theorem second_kind : ∀ x < 5, x ≠ 0 → x &&& 4294967293 ≠ 1 → x = 2 ∨ x = 4 := by decide
/-- **The task of a lane in the lines of a first product**: an expert's or the shared one's, for a slice of 24, of a tile. -/
theorem first_task (TN : ToldAll W) {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hw : 8 ≤ wp t ∧ wp t < 16) (h : within path1 (W.pc t i) = true) :
    ∃ n, W.rnd t i = n + 1 ∧ W.Tasked t.1 n (W.ρ t i 27604) (W.ρ t i 27612) (W.ρ t i 27676) ∧ (W.ρ t i 27604 = 1 ∨ W.ρ t i 27604 = 3 ∧ W.ρ t i 27612 < 11) ∧ W.ρ t i 27676 < 24 ∧ W.ρ t i 27612 < 640 := by
  have hpc : 3478 ≤ W.pc t i ∧ W.pc t i < 5156 := by
    simpa only [path1, within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] using h
  obtain ⟨n, h1, h2, h3, -, h4⟩ := epi_task hi hp (.inl (by omega))
  have hj : W.Tasked t.1 n (W.ρ t i 27604) (W.ρ t i 27612) (W.ρ t i 27676) := ⟨h2, h3, h4⟩
  obtain ⟨u, iu, h5⟩ := id h2
  have h6 := (told_low h5).1 rfl
  obtain ⟨_, _, -, h7, -⟩ := kind_of hi hp hw (.inl h)
  have h8 := first_kind _ (by omega) (h7 h)
  have h9 : W.ρ t i 27612 < 640 := by have := tile_lt TN hi hp; omega
  refine ⟨n, h1, hj, ?_, ?_, h9⟩ <;> rcases tasked_low hj with h | h | h | h | h <;> omega
end Lachesis.MegaMoeEightGpus.Epi
