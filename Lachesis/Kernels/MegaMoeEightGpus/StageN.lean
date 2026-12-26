import Kernels.MegaMoeEightGpus.StageT
import Kernels.MegaMoeEightGpus.Pub
import Kernels.MegaMoeEightGpus.Heard
import Kernels.MegaMoeEightGpus.Spin
import Kernels.MegaMoeEightGpus.PartsJob

/-!
# How many steps a pair's rounds have

Round `n` of a block has the task that the scheduler tells in turn `n`: of kind 1 or 3 it has 7,168 columns, of kind 2 or 4 3,072; a step is 128 of them. Step `g` counts the steps of all rounds: it is in round `turnOf W c g`, whose first step is `stepsTo (lenAt W c) n`. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-- The round of step `g`. -/
def roundOf (N : Nat → Nat) (g : Nat) : Nat := Nat.findGreatest (fun n => stepsTo N n ≤ g) g

section
variable {N : Nat → Nat} {m n g h : Nat}
theorem steps_mono (h : m ≤ n) : stepsTo N m ≤ stepsTo N n := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => exact ih.trans (Nat.le_add_right ..)
theorem le_steps (hN : ∀ n, 0 < N n) : ∀ n, n ≤ stepsTo N n
  | 0 => Nat.zero_le _
  | n + 1 => by have := le_steps hN n; have := hN n; simp only [stepsTo]; omega
/-- A step is in its round. -/
theorem round_in (hN : ∀ n, 0 < N n) (g : Nat) : stepsTo N (roundOf N g) ≤ g ∧ g < stepsTo N (roundOf N g + 1) := by
  refine ⟨Nat.findGreatest_spec (P := fun n => stepsTo N n ≤ g) (Nat.zero_le g) (Nat.zero_le g), ?_⟩
  by_contra hc
  have h1 := (le_steps hN (roundOf N g + 1)).trans (Nat.not_lt.1 hc)
  exact Nat.findGreatest_is_greatest (P := fun n => stepsTo N n ≤ g) (Nat.lt_succ_self _) h1 (Nat.not_lt.1 hc)
theorem round_is (hN : ∀ n, 0 < N n) (h1 : stepsTo N n ≤ g) (h2 : g < stepsTo N (n + 1)) : roundOf N g = n := by
  obtain ⟨h3, h4⟩ := round_in hN g
  rcases Nat.lt_trichotomy (roundOf N g) n with h | h | h
  · have := steps_mono (N := N) (show roundOf N g + 1 ≤ n from h); omega
  · exact h
  · have := steps_mono (N := N) (show n + 1 ≤ roundOf N g from h); omega
theorem steps_lt (hN : ∀ n, 0 < N n) (h : stepsTo N m < stepsTo N n) : m < n := by
  by_contra hc; have := steps_mono (N := N) (Nat.not_lt.1 hc); omega
end

variable {k : Job} {C : Calls} {W : World k C}

namespace World
open Classical in
/-- How many steps round `n` of block `c` has. -/
noncomputable def lenAt (W : World k C) (c n : Nat) : Nat := if W.Posted c n 7 3072 then 24 else 56
theorem len_two (W : World k C) (c n : Nat) : lenAt W c n = 56 ∨ lenAt W c n = 24 := by unfold lenAt; split <;> simp
theorem len_pos (W : World k C) (c n : Nat) : 0 < lenAt W c n := by rcases len_two W c n with h | h <;> omega
/-- The step with which round `n` of block `c` begins. -/
noncomputable abbrev begins (W : World k C) (c n : Nat) : Nat := stepsTo (lenAt W c) n
/-- The round of step `g` of block `c`. -/
noncomputable abbrev turnOf (W : World k C) (c g : Nat) : Nat := roundOf (lenAt W c) g

theorem posted_one {c n x y y' : Nat} (h : W.Posted c n x y) (h' : W.Posted c n x y') : y = y' := by
  obtain ⟨u, iu, h⟩ := h
  obtain ⟨u', iu', h'⟩ := h'
  obtain ⟨rfl, rfl⟩ := told_one h h'
  obtain ⟨-, -, -, -, -, -, T, tm, a1, a2, a3⟩ := h
  obtain ⟨-, -, -, -, -, -, T', tm', b1, b2, b3⟩ := h'
  have key : ∀ y ∈ taskT8, ∀ y' ∈ taskT8, y.1 = y'.1 → y.2 = y'.2 := by simp [taskT8]
  obtain rfl : T = T' := key _ a1 _ b1 rfl
  rw [a2] at b2; cases b2; rw [a3, b3]

theorem len_is {c n y : Nat} (h : W.Posted c n 7 y) (hy : y = 7168 ∨ y = 3072) : 128 * lenAt W c n = y := by
  unfold lenAt
  split
  · rename_i h1; rw [posted_one h h1]
  · rename_i h1
    rcases hy with rfl | rfl
    · rfl
    · exact absurd h h1

theorem edges3093 : predT 3093 = [2941, 3004, 3092] ∧ (140707, some (Term.lit 1)) ∈ edge 2941 3093 ∧ (140707, some (Term.lit 0)) ∈ edge 3004 3093 ∧ (140707, some (Term.var (ans 3092 4))) ∈ edge 3092 3093 ∧
    (140705, some (Term.lit 7168)) ∈ edge 2941 3093 ∧ (140705, some (Term.var (ans 3092 2))) ∈ edge 3092 3093 := by decide +kernel

/-- What an expert's task has for its kind and for its count of columns. -/
theorem kind_count {t : Thread k} : ∀ i ≤ (W.runs t).length, W.Past t i → W.ρ t i 140707 = 0 ∨ W.ρ t i 140707 = 1 ∧ W.ρ t i 140705 = 7168 ∨ W.ρ t i 140707 = 2 ∧ W.ρ t i 140705 = 3072 := by
  intro i
  induction i with
  | zero => intro _ _; exact .inl (zero_at W t (by decide))
  | succ j ih =>
    intro hj hp
    have hj : j < (W.runs t).length := hj
    have hpj := hp.mono (Nat.le_succ j)
    by_cases hq : W.pc t (j + 1) = 3093
    · have hpr := came_from W hj hq (by decide) (by decide) (by decide +kernel)
      obtain ⟨p, a1, a2, a3, b1, b2⟩ := edges3093
      rw [p] at hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with h | h | h
      · exact .inr (.inl ⟨edge_far W hj h hq rfl a1 rfl, edge_far W hj h hq rfl b1 rfl⟩)
      · exact .inl (edge_far W hj h hq rfl a2 rfl)
      · have R := spin_regs hj hpj h
        have e1 : W.ρ t (j + 1) 140707 = 2 := by
          have e : W.ρ t (j + 1) 140707 = W.ρ t (j + 1) (ans 3092 4) := by
            rw [(W.way t).enters' hj h hq rfl a3, ans_is W hj (by decide) (by rw [h]; decide), h]; rfl
          rw [e, ans_is W hj (by decide) (by rw [h]; decide), h]
          change ((W.st t (j + 1)).regs 2299).getD 0 = 2
          rw [R (2299, 2) (by simp)]; rfl
        have e2 : W.ρ t (j + 1) 140705 = 3072 := by
          have e : W.ρ t (j + 1) 140705 = W.ρ t (j + 1) (ans 3092 2) := by
            rw [(W.way t).enters' hj h hq rfl b2, ans_is W hj (by decide) (by rw [h]; decide), h]; rfl
          rw [e, ans_is W hj (by decide) (by rw [h]; decide), h]
          change ((W.st t (j + 1)).regs 2297).getD 0 = 3072
          rw [R (2297, 3072) (by simp)]; rfl
        exact .inr (.inr ⟨e1, e2⟩)
    · have k1 : W.ρ t (j + 1) 140707 = W.ρ t j 140707 := by_contra fun h => hq (head_change W hj (by decide) (by decide +kernel) h)
      have k2 : W.ρ t (j + 1) 140705 = W.ρ t j 140705 := by_contra fun h => hq (head_change W hj (by decide) (by decide +kernel) h)
      rw [k1, k2]; exact ih hj.le hpj

/-- **A task's kind and its count of columns**: 7,168 for a first product, 3,072 for a second. -/
theorem posted_kind {c n y z : Nat} (h : W.Posted c n 0 y) (h' : W.Posted c n 7 z) : y = 0 ∨ (y = 1 ∨ y = 3) ∧ z = 7168 ∨ (y = 2 ∨ y = 4) ∧ z = 3072 := by
  obtain ⟨u, iu, h⟩ := h
  obtain ⟨u', iu', h'⟩ := h'
  obtain ⟨rfl, rfl⟩ := told_one h h'
  obtain ⟨c1, c2, -, -, -, -, T, tm, a1, a2, a3⟩ := h
  obtain ⟨-, -, -, -, -, -, T', tm', b1, b2, b3⟩ := h'
  have key : ∀ y ∈ taskT8, ∀ y' ∈ taskT8, y.1 = y'.1 → y.2 = y'.2 := by simp [taskT8]
  obtain rfl : T = T' := key _ a1 _ b1 rfl
  have K := kind_count iu c1.le c2
  simp only [taskT8, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at a1
  rcases a1 with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> cases a2 <;> cases b2 <;> simp only [Term.eval] at a3 b3 <;> omega
end World
end Lachesis.MegaMoeEightGpus
