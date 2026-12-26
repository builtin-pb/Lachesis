import Kernels.MegaMoe.Pub
import Kernels.MegaMoe.Scan2
import Kernels.MegaMoe.RowsV

/-! # The scheduler's own: a second layer's task has a slice below 8 -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

def limT : Term := .binary (.shl 32) (.var 9804) (.lit 2)
def halfT : Term := .binary (.and 32) (.binary (.shl 32) (.binary (.shr 32 false) (.unary .mov (.var 3)) (.lit 1)) (.lit 2)) (.lit 4)
theorem edges2620 : predT 2620 = [2601, 2619] ∧
    (137888, some (Term.binary (.setp .ge 32 false) (.var 20836) limT)) ∈ edge 2601 2620 ∧ (∃ z, (137889, some (Term.ternary .selp (.binary (.add 32) halfT (.binary (.and 32) (.var 20836) (.lit 3))) z (.binary (.setp .lt 32 false) (.var 20836) limT))) ∈ edge 2601 2620 ∧ z.avoids (ans 2601 0) (ans 2601 8) = true) ∧
    (137888, some (Term.binary (.setp .ge 32 false) (.var 21004) limT)) ∈ edge 2619 2620 ∧ (∃ z, (137889, some (Term.ternary .selp z (.binary (.add 32) (.binary (.xor 32) halfT (.lit 4)) (.binary (.and 32) (.var 21004) (.lit 3))) (.binary (.setp .ge 32 false) (.var 21004) limT))) ∈ edge 2619 2620 ∧ z.avoids (ans 2619 0) (ans 2619 8) = true) :=
  ⟨by decide +kernel, by decide +kernel, ⟨.var 137120, by decide +kernel, by decide⟩, by decide +kernel, ⟨.ternary .selp (.binary (.add 32) halfT (.binary (.and 32) (.var 20836) (.lit 3))) (.var 137120) (.binary (.setp .lt 32 false) (.var 20836) limT), by decide +kernel, by decide +kernel⟩⟩

theorem and4 (x : Nat) : x &&& 4 = 0 ∨ x &&& 4 = 4 := by
  have := Nat.and_two_pow x 2
  cases h : x.testBit 2 <;> rw [h] at this <;> simp at this <;> simp [this]
theorem low3 (x : Nat) : x &&& 3 ≤ 3 := Nat.and_le_right
theorem sum7 (x a : Nat) : ((x &&& 4) % 2 ^ 32 + (a &&& 3) % 2 ^ 32) % 2 ^ 32 ≤ 7 ∧ ((((x &&& 4) % 2 ^ 32) ^^^ 4) % 2 ^ 32 + (a &&& 3) % 2 ^ 32) % 2 ^ 32 ≤ 7 := by
  have h3 := low3 a
  rcases and4 x with h | h <;> rw [h]
  · have : (0 % 2 ^ 32) ^^^ 4 = 4 := by decide
    rw [this]; constructor <;> omega
  · have : (4 % 2 ^ 32) ^^^ 4 = 0 := by decide
    rw [this]; constructor <;> omega

theorem heads2671 : predT 2671 = [2661, 2670] ∧ line 2629 = (some (1994, true), .bra 2678) ∧ look (bankAt 2629) 1994 = some (.var 137888) ∧ headOf 2661 ≤ 2629 ∧ headOf 2670 ≤ 2629 ∧ headOf 2677 = 2671 := by decide +kernel
theorem edges2678 : predT 2678 = [1366, 2629, 2677] ∧ (138400, some (Term.lit 0)) ∈ edge 2629 2678 ∧ (138404, some (Term.lit 1)) ∈ edge 1366 2678 ∧ (138404, some (Term.lit 0)) ∈ edge 2629 2678 ∧ (138400, some (Term.var 21521)) ∈ edge 2677 2678 ∧ (138404, some (Term.var 21519)) ∈ edge 2677 2678 := by decide +kernel

namespace World
theorem zero_at (W : World k d C) (t : Thread k) {v : Nat} (hv : 5 ≤ v) : W.ρ t 0 v = 0 := by
  rw [(W.way t).start.2]
  simp only [first, show ¬v < 4 by omega, show ¬v = 4 by omega, ite_false]

/-- A second claim that holds has a slice below 8. -/
theorem second_low {t : Thread k} : ∀ i ≤ (W.runs t).length, W.ρ t i 137888 ≠ 0 ∨ W.ρ t i 137889 ≤ 7 := by
  intro i
  induction i with
  | zero => intro _; exact .inr (by rw [zero_at W t (by decide)]; decide)
  | succ j ih =>
    intro hj
    have hj : j < (W.runs t).length := hj
    by_cases hq : W.pc t (j + 1) = 2620
    · have hpr := came_from W hj hq (by decide) (by decide +kernel)
      rw [edges2620.1] at hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      obtain ⟨-, a1, ⟨z, a2, a3⟩, b1, ⟨z', b2, b3⟩⟩ := edges2620
      rcases hpr with h | h
      · have e1 := edge_far W hj h hq rfl a1 (by decide)
        have e2 := edge_far W hj h hq rfl a2 (by simp only [Term.avoids, a3]; decide)
        simp only [Term.eval, limT, halfT, op_ge, op_lt, op_sel, op_and, op_add] at e1 e2
        by_cases hc : W.ρ t j 20836 % 2 ^ 32 < AluOp.apply (.shl 32) [W.ρ t j 9804, 2] % 2 ^ 32
        · right
          rw [ite_eq_left hc, ite_eq_right (by decide)] at e2
          rw [e2]; exact (sum7 _ _).1
        · left; rw [e1, ite_eq_left (by omega)]; decide
      · have e1 := edge_far W hj h hq rfl b1 (by decide)
        have e2 := edge_far W hj h hq rfl b2 (by simp only [Term.avoids, b3]; decide)
        simp only [Term.eval, limT, halfT, op_ge, op_lt, op_sel, op_and, op_add, op_xor] at e1 e2
        by_cases hc : W.ρ t j 21004 % 2 ^ 32 < AluOp.apply (.shl 32) [W.ρ t j 9804, 2] % 2 ^ 32
        · right
          rw [ite_eq_right (show ¬ _ ≤ _ by omega), ite_eq_left rfl] at e2
          rw [e2]; exact (sum7 _ _).2
        · left; rw [e1, ite_eq_left (by omega)]; decide
    · have k1 : W.ρ t (j + 1) 137888 = W.ρ t j 137888 := by_contra fun h => hq (head_change W hj (by decide) (by decide +kernel) h)
      have k2 : W.ρ t (j + 1) 137889 = W.ρ t j 137889 := by_contra fun h => hq (head_change W hj (by decide) (by decide +kernel) h)
      rw [k1, k2]; exact ih hj.le

theorem carry_low {t : Thread k} : ∀ i ≤ (W.runs t).length, W.Past t i → W.ρ t i 21521 ≤ 7 := by
  intro i
  induction i with
  | zero => intro _ _; rw [zero_at W t (by decide)]; decide
  | succ j ih =>
    intro hj hp
    have hj : j < (W.runs t).length := hj
    have hpj := hp.mono (Nat.le_succ j)
    by_cases hc : W.ρ t (j + 1) 21521 = W.ρ t j 21521
    · rw [hc]; exact ih hj.le hpj
    · obtain ⟨c1, c2, c3⟩ := ans_change W hj (by decide) hc
      have hpc : W.pc t j = 2677 := by unfold ans at c1 c2; omega
      have R := spin_regs hj hpj (W.clean hpj) hpc
      obtain ⟨s3, s5, s6⟩ := spin2677
      rw [hpc] at c3
      rw [c3, show (21521 : Nat) - ans 2677 0 = 5 from rfl, s5]
      change ((W.st t (j + 1)).regs 960).getD 0 ≤ 7
      rw [R (960, W.ρ t j 137889) (by simp)]
      have K : W.ρ t j 137888 = 0 := by
        obtain ⟨p1, p2, p3, p4, p5, p6⟩ := heads2671
        obtain ⟨g1, g⟩ := at_head W hj.le hpc (by decide) p6 (by decide)
        have g2 := g 137888 (.inl (by decide))
        obtain ⟨m, hm⟩ : ∃ m, j - (2677 - 2671) = m + 1 := by
          cases h : j - (2677 - 2671) with
          | zero => rw [h] at g1; exact absurd ((W.way t).pc0.symm.trans g1) (by decide)
          | succ m => exact ⟨m, rfl⟩
        rw [hm] at g1 g2
        have hmj : m < (W.runs t).length := by omega
        have hpr := came_from W hmj g1 (by decide) (by decide +kernel)
        rw [p1] at hpr
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
        have k1 : W.ρ t (m + 1) 137888 = W.ρ t m 137888 := by_contra fun h => absurd (g1.symm.trans (head_change W hmj (q := 2620) (by decide) (by decide +kernel) h)) (by decide)
        rw [g2, k1]
        rcases hpr with h | h
        · exact (W.way t).passed1 (i := m) (p := 2661) (q := 2629) (r := 1994) (u := 2678) hmj.le h (by decide) p4 (by decide) p2 p3 (by decide)
        · exact (W.way t).passed1 (i := m) (p := 2670) (q := 2629) (r := 1994) (u := 2678) hmj.le h (by decide) p5 (by decide) p2 p3 (by decide)
      exact (second_low j hj.le).resolve_left (by rw [K]; exact fun h => h rfl)

/-- **A task of the second layer has a slice below 8.** -/
theorem kind_slice {t : Thread k} : ∀ i ≤ (W.runs t).length, W.Past t i → W.ρ t i 138404 = 1 ∨ W.ρ t i 138400 ≤ 7 := by
  intro i
  induction i with
  | zero => intro _ _; exact .inr (by rw [zero_at W t (by decide)]; decide)
  | succ j ih =>
    intro hj hp
    have hj : j < (W.runs t).length := hj
    have hpj := hp.mono (Nat.le_succ j)
    by_cases hq : W.pc t (j + 1) = 2678
    · have hpr := came_from W hj hq (by decide) (by decide +kernel)
      obtain ⟨p, a1, a2, a3, a4, a5⟩ := edges2678
      rw [p] at hpr
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
      rcases hpr with h | h | h
      · exact .inl (edge_far W hj h hq rfl a2 rfl)
      · exact .inr (by rw [show W.ρ t (j + 1) 138400 = 0 from edge_far W hj h hq rfl a1 rfl]; decide)
      · have e : W.ρ t (j + 1) 138400 = W.ρ t (j + 1) 21521 := by
          rw [(W.way t).enters' hj h hq rfl a4, ans_is W hj (by decide) (by rw [h]; decide), h]
          rfl
        exact .inr (by rw [e]; exact carry_low (j + 1) hj hp)
    · have k1 : W.ρ t (j + 1) 138404 = W.ρ t j 138404 := by_contra fun h => hq (head_change W hj (by decide) (by decide +kernel) h)
      have k2 : W.ρ t (j + 1) 138400 = W.ρ t j 138400 := by_contra fun h => hq (head_change W hj (by decide) (by decide +kernel) h)
      rw [k1, k2]; exact ih hj.le hpj
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.kind_slice
