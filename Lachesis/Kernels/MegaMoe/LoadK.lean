import Kernels.MegaMoe.LoadF
import Kernels.MegaMoe.Stage
import Kernels.MegaMoe.Jobs

/-! # Which step a line of the loaders or of the matrix unit is in, and of how many rows -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem dom2076 : domOk 2076 [(2077, 2331)] = true := by decide +kernel
theorem line2070 : line 2070 = (some (1592, true), .bra 2331) ∧ look (bankAt 2070) 1592 = some (.binary (.setp .eq 32 false) (.var 16644) (.lit 0)) ∧ headOf 2076 ≤ 2068 ∧ (∀ w < 16, ∀ r < 2, (roleAt 2076).testBit (2 * w + r) = true → w = 6 ∧ r = 0) := by decide +kernel
/-- At these lines the step's number and the turn's are in this relation. -/
theorem takes_lap : ∀ x ∈ takeL, (2136 ≤ x.1 ∧ x.1 < 2235 ∧ termAt mmP.T x.1 = some (st 132000 132003 1) ∧ x.2 = 0) ∨ 2235 ≤ x.1 ∧ x.1 < 2330 ∧ termAt mmP.T x.1 = some (st 132000 132003 2) ∧ x.2 = 1 := by decide +kernel
theorem lap_num {x y δ s : Nat} (hx : x ≤ 4) (hy : y ≤ 1) (hδ : δ ≤ 1) (h : (((x + y * 5 % 2 ^ 32) % 2 ^ 32 + (δ + 1)) % 2 ^ 32) % 2 ^ 32 % 10 = s % 10) : s ≠ 0 → ∃ g, s = g + 1 ∧ (x + δ) % 5 = g % 5 := fun h0 => by
  have e : (((x + y * 5 % 2 ^ 32) % 2 ^ 32 + (δ + 1)) % 2 ^ 32) % 2 ^ 32 = x + y * 5 + (δ + 1) := by omega
  rw [e] at h
  exact ⟨s - 1, by omega, by omega⟩

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}
namespace World

/-- What the matrix unit's task has for rows. -/
theorem take_rows {N : Nat → Nat} (TN : Totals W N) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 2077 ≤ W.pc t i ∧ W.pc t i < 2331) :
    ∃ n, rnd W t i = n + 1 ∧ Posted W t.1 n 5 (W.ρ t i 16708) ∧ 1 ≤ W.ρ t i 16708 ∧ W.ρ t i 16708 ≤ 240 := by
  have T := W.way t
  have hin : ∀ {q}, 2077 ≤ q ∧ q < 2331 → within [(2077, 2331)] q = true := fun h => by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact h
  obtain ⟨j, hj, hK, hs⟩ := T.since_dom dom2076 hi.le (hin h) (T.pc_lt hi)
  have hK : W.pc t j = 2076 := hK
  have hjl : j < (W.runs t).length := by omega
  have hpj : W.Past t (j + 1) := hp.mono hj
  obtain ⟨l1, l2, l3, l4⟩ := line2070
  obtain ⟨n, u, iu, h0, h5⟩ := two_words (p0 := 2068) (p1 := 2076) (x := 5) (by decide) hjl hpj hK
  obtain ⟨n', y, u', iu', g1, g2, h5'⟩ := read_task (p := 2076) (x := 5) (m := 1) (a := 131744) (by decide) hjl (hpj _ (Nat.lt_succ_self j)) (hpj.mono (Nat.le_succ j)) hK (j := 0) (by decide) (dj := 1595) rfl (by decide)
  have hy : W.ρ t (j + 1) 16708 = y := by
    rw [ans_is W hjl (by decide) (by rw [hK]; decide), hK]
    change ((W.st t (j + 1)).regs 1595).getD 0 = _
    rw [g2]; rfl
  have hwp := l4 _ (W.wp_lt t) _ (rk_lt t) (hK ▸ role hjl (hpj.mono (Nat.le_succ j)) (by rw [hK]; decide))
  have hl : (lp t).K = 2066 := by unfold lp lpOf; rw [hwp.1, hwp.2]; rfl
  have hr0 : W.ρ t (j + 1) 16644 = W.ρ t j 16644 := keep_ans W hjl (by decide) (.inl (by rw [hK]; decide))
  have hc := T.passed1 (i := j) (p := 2076) (q := 2070) (r := 1592) (u := 2331) hjl.le hK (by decide) (l3.trans (by decide)) (by decide) l1 l2 (by decide)
  simp only [Term.eval, op_eq] at hc
  have hne : W.ρ t (j + 1) (ans 2068 0) ≠ 0 := by change W.ρ t (j + 1) 16644 ≠ 0; rw [hr0]; exact eq0_no hc
  have hrows := word_rows TN.toLanes h0 h5 hne
  have hk : W.ρ t i 16708 = W.ρ t (j + 1) 16708 := kept W (H := 0) (p := 2076) hj hi.le hs (by decide) (by decide)
  refine ⟨n', ?_, ?_, by rw [hk]; exact hrows.1, by rw [hk]; exact hrows.2⟩
  · rw [← g1]
    refine cnt_same hj.le fun m h1 h2 => ?_
    rw [hl]
    rcases Nat.eq_or_lt_of_le h1 with rfl | h3
    · rw [show (W.st t j).pc = 2076 from hK]; decide
    · intro h4
      have := hs m h3 h2.le
      rw [show (W.st t m).pc = 2066 from h4] at this; cases this
  · rw [hk, hy]; exact ⟨_, _, h5'⟩

/-- **The step of a line at which the matrix unit takes from a stage**, and the bytes of tokens that are there for it. -/
theorem take_step {N : Nat → Nat} (TN : Totals W N) {t : Thread k} {i δ : Nat} (hx : (W.pc t i, δ) ∈ takeL) (hi : i < (W.runs t).length) (hp : W.Past t i) (hw : wp t = 6) (hr : rk t = 0) :
    ∃ g, stp W t i = g + 1 ∧ (W.ρ t i 132000 + δ) % 5 = g % 5 ∧ Posted W t.1 (g / 16) 5 (W.ρ t i 16708) ∧ 64 * ((W.ρ t i 16708 + 15) / 16 * 16) = tileB W t.1 (g / 16) := by
  have h := takes_lap _ hx
  simp only at h
  have hin : ∃ a b x, (a, b, 132001, x) ∈ inL ∧ a ≤ W.pc t i ∧ W.pc t i < b ∧ 1 ≤ x := by
    rcases h with ⟨h1, h2, -⟩ | ⟨h1, h2, -⟩
    · exact ⟨2136, 2235, 1, by decide, h1, h2, by decide⟩
    · exact ⟨2235, 2330, 2, by decide, h1, h2, by decide⟩
  obtain ⟨a, b, x, h1, h2, h3, hx1⟩ := hin
  obtain ⟨n, n1, n2, n3, -⟩ := step_in hi hp h1 h2 h3
  obtain ⟨n', m1, m2, m3, m4⟩ := take_rows TN hi hp (by omega)
  obtain rfl : n = n' := by omega
  have hs := (fit hi.le hp (by omega)).1.small
  have hF : ∃ δ' ≤ 1, δ = δ' ∧ termAt (lapOf (wp t) (rk t)).T (W.pc t i) = some (MegaMoe.st 132000 132003 (δ' + 1)) := by
    rw [hw, hr]
    rcases h with ⟨-, -, h4, h5⟩ | ⟨-, -, h4, h5⟩
    · exact ⟨0, by decide, h5, h4⟩
    · exact ⟨1, by decide, h5, h4⟩
  obtain ⟨δ', hδ, rfl, hF⟩ := hF
  have hl := laps (by omega) hi hp hF
  simp only [MegaMoe.st, tenT, addT, mulT, remT, Term.eval, op_add, op_mul, op_rem _ 10 (by decide)] at hl
  obtain ⟨g, h6, h7⟩ := lap_num (hs 132000 4 (by decide)) (hs 132003 1 (by decide)) hδ hl (by omega)
  have hg : g / 16 = n := by omega
  refine ⟨g, h6, h7, hg ▸ m2, ?_⟩
  unfold tileB; rw [hg, rowsAt_eq m3 m4 m2]
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.take_step
