import Kernels.MegaMoe.LackR8

/-! # Where a halting thread is -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

theorem tasks_whose : (taskLs.all fun p => Nat.ble 24 p && (List.range 16).all fun w => (List.range 2).all fun r => !(roleAt p).testBit (2 * w + r) || Nat.beq w 7 && Nat.beq r 0 || Nat.ble 4 w && !Nat.beq w 7) = true := by decide +kernel
theorem epi_whose : (conL.all fun (w, r) => !Nat.ble 8 w || (taskLs.all fun p => !within (exitOf w r).2.2.2 p || !(roleAt p).testBit (2 * w + r)) && (midL w r).all fun p => Nat.beq p (lpOf w r).K || Nat.beq p 2940 || Nat.beq p 2965 || barsE.any (Nat.beq p)) = true := by decide +kernel
theorem epi_dom : domOk 2918 [(2919, 5395)] = true := by decide +kernel
theorem steps_all : ([(4, 0), (4, 1), (5, 0), (5, 1), (6, 0), (6, 1)].all fun (w, r) => (stLs w r).all fun p => stepLs.any (Nat.beq p)) = true := by decide +kernel

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

namespace World
/-- Where a halting thread is, and how its steps and its rounds go together. -/
theorem halt_at (O : Past0 W) {t : Thread k} {i : Nat} (h : W.Real t i) :
    (Sched t ∧ (W.pc t i = 1270 ∨ W.pc t i = 2725 ∨ ∃ n, W.AtGate t i n)) ∨
    Con t ∧ (W.pc t i = (lp t).K ∧ (wp t < 8 → stp W t i = 16 * rnd W t i) ∨
      W.pc t i ≠ (lp t).K ∧ 1 ≤ rnd W t i ∧
        ((wp t = 4 ∨ wp t = 5 ∨ wp t = 6) ∧ W.pc t i ∈ stepLs ∧ 16 * rnd W t i ≤ stp W t i + 16 ∧ stp W t i < 16 * rnd W t i ∧ (W.pc t i ≥ 5879 → stp W t i ≤ 16 * rnd W t i - 16 + 4) ∨
         wp t = 4 ∧ (W.pc t i = 1437 ∨ W.pc t i = 1443 ∨ W.pc t i = 1483) ∧ 16 * rnd W t i ≤ stp W t i + 16 ∧ stp W t i < 16 * rnd W t i ∨
         wp t = 6 ∧ rk t = 0 ∧ (W.pc t i = 2096 ∨ W.pc t i = 2343) ∧ stp W t i + 16 = 16 * rnd W t i ∨
         8 ≤ wp t ∧ (W.pc t i = 2940 ∨ W.pc t i = 2965 ∨ W.pc t i ∈ barsE))) := by
  obtain ⟨htask, hrest⟩ := h
  have hs : W.Stands t i := .inl hrest
  have T := W.way t
  have h1 := List.all_eq_true.1 tasks_whose _ htask
  rw [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h1
  have hro := role hs.lt hs.past h1.1
  have h2 := List.all_eq_true.1 (List.all_eq_true.1 h1.2 (wp t) (List.mem_range.2 (W.wp_lt t))) (rk t) (List.mem_range.2 (rk_lt t))
  rw [hro] at h2
  simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, ble_dec, decide_eq_true_eq, Bool.not_eq_true', beq_dec, decide_eq_false_iff_not] at h2
  rcases h2 with h2 | h2
  · left
    refine ⟨h2, ?_⟩
    obtain ⟨j, a, g1, g2⟩ := hrest
    have h5 := List.all_eq_true.1 sched_waits _ (List.mem_range.2 (T.pc_lt g1.lt))
    rw [h2.1, h2.2] at hro
    rw [show (W.st t i).pc = W.pc t i from rfl, (g1.wait g2).1, show (roleAt (W.pc t i)).testBit 14 = true from hro] at h5
    simp only [Bool.and_self, Bool.not_true, Bool.false_or, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Nat.beq_eq] at h5
    have gate : W.pc t i = 2674 ∨ W.pc t i = 2677 → ∃ n, W.AtGate t i n := fun h => by
      have := T.pot ends_tab g1.lt.le (T.pc_lt g1.lt) (a := 1) (by rcases h with h | h <;> rw [show (W.st t i).pc = _ from h] <;> rfl)
      simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this
      exact ⟨cnt (W.st t) 1270 i - 1, h2, h, by omega⟩
    have no : ∀ p ∈ [119, 241, 1199, 2729], W.pc t i ≠ p := fun p hp h => by rw [h] at htask; revert hp htask; clear * -; revert p; decide
    rcases h5 with h | h | h | h | h | h | h | h
    · exact absurd h (no _ (by simp))
    · exact absurd h (no _ (by simp))
    · exact absurd h (no _ (by simp))
    · exact .inl h
    · exact .inr (.inr (gate (.inl h)))
    · exact .inr (.inr (gate (.inr h)))
    · exact .inr (.inl h)
    · exact absurd h (no _ (by simp))
  right
  have hc : Con t := h2
  refine ⟨hc, ?_⟩
  by_cases h8 : 8 ≤ wp t
  · have h3 := con_all (P := fun w r => !Nat.ble 8 w || (taskLs.all fun p => !within (exitOf w r).2.2.2 p || !(roleAt p).testBit (2 * w + r)) && (midL w r).all fun p => Nat.beq p (lpOf w r).K || Nat.beq p 2940 || Nat.beq p 2965 || barsE.any (Nat.beq p)) epi_whose W hc
    rw [show Nat.ble 8 (wp t) = true by rw [ble_dec]; simpa using h8, Bool.not_true, Bool.false_or, Bool.and_eq_true] at h3
    rcases stand_where O hc hs with h | ⟨h, -⟩
    · have := List.all_eq_true.1 h3.1 _ htask
      rw [show within (exitOf (wp t) (rk t)).2.2.2 (W.pc t i) = true from h, hro] at this; cases this
    · have h4 := List.all_eq_true.1 h3.2 _ h
      simp only [Bool.or_eq_true, Nat.beq_eq] at h4
      have hK : (lp t).K = 2918 := by
        unfold lp lpOf
        rw [show Nat.beq (wp t) 4 = false by rw [beq_dec]; simp; omega, show Nat.beq (wp t) 5 = false by rw [beq_dec]; simp; omega, show Nat.beq (wp t) 6 = false by rw [beq_dec]; simp; omega]; rfl
      by_cases h5 : W.pc t i = (lp t).K
      · exact .inl ⟨h5, fun h => by omega⟩
      · have h6 : W.pc t i = 2940 ∨ W.pc t i = 2965 ∨ W.pc t i ∈ barsE := by
          rcases h4 with ((h4 | h4) | h4) | h4
          · exact absurd h4 h5
          · exact .inl h4
          · exact .inr (.inl h4)
          · obtain ⟨p, p1, p2⟩ := List.any_eq_true.1 h4
            rw [Nat.beq_eq] at p2; exact .inr (.inr (p2 ▸ p1))
        have h7 : 2919 ≤ W.pc t i ∧ W.pc t i < 5395 := by
          rcases h6 with h | h | h
          · omega
          · omega
          · exact (by decide : ∀ p ∈ barsE, 2919 ≤ p ∧ p < 5395) _ h
        refine .inr ⟨h5, ?_, .inr (.inr (.inr ⟨h8, h6⟩))⟩
        have := T.dom epi_dom hs.lt.le (by simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq]; exact h7) (T.pc_lt hs.lt)
        unfold rnd; rw [hK]; exact this
  · have hw : 4 ≤ wp t ∧ wp t ≤ 6 := ⟨hc.1, by have := hc.2; omega⟩
    have step : W.pc t i ∈ stLs (wp t) (rk t) → W.pc t i ∈ stepLs := fun h => by
      have h1 : ((stLs (wp t) (rk t)).all fun p => stepLs.any (Nat.beq p)) = true := of_loops (P := fun w r => ((stLs w r).all fun p => stepLs.any (Nat.beq p)) = true) (by simpa using steps_all) hw (rk_lt t)
      obtain ⟨p, p1, p2⟩ := List.any_eq_true.1 (List.all_eq_true.1 h1 _ h)
      rw [Nat.beq_eq] at p2; exact p2 ▸ p1
    have h1 := stands_waits
    simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true] at h1
    have h3 : ((midL (wp t) (rk t)).all (fun p => bif Nat.beq p (lpOf (wp t) (rk t)).K then standIn (wp t) (rk t) p 16 16 else standIn (wp t) (rk t) p 0 15 && (stLs (wp t) (rk t) ++ [1437, 1443, 1483, 2096]).any (Nat.beq p) && (!Nat.beq p 2096 || standIn (wp t) (rk t) p 0 0)) = true) ∧ (taskLs.all fun p => !within (exitOf (wp t) (rk t)).2.2.2 p || !(roleAt p).testBit (2 * wp t + rk t) || (stLs (wp t) (rk t)).any (Nat.beq p) && Nat.ble 5873 p || Nat.beq p 2343 && Nat.beq (wp t) 6 && Nat.beq (rk t) 0 && standIn (wp t) (rk t) p 0 0) = true :=
      of_loops (P := fun w r => ((midL w r).all (fun p => bif Nat.beq p (lpOf w r).K then standIn w r p 16 16 else standIn w r p 0 15 && (stLs w r ++ [1437, 1443, 1483, 2096]).any (Nat.beq p) && (!Nat.beq p 2096 || standIn w r p 0 0)) = true) ∧ (taskLs.all fun p => !within (exitOf w r).2.2.2 p || !(roleAt p).testBit (2 * w + r) || (stLs w r).any (Nat.beq p) && Nat.ble 5873 p || Nat.beq p 2343 && Nat.beq w 6 && Nat.beq r 0 && standIn w r p 0 0) = true)
        ⟨⟨h1.1.1.1, h1.1.2⟩, ⟨h1.2.1.1.1, h1.2.1.2⟩, ⟨h1.2.2.1.1.1, h1.2.2.1.2⟩, ⟨h1.2.2.2.1.1.1, h1.2.2.2.1.2⟩, ⟨h1.2.2.2.2.1.1.1, h1.2.2.2.2.1.2⟩, ⟨h1.2.2.2.2.2.1.1, h1.2.2.2.2.2.2⟩⟩ hw (rk_lt t)
    have h456 : wp t = 4 ∨ wp t = 5 ∨ wp t = 6 := by omega
    rcases stand_where O hc hs with h | ⟨h, -⟩
    · -- behind the loop
      right
      have h4 := List.all_eq_true.1 h3.2 _ htask
      rw [show within (exitOf (wp t) (rk t)).2.2.2 (W.pc t i) = true from h, hro] at h4
      simp only [Bool.not_true, Bool.false_or, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, ble_dec, decide_eq_true_eq] at h4
      have hne : W.pc t i ≠ (lp t).K := fun h5 => by
        have := (exit_facts W hc).2.2.2.1
        rw [← h5, h] at this; cases this
      rcases h4 with ⟨h4, h5⟩ | ⟨⟨⟨h4, h5⟩, h6⟩, h7⟩
      · obtain ⟨p, p1, p2⟩ := List.any_eq_true.1 h4
        rw [Nat.beq_eq] at p2
        have p1 : W.pc t i ∈ stLs (wp t) (rk t) := p2 ▸ p1
        rcases at_stage hw hs.lt hs.past p1 with ⟨h, -⟩ | ⟨-, -, g1, J, g2, g3⟩
        · omega
        · exact ⟨hne, by omega, .inl ⟨h456, step p1, by omega, by omega, fun _ => by omega⟩⟩
      · obtain ⟨J, j1, j2, j3⟩ := stand_steps hw hs.lt hs.past h7
        exact ⟨hne, by omega, .inr (.inr (.inl ⟨h5, h6, .inr h4, by omega⟩))⟩
    · have h4 := List.all_eq_true.1 h3.1 _ h
      by_cases hK : W.pc t i = (lp t).K
      · rw [show Nat.beq (W.pc t i) (lpOf (wp t) (rk t)).K = true by rw [Nat.beq_eq]; exact hK, Bool.cond_true] at h4
        obtain ⟨J, j1, j2, j3⟩ := stand_steps hw hs.lt hs.past h4
        exact .inl ⟨hK, fun _ => by omega⟩
      · rw [show Nat.beq (W.pc t i) (lpOf (wp t) (rk t)).K = false by rw [beq_dec]; exact decide_eq_false hK, Bool.cond_false, Bool.and_eq_true, Bool.and_eq_true] at h4
        obtain ⟨⟨h4, h5⟩, h6⟩ := h4
        obtain ⟨J, j1, j2, j3⟩ := stand_steps hw hs.lt hs.past h4
        have hlow : W.pc t i < 5879 := of_loops (P := fun w r => ∀ p ∈ midL w r, p < 5879) (by decide) hw (rk_lt t) _ h
        have hwho : (W.pc t i = 1437 ∨ W.pc t i = 1443 ∨ W.pc t i = 1483 → wp t = 4) ∧ (W.pc t i = 2096 → wp t = 6 ∧ rk t = 0) := by
          have := of_loops (P := fun w r => ∀ p ∈ midL w r, (p = 1437 ∨ p = 1443 ∨ p = 1483 → w = 4) ∧ (p = 2096 → w = 6 ∧ r = 0)) (by decide) hw (rk_lt t) _ h
          exact this
        refine .inr ⟨hK, by omega, ?_⟩
        obtain ⟨p, p1, p2⟩ := List.any_eq_true.1 h5
        rw [Nat.beq_eq] at p2
        rw [← p2] at p1
        rcases List.mem_append.1 p1 with p1 | p1
        · exact .inl ⟨h456, step p1, by omega, by omega, fun h => by omega⟩
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at p1
          by_cases h96 : W.pc t i = 2096
          · obtain ⟨w1, w2⟩ := hwho.2 h96
            rw [h96] at h6
            simp only [Nat.beq_refl, Bool.not_true, Bool.false_or] at h6
            obtain ⟨J, j1, j2, j3⟩ := stand_steps hw hs.lt hs.past (by rw [h96]; exact h6)
            exact .inr (.inr (.inl ⟨w1, w2, .inl h96, by omega⟩))
          · have : W.pc t i = 1437 ∨ W.pc t i = 1443 ∨ W.pc t i = 1483 := by omega
            exact .inr (.inl ⟨hwho.1 this, this, by omega, by omega⟩)
end World
end Lachesis.MegaMoe
