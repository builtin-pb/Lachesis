import Kernels.MegaMoe.LackR11
import Kernels.MegaMoe.LackR12
import Kernels.MegaMoe.OthersH

/-! # What the rings' waits lack -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

namespace World

variable (S : W.Stopped)
include S

/-- In a run that has stopped for good, all threads are past the opening. -/
theorem past_open : Past0 W := fun {t i} hs => by
  have h := stand_open S told_all_right hs
  refine ⟨h.le, fun h1 => ?_, fun h1 => ?_⟩
  · exact no_first S told_all_right (.inr h1) (hs.resolve_right fun h2 => by rw [h2.2.2] at h1; cases h1)
  · exact no_1199 S told_all_right h1 (hs.resolve_right fun h2 => by rw [h2.2.2] at h1; cases h1)

/-- **Where a halting thread is.** A scheduler's lane, or one that hears tasks, at one of its warp's lines; and how its steps and its rounds go together. -/
theorem real_at {t : Thread k} {i : Nat} (h : W.Real t i) :
    (Sched t ∧ (W.pc t i = 1270 ∨ W.pc t i = 2725 ∨ ∃ n, W.AtGate t i n)) ∨
    Con t ∧ (W.pc t i = (lp t).K ∧ (wp t < 8 → stp W t i = 16 * rnd W t i) ∨
      W.pc t i ≠ (lp t).K ∧ 1 ≤ rnd W t i ∧
        ((wp t = 4 ∨ wp t = 5 ∨ wp t = 6) ∧ W.pc t i ∈ stepLs ∧ 16 * rnd W t i ≤ stp W t i + 16 ∧ stp W t i < 16 * rnd W t i ∧ (W.pc t i ≥ 5879 → stp W t i ≤ 16 * rnd W t i - 16 + 4) ∨
         wp t = 4 ∧ (W.pc t i = 1437 ∨ W.pc t i = 1443 ∨ W.pc t i = 1483) ∧ 16 * rnd W t i ≤ stp W t i + 16 ∧ stp W t i < 16 * rnd W t i ∨
         wp t = 6 ∧ rk t = 0 ∧ (W.pc t i = 2096 ∨ W.pc t i = 2343) ∧ stp W t i + 16 = 16 * rnd W t i ∨
         8 ≤ wp t ∧ (W.pc t i = 2940 ∨ W.pc t i = 2965 ∨ W.pc t i ∈ barsE))) := halt_at (past_open S) h
/-- The scheduler waits for a free slot: a warp of its pair has not freed it, two rounds ago. -/
theorem lack_free {t : Thread k} {i n : Nat} (h : W.Real t i) (hs : Sched t) (hp : W.pc t i = 1270 ∨ W.pc t i = 2725) (hn : cnt (W.st t) 1270 i = n) :
    ∃ u iu, W.Real u iu ∧ Con u ∧ ld u.1 = ld t.1 ∧ (rnd W u iu + 2 ≤ n ∨ 8 ≤ wp u ∧ W.pc u iu = 2940 ∧ rnd W u iu + 1 = n) := no_free S (past_open S) h hs hp hn
/-- A warp waits for a letter: the scheduler has not posted it. -/
theorem lack_letter {t : Thread k} {i n : Nat} (h : W.Real t i) (hc : Con t) (hp : W.pc t i = (lp t).K) (hn : rnd W t i = n) :
    ∃ u iu, W.Real u iu ∧ Sched u ∧ ld u.1 = ld t.1 ∧ (W.pc u iu = 1270 ∧ cnt (W.st u) 1270 iu ≤ n ∨ W.AtGate u iu n) := no_letter S (past_open S) h hc hp hn
/-- A loader waits for an empty stage: the matrix unit or the relay is not through its step five before. -/
theorem lack_empty {t : Thread k} {i : Nat} (h : W.Real t i) (hw : wp t = 4 ∨ wp t = 5) (hp : W.pc t i ∈ stepLs) :
    ∃ u iu, W.Real u iu ∧ wp u = 6 ∧ ld u.1 = ld t.1 ∧ stp W u iu + 5 ≤ stp W t i ∧ W.pc u iu ≠ 2343 := no_empty S (past_open S) h hw hp
/-- The relay waits for a full stage: a loader of its block is not through the step. -/
theorem lack_full1 {t : Thread k} {i : Nat} (h : W.Real t i) (hw : wp t = 6 ∧ rk t = 1) (hp : W.pc t i ∈ stepLs) :
    ∃ u iu, W.Real u iu ∧ (wp u = 4 ∨ wp u = 5) ∧ ld u.1 = ld t.1 ∧ stp W u iu ≤ stp W t i := by
  obtain ⟨u, iu, h1, h2, h3, h4⟩ := no_full S (past_open S) h hw.1 hp
  exact ⟨u, iu, h1, by rcases h2 with h2 | h2 | ⟨h2, -⟩ <;> [exact .inl h2; exact .inr h2; (rw [hw.2] at h2; cases h2)], h3, h4⟩
/-- The matrix unit, too, or for the relay. -/
theorem lack_full0 {t : Thread k} {i : Nat} (h : W.Real t i) (hw : wp t = 6 ∧ rk t = 0) (hp : W.pc t i ∈ stepLs) :
    ∃ u iu, W.Real u iu ∧ (wp u = 4 ∨ wp u = 5 ∨ wp u = 6 ∧ rk u = 1) ∧ ld u.1 = ld t.1 ∧ stp W u iu ≤ stp W t i := by
  obtain ⟨u, iu, h1, h2, h3⟩ := no_full S (past_open S) h hw.1 hp
  exact ⟨u, iu, h1, by tauto, h3⟩
/-- The matrix unit waits for an accumulator: an epilogue has not given it back, two rounds before the next. -/
theorem lack_acc {t : Thread k} {i n : Nat} (h : W.Real t i) (hp : W.pc t i = 2096 ∧ rnd W t i = n + 1 ∨ W.pc t i = 2343 ∧ rnd W t i = n) :
    ∃ u iu, W.Real u iu ∧ 8 ≤ wp u ∧ ld u.1 = ld t.1 ∧ rnd W u iu + 1 ≤ n := no_acc S (past_open S) h hp
/-- The epilogue waits for the round's products: the matrix unit or its block's tokens' loader is not through the round. -/
theorem lack_products {t : Thread k} {i n : Nat} (h : W.Real t i) (hp : W.pc t i = 2940) (hn : rnd W t i = n + 1) :
    ∃ u iu, W.Real u iu ∧ (wp u = 4 ∨ wp u = 6 ∧ rk u = 0) ∧ ld u.1 = ld t.1 ∧ stp W u iu ≤ 16 * n + 15 ∧ W.pc u iu ≠ 2343 := no_products S (past_open S) h hp hn
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.real_at
#print axioms Lachesis.MegaMoe.World.lack_free
#print axioms Lachesis.MegaMoe.World.lack_letter
#print axioms Lachesis.MegaMoe.World.lack_empty
#print axioms Lachesis.MegaMoe.World.lack_full1
#print axioms Lachesis.MegaMoe.World.lack_full0
#print axioms Lachesis.MegaMoe.World.lack_acc
#print axioms Lachesis.MegaMoe.World.lack_products
