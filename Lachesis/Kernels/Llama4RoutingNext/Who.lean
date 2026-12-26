import Kernels.Llama4RoutingNext.Ran
import Kernels.Llama4RoutingNext.Tiles

/-! # Who is at each place -/

namespace Lachesis.Llama4RoutingNext
open Front

variable {k : KLaunch} {runs : Thread k → List (StepOut Loc)} {A : Thread k → Nat → List Nat} {ts : Thread k → List Tag} {t : Thread k} {i c j : Nat} {fp : Fp} {o : Op Empty .thread}

set_option hygiene false in
macro "who" a:term : tactic => `(tactic| (
  generalize hs : ($a : Spot) = s at hu
  cases hu
  all_goals first
    | (simp only [Spot.gl.injEq, Spot.sh.injEq, reduceCtorEq, false_and] at hs; done)
    | (rcases ‹(_ : Arr) = _ ∨ (_ : Arr) = _› with rfl | rfl <;> simp only [Spot.gl.injEq, reduceCtorEq, false_and] at hs; done)
    | skip))

theorem at_counts (hu : Use k runs A ts t i (.gl .counts j) fp o) :
    (j = t.2 ∧ t.2.val < experts k ∧ o.writes = false) ∨
      ∃ it v, blk k t.1 it < blocks (active k) ∧ t.2.val < experts k ∧ j = experts k + t.2 ∧ rnd (runs t) i = Z t.1 it + 2 ∧ (ts t)[i]? = some (.did (base it + 21)) ∧ Loaded 4 v (ans (A t) (base it + 21)) ∧
        fp = word k .counts (experts k + t.2) ∧ o = .rmw (.strong (.relaxed, .relaxed) .gpu) (.atom (.alu (.add 32)) [ans (A t) (base it + 20) % 2 ^ 32] 4) (some .ret) v := by
  who (.gl .counts j)
  · cases hs; exact .inl ⟨rfl, by assumption, rfl⟩
  · cases hs; exact .inr ⟨_, _, by assumption, by assumption, rfl, by assumption, by assumption, by assumption, rfl, rfl⟩

theorem at_temp (hu : Use k runs A ts t i (.sh .temp c j) fp o) :
    (c = t.1 ∧ j = t.2 / 32 ∧ t.2.val % 32 = 31 ∧ rnd (runs t) i = 0 ∧ (ts t)[i]? = some (.did 7)) ∨ (c = t.1 ∧ rnd (runs t) i = 1 ∧ o.writes = false) := by
  who (.sh .temp c j)
  · cases hs; exact .inl ⟨rfl, rfl, by assumption, by assumption, by assumption⟩
  · cases hs; exact .inr ⟨rfl, by assumption, rfl⟩

theorem at_offset (hu : Use k runs A ts t i (.sh .offset c j) fp o) :
    c = t.1 ∧ j = t.2 ∧ ((rnd (runs t) i = 1 ∧ (ts t)[i]? = some (.did 10)) ∨ (1 < rnd (runs t) i ∧ o.writes = false)) := by
  who (.sh .offset c j)
  · cases hs; exact ⟨rfl, rfl, .inl ⟨by assumption, by assumption⟩⟩
  · rename_i r _ _; cases hs; exact ⟨rfl, rfl, .inr ⟨by rw [r]; unfold Z; omega, rfl⟩⟩

theorem at_count (hu : Use k runs A ts t i (.sh .count c j) fp o) :
    c = t.1 ∧ fp = sh countVar c j ∧ ∃ it, blk k t.1 it < blocks (active k) ∧ ((j = t.2 ∧ rnd (runs t) i = Z c it ∧ (ts t)[i]? = some (.did (base it + 1)) ∧ o = .write .weak 0) ∨
      (∃ q < 8, ∃ v, tk k t it q < (active k) ∧ Local k j ∧ j = ex k A t it q ∧ rnd (runs t) i = Z c it + 1 ∧ (ts t)[i]? = some (.did (base it + 4 + 2 * q)) ∧ Loaded 4 v (ans (A t) (base it + 4 + 2 * q)) ∧
        o = .rmw (.strong (.relaxed, .relaxed) .gpu) (.atom (.alu (.add 32)) [1] 4) (some .ret) v) ∨
      (j = t.2 ∧ rnd (runs t) i = Z c it + 2 ∧ o.writes = false)) := by
  who (.sh .count c j)
  · cases hs; exact ⟨rfl, rfl, _, by assumption, .inl ⟨rfl, by assumption, by assumption, rfl⟩⟩
  · cases hs; exact ⟨rfl, rfl, _, by assumption, .inr (.inl ⟨_, by assumption, _, by assumption, by assumption, rfl, by assumption, by assumption, by assumption, rfl⟩)⟩
  · cases hs; exact ⟨rfl, rfl, _, by assumption, .inr (.inr ⟨rfl, by assumption, rfl⟩)⟩

theorem at_tile (hu : Use k runs A ts t i (.sh .tile c j) fp o) :
    c = t.1 ∧ ∃ it, blk k t.1 it < blocks (active k) ∧ ((j = t.2 ∧ rnd (runs t) i = Z c it + 2 ∧ (ts t)[i]? = some (.did (base it + 23))) ∨ (rnd (runs t) i = Z c it + 3 ∧ o.writes = false)) := by
  who (.sh .tile c j)
  · cases hs; exact ⟨rfl, _, by assumption, .inl ⟨rfl, by assumption, by assumption⟩⟩
  · cases hs; exact ⟨rfl, _, by assumption, .inr ⟨by assumption, rfl⟩⟩

/-- Nobody's but the load of the count itself, which is no `Use`. -/
theorem at_live (hu : Use k runs A ts t i (.gl .live j) fp o) : False := by
  who (.gl .live j)

theorem at_packed (hu : Use k runs A ts t i (.gl .packed j) fp o) : o.writes = false := by
  who (.gl .packed j)
  rfl
#print axioms at_count
end Lachesis.Llama4RoutingNext
