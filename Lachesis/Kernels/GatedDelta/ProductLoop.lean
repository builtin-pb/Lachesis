import Kernels.GatedDelta.Fair
import Kernels.GatedDelta.Bounds

/-! # Loops of a role

A role's tree folds one body over its tasks, and inside that one body
over the chunks. The three properties of a tree follow round by round:
its walk, what it gives the mbarriers, and what it assumes. -/

namespace Lachesis.GatedDelta
open Front Flow

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {N : Nat} {body : Nat → Tree → Tree} {q : Tree}

/-- Before round `i` the thread is at `at_ i` with the registers `R i`, and has `F i` steps left. -/
theorem Walk.rounds {e : Env Nat Loc} {F at_ : Nat → Nat} {R : Nat → Regs}
    (step : ∀ i < N, ∀ q, (∀ m, Walk e (F (i+1)) (at_ (i+1)) m (R (i+1)) q) → ∀ m, Walk e (F i) (at_ i) m (R i) (body i q))
    (done : ∀ m, Walk e (F N) (at_ N) m (R N) q) (m : Nat) :
    Walk e (F 0) (at_ 0) m (R 0) ((List.range N).foldr body q) := by
  suffices ∀ j i, i + j = N → ∀ m, Walk e (F i) (at_ i) m (R i) ((List.range' i j).foldr body q) by
    simpa only [List.range_eq_range'] using this N 0 (Nat.zero_add N) m
  intro j
  induction j with
  | zero => intro i hi m; obtain rfl : i = N := hi; exact done m
  | succ j ih =>
    intro i hi m
    rw [List.range'_succ,List.foldr_cons]
    exact step i (by omega) _ (ih (i+1) (by omega)) m

/-- The rounds of a loop from `head` to `stop`. -/
theorem Walk.loop {e : Env Nat Loc} {F : Nat → Nat} {R : Nat → Regs} {head stop : Nat}
    (step : ∀ i < N, ∀ q, (∀ m, Walk e (F (i+1)) (if i+1 < N then head else stop) m (R (i+1)) q) →
      ∀ m, Walk e (F i) head m (R i) (body i q))
    (pos : 0 < N) (done : ∀ m, Walk e (F N) stop m (R N) q) (m : Nat) :
    Walk e (F 0) head m (R 0) ((List.range N).foldr body q) := by
  have := rounds (body := body) (q := q) (N := N) (F := F) (at_ := fun i => if i < N then head else stop) (R := R)
    (fun i hi q cont m => by rw [ite_eq_left hi]; exact step i hi q cont m) (by simpa using done) m
  simpa only [pos,↓reduceIte] using this

theorem Tree.Projects.loop {f : Nat → List MbOp} {ops : List MbOp}
    (step : ∀ i q ops, Projects q ops → Projects (body i q) (f i ++ ops)) (done : Projects q ops) :
    Projects ((List.range N).foldr body q) ((List.range N).flatMap f ++ ops) := by
  induction List.range N with
  | nil => exact done
  | cons i is ih => rw [List.flatMap_cons,List.append_assoc]; exact step _ _ _ ih

/-- `I i` counts the published tasks before round `i`. -/
theorem Tree.Fair.loop {I : Nat → Nat}
    (step : ∀ i < N, ∀ q, Fair t (I (i+1)) q → Fair t (I i) (body i q)) (done : Fair t (I N) q) :
    Fair t (I 0) ((List.range N).foldr body q) := by
  suffices ∀ j i, i + j = N → Fair t (I i) ((List.range' i j).foldr body q) by
    simpa only [List.range_eq_range'] using this N 0 (Nat.zero_add N)
  intro j
  induction j with
  | zero => intro i hi; obtain rfl : i = N := hi; exact done
  | succ j ih => intro i hi; exact step i (by omega) _ (ih (i+1) (by omega))

end Lachesis.GatedDelta
