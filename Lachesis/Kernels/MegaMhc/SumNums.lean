import Kernels.MegaMhc.PostNums

/-! # What warps 3 and 12 to 15 reckon in a split

They add up the two workers' sums of squares, warp 3 X1's and the others the residuals', and the others hand on the products that are in Tensor Memory: `CoefRun.numbers`, `DrainRun.squares`, `DrainRun.products`. -/

namespace Lachesis.MegaMhc
open Front Flow
open Lachesis.Float (Arith)

/-! ## Warp 3 -/

noncomputable abbrev coefLeg (q : Nat) (last : Bool) (el : Nat → Bool) (l : Nat) : Log := (Tag.coef (el l) last q).log
/-- What it loads of worker `w` for row `i` of the 64, and what it stores for the row: lane `l` has the rows `l` and `l + 32`. -/
noncomputable def coefIn (P : Nat → Log) (ρ : Nat → Valuation) (w i : Nat) : Nat := ρ (i % 32) ((P (i % 32)).at (1593 + 4 * w + 2 * (i / 32)) 0 0)
noncomputable def coefOut (P : Nat → Log) (ρ : Nat → Valuation) (i : Nat) : Nat := ((P (i % 32)).arg (1603 + 3 * (i / 32)) 0 1).eval (ρ (i % 32))

/-- Warp 3 over a split, of the workers' sums `part w i`. -/
structure CoefRun (q : Nat) (last : Bool) (el : Nat → Bool) (part : Nat → Nat → Nat) (ρ : Nat → Valuation) : Prop where
  phase : q < 4
  runs : Runs (coefLeg q last el) ρ
  loads : ∀ w < 2, ∀ i < 64, coefIn (coefLeg q last el) ρ w i = part w i

/-! ## Warps 12 to 15 -/

noncomputable abbrev drainLeg (p q : Nat) (last : Bool) (el : Nat → Bool) (l : Nat) : Log := (Tag.drain (p == 0) (el l) q (Nat.ble 16 l) last).log
/-- What warp `12 + p` loads of worker `w` for row `i` of its sixteen, and what it stores for the row. -/
noncomputable def drainIn (P : Nat → Log) (ρ : Nat → Valuation) (w i : Nat) : Nat := ρ i ((P i).at (3649 + 2 * w) 0 0)
noncomputable def drainOut (P : Nat → Log) (ρ : Nat → Valuation) (i : Nat) : Nat := ((P i).arg 3657 0 1).eval (ρ i)
/-- Product `j` of row `i`: the lane's register that Tensor Memory gives it in, and the word stored. A lane has the rows `l / 4` and 8 on, and of every eight products the two at `2 (l % 4)`. -/
abbrev drainLane (i j : Nat) : Nat := 4 * (i % 8) + j / 2 % 4
noncomputable def drainLoaded (P : Nat → Log) (ρ : Nat → Valuation) (i j : Nat) : Nat :=
  ρ (drainLane i j) ((P (drainLane i j)).at (if j < 16 then 3597 else 3599) 0 (4 * (j / 8 % 2) + 2 * (i / 8) + j % 2))
noncomputable def drainStored (P : Nat → Log) (ρ : Nat → Valuation) (i j : Nat) : Nat :=
  ((P (drainLane i j)).arg ([3609, 3612, 3617, 3618, 3623, 3624].getD (2 * (j / 8) + i / 8) 0) 0 (1 + j % 2)).eval (ρ (drainLane i j))

/-- Warp `12 + p` over a split of row tile `tile` of `rows` rows, of the workers' sums `part w i` and the products `prod i j` in Tensor Memory. -/
structure DrainRun (p q tile rows : Nat) (last : Bool) (el : Nat → Bool) (part prod : Nat → Nat → Nat) (ρ : Nat → Valuation) : Prop where
  warp : p < 4
  phase : q < 4
  small : 64 * tile + 64 ≤ 2 ^ 32 ∧ rows < 2 ^ 32
  runs : Runs (drainLeg p q last el) ρ
  held : ∀ l < 32, ρ l 3 = 12 + p ∧ ρ l 13 = tile ∧ ρ l 264 = rows
  loads : ∀ w < 2, ∀ i < 16, drainIn (drainLeg p q last el) ρ w i = part w i
  tensor : ∀ i < 16, ∀ j < 24, drainLoaded (drainLeg p q last el) ρ i j = prod i j

/-! ## The checks -/

set_option maxRecDepth 100000

/-- The line `pc` loads, or `pc'`; the first is added to 0 at the next line, and the second to that. -/
noncomputable def added (P : Log) (pc pc' : Nat) : Bool := P.alu none (pc + 1) 0 (one .add) [P.out pc 0, .lit 0] && P.alu none (pc' + 1) 0 (one .add) [P.out (pc + 1) 0, P.out pc' 0]
theorem coef_ok : ∀ q < 4, ∀ last e : Bool, ∀ o < 2, (added (Tag.coef e last q).log (1593 + 2 * o) (1597 + 2 * o) &&
    decide ((Tag.coef e last q).log.arg (1603 + 3 * o) 0 1 = (Tag.coef e last q).log.out (1598 + 2 * o) 0)) = true := by decide +kernel
theorem drain_ok : ∀ q < 4, ∀ w last e : Bool, (added (Tag.drain w e q false last).log 3649 3651 &&
    decide ((Tag.drain w e q false last).log.arg 3657 0 1 = (Tag.drain w e q false last).log.out 3652 0)) = true := by decide +kernel

/-- The row of a lane, the first of its two. -/
def rowOf : Term := .binary (.add 32) (.binary (.shl 32) (.var 13) (.lit 6)) (.binary (.add 32) (.binary (.shl 32) (.binary (.and 32) (.var 3) (.lit 3)) (.lit 4)) (.binary (.shr 32 false) (.var 1) (.lit 2)))
def masked (b : Nat) (t : Term) : Term := .ternary .selp t (.lit 0) (.binary (.setp .lt 32 false) (bif Nat.beq b 0 then rowOf else .binary (.add 32) rowOf (.lit 8)) (.var 264))
theorem product_ok : ∀ q < 4, ∀ w h last e : Bool, ∀ c < 3, ∀ b < 2, ∀ u < 2,
    (Tag.drain w e q h last).log.arg ([3609, 3612, 3617, 3618, 3623, 3624].getD (2 * c + b) 0) 0 (1 + u) =
      masked b (.var ((Tag.drain w e q h last).log.at (if c < 2 then 3597 else 3599) 0 (4 * (c % 2) + 2 * b + u))) := by decide +kernel

/-! ## What they say -/

theorem Runs.added {P : Nat → Log} {ρ : Nat → Valuation} (R : Runs P ρ) {l : Nat} (hl : l < 32) {pc pc' : Nat} (h : MegaMhc.added (P l) pc pc' = true) {x : Nat → Nat}
    (h0 : ρ l ((P l).at pc 0 0) = x 0) (h1 : ρ l ((P l).at pc' 0 0) = x 1) : SumFromZero 2 x (ρ l ((P l).at (pc' + 1) 0 0)) := by
  simp only [MegaMhc.added, Bool.and_eq_true] at h
  have a := R.alu hl (.inl rfl) h.1
  have b := R.alu hl (.inl rfl) h.2
  simp only [List.map_cons, List.map_nil, Log.out, Term.eval, h0, h1] at a b
  refine ⟨fun i => if i = 0 then 0 else if i = 1 then ρ l ((P l).at (pc + 1) 0 0) else ρ l ((P l).at (pc' + 1) 0 0), rfl, rfl, fun i hi => ?_⟩
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  exacts [a, b]

theorem CoefRun.numbers {q : Nat} {last : Bool} {el : Nat → Bool} {part : Nat → Nat → Nat} {ρ : Nat → Valuation} (H : CoefRun q last el part ρ) {i : Nat} (hi : i < 64) :
    SumFromZero 2 (part · i) (coefOut (coefLeg q last el) ρ i) := by
  have c := coef_ok q H.phase last (el (i % 32)) (i / 32) (by omega)
  simp only [Bool.and_eq_true, decide_eq_true_eq] at c
  have s := H.runs.added (l := i % 32) (by omega) c.1 (x := (part · i)) (H.loads 0 (by decide) i hi) (H.loads 1 (by decide) i hi)
  unfold coefOut
  rw [c.2]
  rw [show 1597 + 2 * (i / 32) + 1 = 1598 + 2 * (i / 32) by omega] at s
  exact s

section
variable {p q tile rows : Nat} {last : Bool} {el : Nat → Bool} {part prod : Nat → Nat → Nat} {ρ : Nat → Valuation} (H : DrainRun p q tile rows last el part prod ρ)
include H

theorem DrainRun.squares {i : Nat} (hi : i < 16) : SumFromZero 2 (part · i) (drainOut (drainLeg p q last el) ρ i) := by
  have c := drain_ok q H.phase (p == 0) last (el i)
  rw [show false = Nat.ble 16 i from (Bool.eq_false_iff.2 (by simpa using hi)).symm] at c
  simp only [Bool.and_eq_true, decide_eq_true_eq] at c
  have s := H.runs.added (l := i) (by omega) c.1 (x := (part · i)) (H.loads 0 (by decide) i hi) (H.loads 1 (by decide) i hi)
  unfold drainOut
  rw [c.2]; exact s

theorem DrainRun.products {i j : Nat} (hi : i < 16) (hj : j < 24) :
    drainStored (drainLeg p q last el) ρ i j = if 64 * tile + 16 * p + i < rows then prod i j else 0 := by
  have hl : drainLane i j < 32 := by unfold drainLane; omega
  have c := product_ok q H.phase (p == 0) (Nat.ble 16 (drainLane i j)) last (el (drainLane i j)) (j / 8) (by omega) (i / 8) (by omega) (j % 2) (by omega)
  obtain ⟨h3, h13, h264⟩ := H.held _ hl
  have hp := H.warp
  have hs := H.small
  rw [← H.tensor i hi j hj]
  unfold drainStored drainLoaded
  rw [c]
  have r0 : rowOf.eval (ρ (drainLane i j)) = 64 * tile + 16 * p + i % 8 := by
    simp only [rowOf, Term.eval, AluOp.apply, h3, h13, H.runs.lane _ hl]
    rw [show (12 + p) &&& 3 = p by interval_cases p <;> rfl]
    simp only [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]
    unfold drainLane; norm_num; omega
  have r : (bif Nat.beq (i / 8) 0 then rowOf else .binary (.add 32) rowOf (.lit 8)).eval (ρ (drainLane i j)) = 64 * tile + 16 * p + i := by
    rcases (by omega : i / 8 = 0 ∨ i / 8 = 1) with e | e <;> rw [e]
    · exact r0.trans (by omega)
    · show (rowOf.eval (ρ (drainLane i j)) + 8) % 2 ^ 32 = _
      rw [r0]; omega
  unfold masked
  simp only [Term.eval, r, h264]
  have e16 : (if j / 8 < 2 then 3597 else 3599) = if j < 16 then 3597 else 3599 := by split <;> split <;> omega
  rw [e16]
  simp only [AluOp.apply, Cmp.on, Cmp.test, Bool.false_eq_true, ite_false, decide_eq_true_eq, Int.ofNat_lt]
  rw [Nat.mod_eq_of_lt (show 64 * tile + 16 * p + i < 2 ^ 32 by omega), Nat.mod_eq_of_lt hs.2]
  by_cases hr : 64 * tile + 16 * p + i < rows
  · simp [hr]
  · simp [hr]
end

#print axioms CoefRun.numbers
#print axioms DrainRun.squares
#print axioms DrainRun.products
end Lachesis.MegaMhc
