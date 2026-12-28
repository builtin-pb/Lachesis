import Kernels.MegaMhc.Reckon
import Kernels.MegaMhc.Tags

/-! # What a warp of Post reckons in a split: its text

The checks on the legs; what they say of the numbers is in PostNums.lean.

Warp `p` of a group works on the sixteen rows `16p + i` of its tile. A lane has two of them, `i = lane / 4` and that plus 8, and of every sixteen hidden positions the two at `8g + 2 (lane % 4)`: `g` is the group, which `SplitSquares` calls the worker. A split's 256 positions `h` are in four hidden blocks `h / 64`, each a leg, with four turns `h / 16 % 4`; in a turn a lane loads five words of a row (`x` and the four residuals), and stores five. -/

namespace Lachesis.MegaMhc
open Front Flow
open Lachesis.Float (Arith f32 bf16)

/-! ## The legs, and what is loaded and stored -/

/-- The `j`-th leg of lane `l`: before, in and after the four hidden blocks. `el` says which lanes are elected on each. -/
def postTag (g q : Nat) (last : Bool) (el : Nat → Nat → Bool) (j l : Nat) : Tag :=
  if j = 0 then .postP g (el j l) q else if j = 5 then .postE g (el j l) q (l % 4 != 0) last else .postK g (el j l) (q % 2) (j - 1)
noncomputable abbrev postLeg (g q : Nat) (last : Bool) (el : Nat → Nat → Bool) (j l : Nat) : Log := (postTag g q last el j l).log

/-- The lane at row `i` and position `h`, the leg of the position, and the turn. -/
abbrev laneAt (i h : Nat) : Nat := 4 * (i % 8) + h / 2 % 4
abbrev legAt (h : Nat) : Nat := h / 64 + 1
abbrev turnAt (h : Nat) : Nat := h / 16 % 4

variable (P : Nat → Nat → Log) (ρ : Nat → Nat → Valuation)

/-- What the lane at row `i` and position `h` loads there: `n = 0` the activation, `n = r + 1` residual `r`. -/
noncomputable def postIn (n i h : Nat) : Nat := bits (ρ (legAt h) (laneAt i h) ((P (legAt h) (laneAt i h)).got (10 * turnAt h + 5 * (i / 8) + n) 0)) (16 * (h % 2)) 16
/-- What it stores: `n = r < 4` the new residual `r`, `n = 4` X1. -/
noncomputable def postOut (n i h : Nat) : Nat :=
  bits (((P (legAt h) (laneAt i h)).put (10 * turnAt h + if n < 4 then 4 * (i / 8) + n else 8 + i / 8) 1).eval (ρ (legAt h) (laneAt i h))) (16 * (h % 2)) 16
/-- The coefficient of stream `r` that lane `l` loads for its row `l / 4 + 8 b`: `n = 0` pre, `1` post, `j + 2` the combination's of input `j`. -/
noncomputable def postCoef (n b l r : Nat) : Nat := bits (ρ 0 l ((P 0 l).got (2 * n + b) (r / 2))) (32 * (r % 2)) 32
/-- The sum that is stored for row `i`: `n = 0` of the residuals' squares, `1` of X1's. -/
noncomputable def postSum (n i : Nat) : Nat := ((P 5 (4 * (i % 8))).put (2 * n + i / 8) 1).eval (ρ 5 (4 * (i % 8)))
/-- The word that goes to Tensor Memory for stream `r`, row `i` and position `h`, in the lane's store of that turn. -/
noncomputable def postCell (r i h : Nat) : Nat := ((P (legAt h) (laneAt i h)).tcPut (turnAt h) (1 + 4 * r + 2 * (i / 8) + h % 2)).eval (ρ (legAt h) (laneAt i h))

variable {P ρ}

/-- A warp of group `g` over split `s`, of the inputs `a i` of its sixteen rows: the lanes' numbers leg by leg, with what the leg before left, and the words loaded. -/
structure PostRun (g q s : Nat) (last : Bool) (el : Nat → Nat → Bool) (a : Nat → RowInput) (ρ : Nat → Nat → Valuation) : Prop where
  group : g < 2
  phase : q < 4
  runs : ∀ j ≤ 5, Runs (postLeg g q last el j) (ρ j)
  next : ∀ j < 5, ∀ l < 32, ∀ n < 56, ∀ r, (postTag g q last el (j + 1) l).free[n]? = some r → ∀ t, (postLeg g q last el j l).bank.get r = some t → ρ (j + 1) l (100 + n) = t.eval (ρ j l)
  x : ∀ i < 16, ∀ h < 256, h / 8 % 2 = g → postIn (postLeg g q last el) ρ 0 i h = (a i).x (256 * s + h)
  residual : ∀ i < 16, ∀ h < 256, h / 8 % 2 = g → ∀ r < 4, postIn (postLeg g q last el) ρ (r + 1) i h = (a i).residual r (256 * s + h)
  pre : ∀ l < 32, ∀ b < 2, ∀ r < 4, postCoef (postLeg g q last el) ρ 0 b l r = (a (l / 4 + 8 * b)).pre r
  post : ∀ l < 32, ∀ b < 2, ∀ r < 4, postCoef (postLeg g q last el) ρ 1 b l r = (a (l / 4 + 8 * b)).post r
  comb : ∀ l < 32, ∀ b < 2, ∀ j < 4, ∀ r < 4, postCoef (postLeg g q last el) ρ (j + 2) b l r = (a (l / 4 + 8 * b)).comb j r

/-! ## The checks -/

set_option maxRecDepth 100000

abbrev coefHalves (t : Term) : Term := packed (low t) (high t)
/-- The term whose two parts are rounded to `t`. -/
noncomputable def Log.inner (P : Log) (t : Term) : Term := match P.source t with | some (_, .part v _ _ :: _) => v | _ => .lit 0
noncomputable def Log.narrowed (P : Log) (t : Term) : Bool := P.did t narrow [.part (P.inner t) 32 32, .part (P.inner t) 0 32]
/-- The `m`-th coefficient that is kept for stream `r` of row `b`: post, the four of the combination, pre. -/
abbrev coefKept (b r m : Nat) : Term := .var (100 + (24 * b + 6 * r + m))
abbrev is (f : Nat → List Term) (i : Nat) (as : List Term) : Bool := decide (as = f i) && !as.isEmpty

noncomputable def mixes (P : Log) (t b r : Nat) : Bool :=
  let v := P.put (10 * t + (4 * b + r)) 1
  let w := fun n => coefHalves (.var (P.got (10 * t + 5 * b + n) 0))
  P.narrowed v && (match P.unroll (both .fma) (is fun j => [w (j + 1), coefKept b r (1 + j)]) 4 (P.inner v) with
    | some u => P.did u (both .mul) [w 0, coefKept b r 0]
    | none => false) &&
  decide (P.tcPut t (1 + 4 * r + 2 * b) = low v ∧ P.tcPut t (1 + 4 * r + 2 * b + 1) = high v)
noncomputable def premixes (P : Log) (t b : Nat) : Bool :=
  let v := P.put (10 * t + (8 + b)) 1
  P.narrowed v && decide (P.unroll (both .fma) (is fun r => [coefHalves (P.put (10 * t + (4 * b + r)) 1), coefKept b r 5]) 4 (P.inner v) = some (.lit 0))
/-- The sums, of the squares of the residuals and of X1: `m` a leg's last for both. -/
abbrev laneHeld (b n u : Nat) : Term := .var (148 + (4 * n + 2 * b + u))
noncomputable def squares (P : Log) (g b : Nat) : Bool :=
  match P.bank.get (1469 + 945 * g + 2 * b), P.bank.get (1469 + 945 * g + 2 * b + 1) with
  | some (.part v 0 32), some (.part w 32 32) => decide (w = v) &&
    decide (P.unroll (both .fma) (is fun i => let s := coefHalves (P.put (10 * (i / 4) + (4 * b + i % 4)) 1); [s, s]) 16 v = some (packed (laneHeld b 1 0) (laneHeld b 1 1)))
  | _, _ => false
abbrev widen : AluOp := .fcvt (.flt bf16) f32 1 1 .rn false false false
noncomputable def presquares (P : Log) (g b u : Nat) : Bool :=
  match P.bank.get (1465 + 945 * g + 2 * b + u) with
  | some v => decide (P.unroll (one .fma) (fun t as => match as with
      | [x, y] => let s := Term.part (P.put (10 * t + (8 + b)) 1) (16 * u) 16; P.did x widen [s] && P.did y widen [s]
      | _ => false) 4 v = some (laneHeld b 0 u))
  | none => false

noncomputable def blockOk (P : Log) (g : Nat) : Bool :=
  (List.range 2).all fun b => (List.range 4).all (fun t => (List.range 4).all (fun r => mixes P t b r) && premixes P t b) && squares P g b && presquares P g b 0 && presquares P g b 1

theorem block_ok : ∀ g < 2, ∀ e : Bool, ∀ q < 2, ∀ k < 4, blockOk (Tag.postK g e q k).log g = true := by decide +kernel

/-- What coefficient is the `m`-th kept, by its place among the loads. -/
abbrev whichCoef (m : Nat) : Nat := if m = 0 then 1 else if m = 5 then 0 else m + 1
noncomputable def coefTerm (P : Log) (b r m : Nat) : Term := .part (.var (P.got (2 * whichCoef m + b) (r / 2))) (32 * (r % 2)) 32
noncomputable def coefOk (P : Log) (g b r m : Nat) : Bool :=
  decide (P.bank.get ((freeP g).getD (24 * b + 6 * r + m) 0) = some (packed (coefTerm P b r m) (coefTerm P b r m)))
theorem before_ok : ∀ g < 2, ∀ e : Bool, ∀ q < 4, ∀ b < 2, ∀ r < 4, ∀ m < 6, coefOk (Tag.postP g e q).log g b r m = true := by decide +kernel
theorem before_zero : ∀ g < 2, ∀ e : Bool, ∀ q < 4, ∀ n < 8, (Tag.postP g e q).log.bank.get (1465 + 945 * g + n) = some (.lit 0) := by decide +kernel
theorem block_keeps : ∀ g < 2, ∀ e : Bool, ∀ q < 2, ∀ k < 4, ∀ n < 48, (Tag.postK g e q k).log.bank.get ((freeP g).getD n 0) = some (.var (100 + n)) := by decide +kernel
theorem free_kept : ∀ g < 2, ∀ n < 48, (freeP g)[n]? = some ((freeP g).getD n 0) := by decide +kernel
theorem free_sums : ∀ g < 2, ∀ n < 8, (freeP g)[48 + n]? = some (1465 + 945 * g + n) ∧ (sums.map (· + 945 * g))[n]? = some (1465 + 945 * g + n) := by decide +kernel

/-- The `c`-th sum at the end: the two halves, the exchanges in the four, and what the first lane stores. The lane `l` is elected or not, and so are the others. -/
abbrev swaps (g c : Nat) : List (Nat × Nat) := [(2, 2539 + 963 * g + 5 * c), (1, 2541 + 963 * g + 5 * c)]
noncomputable def endOk (P : Nat → Log) (g c l : Nat) : Bool :=
  let e := fun j => 4 * (l / 4) + j
  let x := fun l => (P l).out (2538 + 963 * g + 5 * c) 0
  let n := 4 * (1 - c / 2) + 2 * (c % 2)
  flies P e 4 .add (swaps g c) 0 x 0 (l % 4) && flies P e 4 .add (swaps g c) 0 x 1 (l % 4) &&
  (P l).alu none (2538 + 963 * g + 5 * c) 0 (one .add) [.var (100 + n), .var (100 + (n + 1))] && (l % 4 != 0 || decide ((P l).put c 1 = (P l).out (2542 + 963 * g + 5 * c) 0))
theorem end_ok : ∀ g < 2, ∀ q < 4, ∀ z a b : Bool, ∀ l < 32, ∀ c < 4, endOk (fun l' => (Tag.postE g (bif Nat.beq l' l then a else b) q (l' % 4 != 0) z).log) g c l = true := by decide +kernel

end Lachesis.MegaMhc
