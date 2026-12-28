import Kernels.MegaMhc.Uses

/-! # Who touches which byte of a launch's buffers

The scratch buffer holds, for `M` tiles, first the products: 6144 bytes for each of the `20 M` splits, that are 64 rows of 24 floats; then a float for each split and row, 256 bytes a split, of the residuals' squares; then as many of X1's.

`Glo` names the lines that load, store and count in a buffer, with the address term that the logs have (`Glo.term`) and the byte in numbers (`Glo.off`). `Tag.heap` lists those of each leg, and `Ways.heap` says that nothing else touches a buffer but the copies of a split and Mix's scale. -/

namespace Lachesis.MegaMhc
open Front Flow

/-! ## The lines -/

/-- Which word of the counters a line goes to: of the first bank for Norm, by its groups of 64 rows in 32 pairs, or of the second for Mix, by tiles. -/
inductive Which
  /-- Preparing sets out the count of the thread's own word, of Mix or of Norm. -/
  | mix | norm
  /-- It registers the thread's `i`-th group; `c` says how the line has the number. -/
  | mixR (i : Nat) | normR (i : Nat) (c : Bool)
  /-- A split tells its tile. -/
  | toNorm | toMix
  /-- A token of Mix, a ticket of Norm waits. -/
  | ofMix | ofNorm
  deriving DecidableEq

inductive Glo
  | count (c : Which)
  /-- What drains stores: a row's residuals' squares, eight bytes `n` of a row's products. -/
  | square | product (h n : Nat)
  /-- Warp 3 stores X1's, for the row `lane + 32 h`. -/
  | preSquare (h : Nat)
  /-- Mix loads the sums of its token over the splits, the lane's row of the bases, and stores what it made. -/
  | squares | products (i : Nat) | base | new
  /-- Norm loads X1 and the weights, and stores: at `c + 256 m + 8 lane + e / 2`, of the pair's first or second row. -/
  | y (c m e : Nat) (two : Bool) | weight (c m e : Nat) | out (c m : Nat) (two : Bool)
  /-- And its sums of X1's squares. -/
  | preSquares (i : Nat)
  deriving DecidableEq

abbrev t64 (x y : Term) : Term := .binary (.add 64) x y
abbrev wideT (x y : Term) : Term := .binary (.mulWide 32 false) x y
abbrev shrT (x : Term) (n : Nat) : Term := t32 (.shr · false) x (.lit n)
abbrev at64 (x : Term) (n : Nat) : Term := .disp x 64 (.ofNat n)
/-- A group's number, moved on by `i` shares. -/
def shareT : Nat → Bool → Term
  | 0, _ => .var 5
  | i + 1, true => t32 .add (.var 5) (.lit (113664 * (i + 1)))
  | i + 1, false => t32 .add (shareT i false) (.lit 113664)
abbrev thirdT (x : Term) : Term := .binary (.mulHi 32 false) x (.lit 2863311531)
def Which.term : Which → Term
  | .mix => t32 .add (.var 5) (.lit 16384)
  | .norm => .var 5
  | .mixR i => t32 .add (shrT (shareT i false) 4) (.lit 16384)
  | .normR i c => shrT (thirdT (shareT i c)) 4
  | .toNorm => .var 13
  | .toMix => t32 .add (.var 13) (.lit 16384)
  | .ofMix => t32 .add (shrT (.var 16) 6) (.lit 16384)
  | .ofNorm => shrT (.var 11) 5
/-- The splits of a launch, as the text reckons them. -/
def allT : Term := t32 .mulLo (shrT (t32 .add (.var 264) (.lit 63)) 6) (.lit 20)
def allT' : Term := t32 .mulLo (.var 6) (.lit 20)
def warpT : Term := t32 .shl (t32 .and (.var 3) (.lit 3)) (.lit 4)
def cellT : Term := t32 .or (t32 .mulLo (t32 .add warpT (shrT (.var 1) 2)) (.lit 24)) (t32 .and (t32 .shl (.var 1) (.lit 1)) (.lit 6))
/-- Norm's position. -/
def posT (c : Nat) : Nat → Term
  | 0 => t32 .add (.lit c) (t32 .shl (.var 1) (.lit 3))
  | m + 1 => t32 .add (posT c m) (.lit 256)
def pairT : Term := t32 .shl (.var 11) (.lit 1)
def lineT (v c m : Nat) : Term := t64 (.var v) (.binary (.shl 64) (t64 (wideT pairT (.lit 5120)) (.unary (.cvt 64 32 false) (posT c m))) (.lit 1))
def nextT : Term := .ternary .selp (.lit 10240) (.lit 0) (.binary (.setp .lt 32 false) (t32 .or pairT (.lit 1)) (.var 264))
def smallT : Term := .binary (.setp .lt 32 false) (t32 .add (.var 1) (.lit 4294967272)) (.lit 4294967280)
def Glo.term : Glo → Term
  | .count c => at64 (t64 (.var 392) (wideT c.term (.lit 128))) 0
  | .square => at64 (t64 (t64 (.var 328) (wideT (t32 .add warpT (.var 1)) (.lit 4))) (t64 (wideT (.var 9) (.lit 256)) (wideT allT' (.lit 6144)))) 0
  | .product h n => at64 (t64 (t64 (.var 328) (wideT (.var 9) (.lit 6144))) (wideT (if h = 0 then cellT else t32 .add cellT (.lit 192)) (.lit 4))) (32 * n)
  | .preSquare h => at64 (t64 (t64 (.var 328) (t64 (wideT (t32 .add (.var 9) allT) (.lit 256)) (wideT allT (.lit 6144)))) (wideT (if h = 0 then .var 1 else t32 .add (.var 1) (.lit 32)) (.lit 4))) 0
  | .squares => at64 (t64 (t64 (.var 328) (t64 (wideT (t32 .mulLo (shrT (.var 16) 6) (.lit 20)) (.lit 256)) (wideT allT' (.lit 6144)))) (wideT (t32 .add (t32 .shl (.var 1) (.lit 6)) (t32 .and (.var 16) (.lit 63))) (.lit 4))) 0
  | .products i => at64 (t64 (t64 (.var 328) (wideT (t32 .mulLo (shrT (.var 16) 6) (.lit 20)) (.lit 6144))) (wideT (.ternary (.madLo 32) (t32 .and (.var 16) (.lit 63)) (.lit 24) (t32 (.min · false) (.var 1) (.lit 23))) (.lit 4))) (6144 * i)
  | .base => at64 (t64 (.var 202) (wideT (.var 1) (.lit 4))) 0
  | .new => at64 (t64 (.ternary .selp (.var 204) (.ternary .selp (.var 206) (.var 208) smallT) (.binary (.setp .lt 32 false) (.var 1) (.lit 4)))
      (wideT (t32 .add (t32 .shl (.var 16) (.ternary .selp (.lit 2) (.lit 4) smallT)) (.ternary .selp (t32 .and (.var 1) (.lit 3)) (t32 .add (.var 1) (.lit 4294967288)) smallT)) (.lit 4))) 0
  | .y c m e two => let r := lineT 270 c m
    at64 (match two, e with
      | false, 0 => r | true, 0 => t64 r nextT
      | false, e => t64 r (.lit e)
      | true, 512 => t64 (t64 r nextT) (.lit 512)
      | true, e => t64 (t64 r (.lit e)) nextT) 0
  | .weight c m e => at64 (t64 (.var 266) (wideT (if e = 0 then posT c m else t32 .add (posT c m) (.lit (e / 2))) (.lit 2))) 0
  | .out c m two => at64 (lineT 272 c m) (if two then 10240 else 0)
  | .preSquares i => at64 (t64 (t64 (.var 328) (t64 (wideT (.ternary (.madLo 32) (shrT (.var 11) 5) (.lit 20) allT) (.lit 256)) (wideT allT (.lit 6144)))) (wideT (t32 .add (t32 .and pairT (.lit 62)) (.var 1)) (.lit 4))) (256 * i)

/-- Where a part of the hidden size begins, and how many times 256 positions it has. -/
def partAt (p : Nat) : Nat := if p = 0 then 0 else if p = 1 then 1536 else 3328
def partLen (p : Nat) : Nat := if p = 0 then 6 else 7
/-- The lines of a leg on a buffer: whether they write, of how many bytes, and which. -/
def Tag.heap : Tag → List (Bool × Nat × Glo)
  | .mix true => [(true, 4, .count .mix)]
  | .mixR c => (List.range c).map fun i => (true, 4, .count (.mixR i))
  | .norm true => [(true, 4, .count .norm)]
  | .normR c => (List.range c).flatMap fun i => [(true, 4, .count (.normR i false)), (true, 4, .count (.normR i true))]
  | .coef .. => [(true, 4, .preSquare 0), (true, 4, .preSquare 1), (true, 4, .count .toNorm)]
  | .drain w12 el _ h _ => (if h then [] else [(true, 4, .square)]) ++ (if w12 && el then [(true, 4, .count .toMix)] else []) ++ (List.range 2).flatMap fun h => (List.range 3).map fun n => (true, 8, .product h n)
  | .tok c _ => (false, 4, .count .ofMix) :: (if c < 3 then [(false, 4, .squares)] else []) ++ (if c < 4 then [(false, 4, .base)] else []) ++ (List.range 20).map fun i => (false, 4, .products i)
  | .tokE false _ => [(true, 4, .new)]
  | .tick p c => (false, 4, .count .ofNorm) :: (if c < 3 then (List.range 20).map fun i => (false, 4, .preSquares i) else []) ++
      (List.range (partLen p)).flatMap fun m => ([0, 1, 2].filter (fun e => Nat.blt (m + e) (partLen p))).flatMap (fun e' => let e := 512 * e'; [(false, 16, .y (partAt p) m e false), (false, 16, .y (partAt p) m e true), (false, 16, .weight (partAt p) m e)]) ++
        (true, 16, .out (partAt p) m false) :: if c % 2 = 0 then [(true, 16, .out (partAt p) m true)] else []
  | _ => []
/-- The check: which places in a buffer a leg may have. -/
def heapOk (t : Tag) : Place → Bool
  | .gl wr n a => t.heap.any fun x => wr == x.1 && Nat.beq n x.2.1 && decide (x.2.2.term = a)
  | .fill b _ _ .first => (match t with | .go 3 _ => true | _ => false) && decide (b = .pre ∨ b = .post ∨ b = .comb)
  | .fill b _ _ .next => (match t with | .coef true .. => true | _ => false) && decide (b = .pre ∨ b = .post ∨ b = .comb)
  | .fill b _ _ (.big k z) => (match t with | .res .. => true | _ => false) && decide (k < 4 ∧ (b = .residual ∧ z = true ∨ b = .x ∧ z = false))
  | .fill b _ _ (.wt k h) => (match t with | .fn .. => true | _ => false) && decide (k < 4 ∧ h < 2 ∧ b = .fn)
  | .save b _ (.big k z) => (match t with | .coef true .. => true | _ => false) && decide (k < 4 ∧ (b = .newResidual ∧ z = true ∨ b = .y ∧ z = false))
  | .save .. => false
  | .scale => (match t with | .tok c _ => decide (c < 4) | _ => false)
  | _ => true
set_option maxRecDepth 100000 in
theorem heap_ok : (Tag.all.all fun t => t.log.items.all fun it => match it.place with | some p => heapOk t p | none => false) = true := by decide +kernel
/-! ## In numbers -/

section
variable (u : Who) (a : Spot)
/-- The pair of a ticket's task. -/
abbrev pairOf : Nat := u.task a.tk / 3
def Which.word : Which → Nat
  | .mix => 16384 + u.head
  | .norm => u.head
  | .mixR i => 16384 + (u.head + 113664 * i) / 16
  | .normR i _ => (u.head + 113664 * i) / 24
  | .toNorm => a.d / 20
  | .toMix => 16384 + a.d / 20
  | .ofMix => 16384 + a.tok / 64
  | .ofNorm => pairOf u a / 32
def Glo.buf : Glo → Buf
  | .count _ => .counters
  | .square | .product .. | .preSquare _ | .squares | .products _ | .preSquares _ => .scratch
  | .base => .bases
  | .new => if u.l < 4 then .newPre else if u.l < 8 then .newPost else .newComb
  | .y .. | .out .. => .y
  | .weight .. => .weight
def Glo.off : Glo → Nat
  | .count c => 128 * c.word u a
  | .square => 122880 * u.tiles + 256 * a.d + 4 * (16 * (u.w % 4) + u.l)
  | .product h n => 6144 * a.d + 96 * (laneRow u.w u.l + 8 * h) + 8 * (u.l % 4) + 32 * n
  | .preSquare h => 128000 * u.tiles + 256 * a.d + 4 * (u.l + 32 * h)
  | .squares => 122880 * u.tiles + 256 * (20 * (a.tok / 64) + u.l) + 4 * (a.tok % 64)
  | .products i => 6144 * (20 * (a.tok / 64) + i) + 96 * (a.tok % 64) + 4 * min u.l 23
  | .base => 4 * u.l
  | .new => if u.l < 4 then 16 * a.tok + 4 * u.l else if u.l < 8 then 16 * a.tok + 4 * (u.l - 4) else 64 * a.tok + 4 * (u.l - 8)
  | .y c m e two => 10240 * (2 * pairOf u a + if two ∧ 2 * pairOf u a + 1 < u.rows then 1 else 0) + 2 * (c + 256 * m + 8 * u.l) + e
  | .weight c m e => 2 * (c + 256 * m + 8 * u.l) + e
  | .out c m two => 10240 * (2 * pairOf u a + if two then 1 else 0) + 2 * (c + 256 * m + 8 * u.l)
  | .preSquares i => 128000 * u.tiles + 256 * (20 * (pairOf u a / 32) + i) + 4 * (2 * (pairOf u a % 32) + u.l)

/-- What a line is known to have, for its term to be its byte. -/
def Glo.fits : Glo → Prop
  | .count c => match c with | .mixR i | .normR i _ => i < 4 | .toNorm | .toMix => a.d < 2 ^ 20 | .ofMix => a.tok < 2 ^ 20 | _ => True
  | .square => a.d < 2 ^ 20
  | .product h n => a.d < 2 ^ 20 ∧ h < 2 ∧ n < 3
  | .preSquare h => a.d < 2 ^ 20 ∧ h < 2
  | .squares | .products _ => a.tok < 2 ^ 20
  | .new => a.tok < 2 ^ 20 ∧ u.l < 24
  | .y c m e _ | .weight c m e => pairOf u a < 2 ^ 20 ∧ c < 5120 ∧ m < 8 ∧ e % 2 = 0 ∧ e < 5120
  | .out c m _ => pairOf u a < 2 ^ 20 ∧ c < 5120 ∧ m < 8
  | .preSquares _ => pairOf u a < 2 ^ 20
  | _ => True
end

section
variable {ρ : Valuation} {x y : Term}
theorem ev_lit {n : Nat} : (Term.lit n).eval ρ = n := rfl
theorem ev_var {n : Nat} : (Term.var n).eval ρ = ρ n := rfl
theorem ev_add {w : Nat} : (Term.binary (.add w) x y).eval ρ = (x.eval ρ + y.eval ρ) % 2 ^ w := rfl
theorem ev_mul : (t32 .mulLo x y).eval ρ = x.eval ρ * y.eval ρ % 2 ^ 32 := rfl
theorem ev_mad {z : Term} : (Term.ternary (.madLo 32) x y z).eval ρ = (x.eval ρ * y.eval ρ + z.eval ρ) % 2 ^ 32 := rfl
theorem ev_wide : (wideT x y).eval ρ = x.eval ρ % 2 ^ 32 * (y.eval ρ % 2 ^ 32) := by
  change ofInt 64 ((x.eval ρ % 2 ^ 32 * (y.eval ρ % 2 ^ 32) : Nat) : Int) = _
  exact ofInt_nat (Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_lt_of_lt (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))) (by decide))
theorem ev_shl {w k : Nat} (hk : k ≤ w ∧ k < 2 ^ 32) : (Term.binary (.shl w) x (.lit k)).eval ρ = x.eval ρ * 2 ^ k % 2 ^ w :=
  a_shl (by rw [ev_lit, Nat.mod_eq_of_lt hk.2]; exact congrArg _ (Nat.min_eq_left hk.1))
theorem ev_shr {k : Nat} (hk : k ≤ 32) : (shrT x k).eval ρ = x.eval ρ % 2 ^ 32 / 2 ^ k :=
  a_shr_div (by rw [ev_lit, Nat.mod_eq_of_lt (by omega)]; exact congrArg _ (Nat.min_eq_left hk))
theorem ev_at {n : Nat} : (at64 x n).eval ρ = (x.eval ρ + n) % 2 ^ 64 := by
  change ofInt 64 ((x.eval ρ : Int) + (n : Int)) = _
  rw [← Nat.cast_add, ofInt_natCast]
theorem ev_cvt : (Term.unary (.cvt 64 32 false) x).eval ρ = x.eval ρ % 2 ^ 32 := by
  change x.eval ρ % 2 ^ 32 % 2 ^ 64 = _; omega
theorem ev_low {k : Nat} (hk : k ≤ 32) : (t32 .and x (.lit (2 ^ k - 1))).eval ρ = x.eval ρ % 2 ^ k := a_low rfl hk
theorem ev_sel {z : Term} : (Term.ternary .selp x y z).eval ρ = if z.eval ρ = 0 then y.eval ρ else x.eval ρ := rfl
theorem ev_lt : (Term.binary (.setp .lt 32 false) x y).eval ρ = if x.eval ρ % 2 ^ 32 < y.eval ρ % 2 ^ 32 then 1 else 0 := by
  change AluOp.apply (.setp .lt 32 false) [x.eval ρ, y.eval ρ] = _
  rw [a_ltu]; rfl
theorem wide_is {v c : Nat} (hx : x.eval ρ = v) (hv : v < 2 ^ 32) (hc : c < 2 ^ 32) : (wideT x (.lit c)).eval ρ = v * c := by
  rw [ev_wide, hx, ev_lit, Nat.mod_eq_of_lt hv, Nat.mod_eq_of_lt hc]
theorem sum_is {v v' : Nat} (hx : x.eval ρ = v) (hy : y.eval ρ = v') (hv : v + v' < 2 ^ 64) : (t64 x y).eval ρ = v + v' := by rw [ev_add, hx, hy, Nat.mod_eq_of_lt hv]
theorem at_is {v n o : Nat} (hx : x.eval ρ = v) (hv : v + n = o) (ho : o < 2 ^ 64) : (at64 x n).eval ρ = o := by rw [ev_at, hx, hv, Nat.mod_eq_of_lt ho]
theorem ev_third (h : x.eval ρ < 2 ^ 32) : (thirdT x).eval ρ = 2 * x.eval ρ / 3 := by
  change ofInt 32 (((x.eval ρ % 2 ^ 32 : Nat) : Int) * ((2863311531 % 2 ^ 32 : Nat) : Int) / 2 ^ 32) = _
  rw [← Nat.cast_mul, show ((x.eval ρ % 2 ^ 32 * (2863311531 % 2 ^ 32) : Nat) : Int) / 2 ^ 32 = ((x.eval ρ % 2 ^ 32 * (2863311531 % 2 ^ 32) / 2 ^ 32 : Nat) : Int) by push_cast; rfl, ofInt_natCast]
  generalize x.eval ρ = n at h ⊢
  rw [Nat.mod_eq_of_lt h]
  have : n * (2863311531 % 2 ^ 32) / 2 ^ 32 = 2 * n / 3 := by omega
  rw [this]; omega
end

section
variable {u : Who} {a : Spot}
private theorem small_facts : ∀ L < 32, (L * 2 % 2 ^ 32) &&& 6 = 2 * (L % 4) ∧ ∀ w < 24, w &&& 3 = w % 4 ∧ (((16 * (w % 4) + L / 4) * 24) ||| (2 * (L % 4))) = (16 * (w % 4) + L / 4) * 24 + 2 * (L % 4) := by decide +kernel
theorem warpT_eval (hw : u.w < 24) : warpT.eval (u.low a) = 16 * (u.w % 4) := by
  unfold warpT
  rw [ev_shl (by norm_num), show (3 : Nat) = 2 ^ 2 - 1 from rfl, ev_low (by norm_num)]
  change u.w % 2 ^ 2 * 2 ^ 4 % 2 ^ 32 = _; omega
theorem cellT_eval (hw : u.w < 24) (hl : u.l < 32) : cellT.eval (u.low a) = laneRow u.w u.l * 24 + 2 * (u.l % 4) := by
  have h1 := (small_facts u.l hl).1
  have h2 := ((small_facts u.l hl).2 u.w hw).2
  have e1 : (t32 .and (t32 .shl (.var 1) (.lit 1)) (.lit 6)).eval (u.low a) = 2 * (u.l % 4) := by
    have e : (t32 .shl (.var 1) (.lit 1)).eval (u.low a) = u.l * 2 % 2 ^ 32 := ev_shl (by norm_num)
    change AluOp.apply (.and 32) [_, 6] = _
    rw [e, a_and (by rw [h1]; omega), h1]
  have e2 : (t32 .mulLo (t32 .add warpT (shrT (.var 1) 2)) (.lit 24)).eval (u.low a) = laneRow u.w u.l * 24 := by
    rw [ev_mul, ev_add, warpT_eval hw, ev_shr (by norm_num)]
    change (16 * (u.w % 4) + u.l % 2 ^ 32 / 2 ^ 2) % 2 ^ 32 * 24 % 2 ^ 32 = _
    simp only [laneRow]; omega
  change ((t32 .mulLo (t32 .add warpT (shrT (.var 1) 2)) (.lit 24)).eval (u.low a) ||| (t32 .and (t32 .shl (.var 1) (.lit 1)) (.lit 6)).eval (u.low a)) % 2 ^ 32 = _
  rw [e1, e2]
  simp only [laneRow]
  rw [h2]; omega
theorem posT_eval {c : Nat} (hc : c < 5120) (hl : u.l < 32) : ∀ {m : Nat}, m < 8 → (posT c m).eval (u.low a) = c + 256 * m + 8 * u.l
  | 0, _ => by
    unfold posT; rw [ev_add, ev_shl (by norm_num)]
    change (c + u.l * 2 ^ 3 % 2 ^ 32) % 2 ^ 32 = _; omega
  | m + 1, hm => by unfold posT; rw [ev_add, posT_eval hc hl (by omega), ev_lit]; omega
theorem pairT_eval (hr : pairOf u a < 2 ^ 20) : pairT.eval (u.low a) = 2 * pairOf u a := by
  unfold pairT; rw [ev_shl (by norm_num)]
  change pairOf u a * 2 ^ 1 % 2 ^ 32 = _; omega
theorem nextT_eval (hr : pairOf u a < 2 ^ 20) (hrow : u.rows ≤ 2 ^ 20) : nextT.eval (u.low a) = if 2 * pairOf u a + 1 < u.rows then 10240 else 0 := by
  have e : (t32 .or pairT (.lit 1)).eval (u.low a) = 2 * pairOf u a + 1 := by
    change (pairT.eval (u.low a) ||| 1) % 2 ^ 32 = _
    rw [pairT_eval hr, ← show 2 ^ 1 * pairOf u a + 1 = 2 * pairOf u a ||| 1 from Nat.two_pow_add_eq_or_of_lt (by norm_num) _]
    omega
  have e' : (Term.var 264).eval (u.low a) = u.rows := rfl
  unfold nextT; rw [ev_sel, ev_lt, e, e', ev_lit, ev_lit]
  split_ifs <;> omega
theorem allT_eval (hrow : u.rows ≤ 2 ^ 20) : allT.eval (u.low a) = 20 * u.tiles ∧ allT'.eval (u.low a) = 20 * u.tiles := by
  unfold allT allT'
  rw [ev_mul, ev_mul, ev_shr (by norm_num), ev_add]
  change (u.rows + 63) % 2 ^ 32 % 2 ^ 32 / 2 ^ 6 * 20 % 2 ^ 32 = _ ∧ u.tiles * 20 % 2 ^ 32 = _
  unfold Who.tiles; omega

/-- What the parameters' words are. -/
structure Words (k : Job) (u : Who) : Prop where
  rows : u.rows = k.rows
  counters : u.prm 392 = Buf.counters.addr k.ℓ
  scratch : u.prm 328 = Buf.scratch.addr k.ℓ
  bases : u.prm 202 = Buf.bases.addr k.ℓ
  newPre : u.prm 204 = Buf.newPre.addr k.ℓ
  newPost : u.prm 206 = Buf.newPost.addr k.ℓ
  newComb : u.prm 208 = Buf.newComb.addr k.ℓ
  weight : u.prm 266 = Buf.weight.addr k.ℓ
  y : u.prm 270 = Buf.y.addr k.ℓ
  out : u.prm 272 = Buf.y.addr k.ℓ

theorem shareT_eval (f : u.Fits) {i : Nat} (hi : i < 4) (c : Bool) : (shareT i c).eval (u.low a) = u.head + 113664 * i := by
  have hh : u.head < 2 ^ 20 := by have := f.b; have := f.w; have := f.l; simp only [Who.head, Who.tid]; omega
  have key : ∀ {i}, i < 4 → (shareT i false).eval (u.low a) = u.head + 113664 * i := by
    intro i
    induction i with
    | zero => intro _; rfl
    | succ i ih => intro hi; unfold shareT; rw [ev_add, ih (by omega), ev_lit]; omega
  cases c with
  | false => exact key hi
  | true =>
    cases i with
    | zero => rfl
    | succ i => unfold shareT; rw [ev_add, ev_lit]; change (u.head + _) % _ = _; omega

theorem Which.eval (f : u.Fits) {c : Which} (hc : (Glo.count c).fits u a) : c.term.eval (u.low a) = c.word u a := by
  have hh : u.head < 2 ^ 20 := by have := f.b; have := f.w; have := f.l; simp only [Who.head, Who.tid]; omega
  cases c <;> simp only [Glo.fits] at hc <;> simp only [Which.term, Which.word]
  case mix => rw [ev_add, ev_lit]; change (u.head + _) % _ = _; omega
  case norm => rfl
  case mixR i => rw [ev_add, ev_lit, ev_shr (by norm_num), shareT_eval f hc]; omega
  case normR i c =>
    have h := shareT_eval f hc c (a := a)
    rw [ev_shr (by norm_num), ev_third (by omega), h, Nat.mod_eq_of_lt (by omega)]; omega
  case toNorm => rfl
  case toMix => rw [ev_add, ev_lit]; change (a.d / 20 + _) % _ = _; omega
  case ofMix => rw [ev_add, ev_lit, ev_shr (by norm_num)]; change (a.tok % 2 ^ 32 / 2 ^ 6 + _) % _ = _; omega
  case ofNorm =>
    have : u.task a.tk < 2 ^ 32 := Nat.mod_lt _ (by norm_num)
    rw [ev_shr (by norm_num)]; change pairOf u a % 2 ^ 32 / 2 ^ 5 = _
    simp only [pairOf]; omega

theorem Glo.eval {k : Job} (h : Setup k) (P : Words k u) (f : u.Fits) {g : Glo} (hg : g.fits u a) {n : Nat} (hn : g.off u a + n ≤ (g.buf u).bytes k.rows) : g.term.eval (u.low a) = (g.buf u).addr k.ℓ + g.off u a := by
  have hrow := f.rows.2
  have hl := f.l
  have hw := f.w
  have hb := h.below (g.buf u)
  have hv : ∀ v, 200 ≤ v → u.low a v = u.prm v := fun v hv => by obtain ⟨m, rfl⟩ : ∃ m, v = m + 19 := ⟨v - 19, by omega⟩; rfl
  have hall := allT_eval hrow (a := a)
  have hM : u.tiles ≤ 2 ^ 14 := by unfold Who.tiles; omega
  have v1 : (Term.var 1).eval (u.low a) = u.l := rfl
  have v9 : (Term.var 9).eval (u.low a) = a.d := rfl
  have v16 : (Term.var 16).eval (u.low a) = a.tok := rfl
  generalize hB : (g.buf u).addr k.ℓ = A at hb ⊢
  have par : ∀ {v : Nat} {b : Buf}, 200 ≤ v → u.prm v = b.addr k.ℓ → g.buf u = b → (Term.var v).eval (u.low a) = A := fun h1 h2 h3 => by rw [ev_var, hv _ h1, h2, ← h3, hB]
  have hA : A + g.off u a < 2 ^ 64 := by omega
  clear hb hB
  cases g <;> simp only [Glo.fits] at hg <;> unfold Glo.term
  case count c =>
    have h1 := Which.eval f hg
    simp only [Glo.off, Glo.buf, Buf.bytes] at hn hA ⊢
    exact at_is (sum_is (par (by norm_num) P.counters rfl) (wide_is h1 (by omega) (by norm_num)) (by omega)) (by omega) hA
  case square =>
    have h1 : (t32 .add warpT (.var 1)).eval (u.low a) = 16 * (u.w % 4) + u.l := by rw [ev_add, warpT_eval hw, v1]; omega
    simp only [Glo.off] at hn hA ⊢
    exact at_is (sum_is (sum_is (par (by norm_num) P.scratch rfl) (wide_is h1 (by omega) (by norm_num)) (by omega)) (sum_is (wide_is v9 (by omega) (by norm_num)) (wide_is hall.2 (by omega) (by norm_num)) (by omega)) (by omega)) (by omega) hA
  case product h' n' =>
    have hc := cellT_eval hw hl (a := a)
    have e : (if h' = 0 then cellT else t32 .add cellT (.lit 192)).eval (u.low a) = 24 * (laneRow u.w u.l + 8 * h') + 2 * (u.l % 4) := by
      split
      · rw [hc]; subst_vars; omega
      · rw [ev_add, hc, ev_lit]; simp only [laneRow]; omega
    have hr : laneRow u.w u.l < 64 := by simp only [laneRow]; omega
    simp only [Glo.off] at hn hA ⊢
    generalize laneRow u.w u.l = r at *
    exact at_is (sum_is (sum_is (par (by norm_num) P.scratch rfl) (wide_is v9 (by omega) (by norm_num)) (by omega)) (wide_is e (by omega) (by norm_num)) (by omega)) (by omega) hA
  case preSquare h' =>
    have e : (if h' = 0 then Term.var 1 else t32 .add (.var 1) (.lit 32)).eval (u.low a) = u.l + 32 * h' := by
      split
      · rw [v1]; subst_vars; omega
      · rw [ev_add, v1, ev_lit]; omega
    have e1 : (t32 .add (.var 9) allT).eval (u.low a) = a.d + 20 * u.tiles := by rw [ev_add, hall.1, v9]; omega
    simp only [Glo.off] at hn hA ⊢
    exact at_is (sum_is (sum_is (par (by norm_num) P.scratch rfl) (sum_is (wide_is e1 (by omega) (by norm_num)) (wide_is hall.1 (by omega) (by norm_num)) (by omega)) (by omega)) (wide_is e (by omega) (by norm_num)) (by omega)) (by omega) hA
  case squares =>
    have e : (t32 .add (t32 .shl (.var 1) (.lit 6)) (t32 .and (.var 16) (.lit 63))).eval (u.low a) = 64 * u.l + a.tok % 64 := by
      rw [ev_add, ev_shl (by norm_num), show (63 : Nat) = 2 ^ 6 - 1 from rfl, ev_low (by norm_num), v1, v16]; omega
    have e1 : (t32 .mulLo (shrT (.var 16) 6) (.lit 20)).eval (u.low a) = a.tok / 64 * 20 := by rw [ev_mul, ev_shr (by norm_num), v16, ev_lit]; omega
    simp only [Glo.off] at hn hA ⊢
    exact at_is (sum_is (sum_is (par (by norm_num) P.scratch rfl) (sum_is (wide_is e1 (by omega) (by norm_num)) (wide_is hall.2 (by omega) (by norm_num)) (by omega)) (by omega)) (wide_is e (by omega) (by norm_num)) (by omega)) (by omega) hA
  case products i =>
    have e : (t32 (.min · false) (.var 1) (.lit 23)).eval (u.low a) = min u.l 23 := by
      change AluOp.apply (.min 32 false) [u.l, 23] = _
      rw [a_min (by omega) (by norm_num)]; exact Nat.min_comm _ _
    have e1 : (t32 .mulLo (shrT (.var 16) 6) (.lit 20)).eval (u.low a) = a.tok / 64 * 20 := by rw [ev_mul, ev_shr (by norm_num), v16, ev_lit]; omega
    have e2 : (Term.ternary (.madLo 32) (t32 .and (.var 16) (.lit 63)) (.lit 24) (t32 (.min · false) (.var 1) (.lit 23))).eval (u.low a) = a.tok % 64 * 24 + min u.l 23 := by
      rw [ev_mad, e, show (63 : Nat) = 2 ^ 6 - 1 from rfl, ev_low (by norm_num), v16, ev_lit]; omega
    simp only [Glo.off] at hn hA ⊢
    exact at_is (sum_is (sum_is (par (by norm_num) P.scratch rfl) (wide_is e1 (by omega) (by norm_num)) (by omega)) (wide_is e2 (by omega) (by norm_num)) (by omega)) (by omega) hA
  case base =>
    simp only [Glo.off] at hn hA ⊢
    exact at_is (sum_is (par (by norm_num) P.bases rfl) (wide_is v1 (by omega) (by norm_num)) (by omega)) (by omega) hA
  case new =>
    have e1 : smallT.eval (u.low a) = if u.l < 8 then 1 else 0 := by
      unfold smallT; rw [ev_lt, ev_add, v1, ev_lit, ev_lit]; split_ifs <;> omega
    have e2 : (Term.binary (.setp .lt 32 false) (.var 1) (.lit 4)).eval (u.low a) = if u.l < 4 then 1 else 0 := by
      rw [ev_lt, v1, ev_lit]; split_ifs <;> omega
    have e3 : (t32 .shl (.var 16) (.ternary .selp (.lit 2) (.lit 4) smallT)).eval (u.low a) = if u.l < 8 then 4 * a.tok else 16 * a.tok := by
      have : (Term.ternary .selp (.lit 2) (.lit 4) smallT).eval (u.low a) = if u.l < 8 then 2 else 4 := by rw [ev_sel, e1]; split_ifs <;> simp_all [ev_lit]
      change AluOp.apply (.shl 32) [a.tok, _] = _
      rw [this]; split
      · rw [a_shl (P := 4) (by decide)]; omega
      · rw [a_shl (P := 16) (by decide)]; omega
    have e4 : (t32 .and (.var 1) (.lit 3)).eval (u.low a) = u.l % 4 := by rw [show (3 : Nat) = 2 ^ 2 - 1 from rfl, ev_low (by norm_num), v1]; omega
    have e5 : (t32 .add (t32 .shl (.var 16) (.ternary .selp (.lit 2) (.lit 4) smallT)) (.ternary .selp (t32 .and (.var 1) (.lit 3)) (t32 .add (.var 1) (.lit 4294967288)) smallT)).eval (u.low a) =
        if u.l < 8 then 4 * a.tok + u.l % 4 else 16 * a.tok + (u.l - 8) := by
      rw [ev_add, e3, ev_sel, e1, e4, ev_add, v1, ev_lit]
      by_cases h8 : u.l < 8
      · simp only [h8, ite_true, one_ne_zero, ite_false]; omega
      · simp only [h8, ite_true, ite_false]; omega
    have e6 : (Term.ternary .selp (.var 204) (.ternary .selp (.var 206) (.var 208) smallT) (.binary (.setp .lt 32 false) (.var 1) (.lit 4))).eval (u.low a) = A := by
      rw [ev_sel, ev_sel, e1, e2]
      by_cases h4 : u.l < 4
      · simp only [h4, ite_true, one_ne_zero, ite_false]; exact par (by norm_num) P.newPre (by simp [Glo.buf, h4])
      by_cases h8 : u.l < 8
      · simp only [h4, h8, ite_true, one_ne_zero, ite_false]; exact par (by norm_num) P.newPost (by simp [Glo.buf, h4, h8])
      · simp only [h4, h8, ite_true, ite_false]; exact par (by norm_num) P.newComb (by simp [Glo.buf, h4, h8])
    have hs : (if u.l < 8 then 4 * a.tok + u.l % 4 else 16 * a.tok + (u.l - 8)) * 4 = Glo.new.off u a := by simp only [Glo.off]; split_ifs <;> omega
    exact at_is (sum_is e6 (wide_is e5 (by split_ifs <;> omega) (by norm_num)) (by rw [hs]; exact hA)) (by rw [hs]; rfl) hA
  case preSquares i =>
    have e : (t32 .add (t32 .and pairT (.lit 62)) (.var 1)).eval (u.low a) = 2 * (pairOf u a % 32) + u.l := by
      have h1 : (t32 .and pairT (.lit 62)).eval (u.low a) = 2 * (pairOf u a % 32) := by
        change (pairT.eval (u.low a) &&& 62) % 2 ^ 32 = _
        rw [pairT_eval hg]
        have h2 : (2 * pairOf u a &&& 62) / 2 ^ 1 = 2 * pairOf u a / 2 ^ 1 &&& 62 / 2 ^ 1 := Nat.and_div_two_pow
        have h3 : (2 * pairOf u a &&& 62) % 2 ^ 1 = 2 * pairOf u a % 2 ^ 1 &&& 62 % 2 ^ 1 := Nat.and_mod_two_pow
        rw [show 62 / 2 ^ 1 = 2 ^ 5 - 1 from by norm_num, Nat.and_two_pow_sub_one_eq_mod] at h2
        rw [show 62 % 2 ^ 1 = 0 from by norm_num, Nat.and_zero] at h3
        omega
      rw [ev_add, h1, v1]; omega
    have e1 : (Term.ternary (.madLo 32) (shrT (.var 11) 5) (.lit 20) allT).eval (u.low a) = pairOf u a / 32 * 20 + 20 * u.tiles := by
      rw [ev_mad, ev_shr (by norm_num), hall.1, ev_lit]; change (pairOf u a % 2 ^ 32 / 2 ^ 5 * 20 + _) % _ = _; omega
    simp only [Glo.off] at hn hA ⊢
    exact at_is (sum_is (sum_is (par (by norm_num) P.scratch rfl) (sum_is (wide_is e1 (by omega) (by norm_num)) (wide_is hall.1 (by omega) (by norm_num)) (by omega)) (by omega)) (wide_is e (by omega) (by norm_num)) (by omega)) (by omega) hA
  case weight c m e =>
    have e1 : (if e = 0 then posT c m else t32 .add (posT c m) (.lit (e / 2))).eval (u.low a) = c + 256 * m + 8 * u.l + e / 2 := by
      split
      · rw [posT_eval hg.2.1 hl hg.2.2.1]; omega
      · rw [ev_add, posT_eval hg.2.1 hl hg.2.2.1, ev_lit]; omega
    simp only [Glo.off] at hn hA ⊢
    exact at_is (sum_is (par (by norm_num) P.weight rfl) (wide_is e1 (by omega) (by norm_num)) (by omega)) (by omega) hA
  all_goals
    have hline : ∀ {v c m : Nat}, (Term.var v).eval (u.low a) = A → c < 5120 → m < 8 → pairOf u a < 2 ^ 20 → A + 2 * (2 * pairOf u a * 5120 + (c + 256 * m + 8 * u.l)) < 2 ^ 64 → (lineT v c m).eval (u.low a) = A + 2 * (2 * pairOf u a * 5120 + (c + 256 * m + 8 * u.l)) := by
      intro v c m h1 h2 h3 h4 h5
      have h6 : (Term.unary (.cvt 64 32 false) (posT c m)).eval (u.low a) = c + 256 * m + 8 * u.l := by rw [ev_cvt, posT_eval h2 hl h3]; omega
      refine sum_is h1 ?_ h5
      rw [ev_shl (by norm_num), sum_is (wide_is (pairT_eval h4) (by omega) (by norm_num)) h6 (by omega)]; omega
  case y c m e two =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := hg
    have hN := nextT_eval h1 hrow (a := a)
    have hoff : (Glo.y c m e two).off u a = 2 * (2 * pairOf u a * 5120 + (c + 256 * m + 8 * u.l)) + (if two then if 2 * pairOf u a + 1 < u.rows then 10240 else 0 else 0) + e := by
      simp only [Glo.off]; cases two
      · simp only [Bool.false_eq_true, false_and, ite_false]; omega
      · simp only [true_and, ite_true]; split_ifs <;> omega
    rw [hoff] at hA ⊢
    generalize hz : (if 2 * pairOf u a + 1 < u.rows then 10240 else 0) = z at *
    have hL := hline (v := 270) (par (by norm_num) P.y rfl) h2 h3 h1 (by omega)
    dsimp only
    split <;> simp only [ite_true, ite_false, Bool.false_eq_true] at hA ⊢
    · exact at_is hL (by omega) (by omega)
    · exact at_is (sum_is hL hN (by omega)) (by omega) (by omega)
    · exact at_is (sum_is hL ev_lit (by omega)) (by omega) (by omega)
    · clear h4 h5 hoff hn par
      generalize (512 : Nat) = z' at hA ⊢
      exact at_is (sum_is (sum_is hL hN (by omega)) ev_lit (by omega)) (by omega) (by omega)
    · exact at_is (sum_is (sum_is hL ev_lit (by omega)) hN (by omega)) (by omega) (by omega)
  case out c m two =>
    obtain ⟨h1, h2, h3⟩ := hg
    have hoff : (Glo.out c m two).off u a = 2 * (2 * pairOf u a * 5120 + (c + 256 * m + 8 * u.l)) + if two then 10240 else 0 := by
      simp only [Glo.off]; cases two
      · simp only [Bool.false_eq_true, ite_false]; omega
      · simp only [ite_true]; omega
    rw [hoff] at hA ⊢
    exact at_is (hline (par (by norm_num) P.out rfl) h2 h3 h1 (by omega)) (by omega) hA
end
end Lachesis.MegaMhc
