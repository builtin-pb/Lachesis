import Kernels.MegaMhc.Course

/-! # What a leg owes of the numbers it is given

A path owes that its guards went as they were told. Those that go by a thread's place, the sizes and the counts are so in every leg of its route (`Who.static`). The others are of the numbers that a leg hears (`Owe.heard`): the parameters, the elected lane, the block's two words. -/

namespace Lachesis.MegaMhc
open Front Flow

/-- What a step is taken to have left. -/
def Owe.heard : Owe → Bool
  | .same (.var v) _ => Nat.ble 1000 v
  | _ => false

namespace Says
abbrev v (n : Nat) : Term := .var n
abbrev n (k : Nat) : Term := .lit k
abbrev add (a b : Term) : Term := .binary (.add 32) a b
abbrev mul (a b : Term) : Term := .binary (.mulLo 32) a b
abbrev hi (a b : Term) : Term := .binary (.mulHi 32 false) a b
abbrev shr (a : Term) (k : Nat) : Term := .binary (.shr 32 false) a (.lit k)
abbrev shl (a : Term) (k : Nat) : Term := .binary (.shl 32) a (.lit k)
abbrev and (a b : Term) : Term := .binary (.and 32) a b
abbrev test (c : Cmp) (a b : Term) : Term := .binary (.setp c 32 false) a b
abbrev tiles : Term := shr (add (v 264) (n 63)) 6
abbrev todo : Term := mul (shr (add (v 264) (n 1)) 1) (n 3)
/-- One less than how many of `x` are a thread's, as the preparing loops reckon it. -/
abbrev past (x : Nat) : Term := add (.binary (.sub 32) (.binary (.max 32 false) (v x) (add (v 5) (n 113664))) (v 2)) (n 4294853632)
abbrev odd (x : Nat) : Term := .ternary .selp (n 1) (n 0) (test .ne (past x) (mul (v 0) (n 148)))
abbrev count (x : Nat) : Term := add (hi (shr (.binary (.sub 32) (past x) (add (mul (v 0) (n 148)) (odd x))) 10) (n 38693400)) (odd x)
/-- Whether a split is the last, and its tile and its place there. -/
def ends (last : Bool) : List Owe :=
  [.same (shr (hi (v 9) (n 3435973837)) 4) (v 13), .same (.binary (.sub 32) (v 9) (mul (v 13) (n 20))) (v 14), .way (test .lt (add (v 9) (n 148)) (mul (v 6) (n 20))) (!last),
    .way (test .lt (add (v 9) (n 148)) (mul tiles (n 20))) (!last), .way (.unary (.not 1) (.binary (.and 1) (n 1) (test .lt (add (v 9) (n 148)) (mul tiles (n 20))))) last]
def loop (x c : Nat) : List Owe := .way (test .ge (v 5) (v x)) (decide (c = 0)) :: if c = 0 then [] else [.same (count x) (n (c - 1))]
def fetch : List Owe := [.same (.ternary (.madLo 32) (shr (v 15) 2) (n 592) (add (and (v 15) (n 3)) (shl (v 2) 2))) (v 10)]
end Says
open Says

/-- What a leg's guards say, by its name. -/
def Tag.conds : Tag → List Owe
  | .first w _ => [.same tiles (v 6), .same (shr (add (v 264) (n 3)) 2) (v 7), .same (add (mul (v 0) (n 148)) (v 2)) (v 5), .way (.binary (.setp .gt 32 true) (v 3) (n 1)) (decide (1 < w))] ++
      (List.range 4).map fun k => .way (test .eq (v 3) (n k)) (decide (w = k))
  | .mix on => loop 6 (bif on then 1 else 0)
  | .mixR c => loop 7 c
  | .norm on => .same (shr (.ternary (.madLo 32) (shr (add (v 264) (n 1)) 1) (n 3) (n 3)) 2) (v 8) :: loop 6 (bif on then 1 else 0)
  | .normR c => loop 8 c ++ [.way (test .lt (add (v 5) (n 454656)) (v 8)) false]
  | .go r z => [.way (test .gt (v 3) (n 3)) (decide (3 < r)), .way (test .eq (v 3) (n 0)) (decide (r = 0)), .way (test .eq (v 3) (n 1)) (decide (r = 1)), .way (test .ne (v 3) (n 2)) (decide (r ≠ 2)),
        .way (test .gt (v 3) (n 11)) (decide (r = 4 ∨ r = 7 ∨ r = 8)), .way (test .gt (v 3) (n 15)) (decide (r = 7 ∨ r = 8)), .way (test .gt (v 3) (n 19)) (decide (r = 8))] ++
      (if r = 5 ∨ r = 6 then [.way (test .gt (v 3) (n 7)) (decide (r = 6))] else []) ++
      (if r < 2 then if z < 2 then [.way (.binary (.or 1) (n 0) (test .ge (v 2) (mul (v 6) (n 20)))) (decide (z = 1))] else [.way (.binary (.or 1) (n 1) (test .ge (v 2) (mul (v 6) (n 20)))) true]
      else if r < 7 then [.way (test .ge (v 2) (mul (v 6) (n 20))) (decide (z = if r = 3 then 2 else 1))]
      else if r = 7 then [.same (add (add (v 3) (shl (v 2) 2)) (n 4294967280)) (v 16), .way (test .ge (v 16) (v 264)) (decide (z = 1))] else [])
  | .res _ last | .fn last | .mulE _ _ last | .coef _ last _ => ends last
  | .drain a _ _ h last => .way (test .gt (v 1) (n 15)) h :: .way (test .ne (and (v 3) (n 3)) (n 0)) (!a) :: ends last
  | .postE _ _ _ h last => .way (test .ne (and (v 1) (n 3)) (n 0)) h :: ends last
  | .tok c one => [.way (test .gt (v 1) (n 3)) (decide (0 < c)), .way (test .gt (v 1) (n 7)) (decide (1 < c)), .way (test .gt (v 1) (n 19)) (decide (2 < c)), .way (test .gt (v 1) (n 23)) (decide (3 < c)),
      .way (test .lt (v 214) (n 2)) one]
  | .pass last => [.way (test .ne (add (v 17) (n 1)) (v 214)) (!last)]
  | .tokE h last => [.way (test .gt (v 1) (n 23)) h, .way (test .lt (add (v 16) (n 592)) (v 264)) (!last)]
  | .out => sides true ++ [.way (test .ne (v 3) (n 3)) true]
  | .out3 => sides true ++ [.way (test .ne (v 3) (n 3)) false]
  | .outN => sides false ++ [.way (test .ge (shl (v 2) 2) todo) true, .way (test .ne (v 3) (n 3)) true]
  | .goN => sides false ++ [.way (test .ge (shl (v 2) 2) todo) false]
  | .fin => [.way (test .ne (v 3) (n 3)) true]
  | .tick p c => fetch ++ [.way (test .ne (v 1) (n 0)) (decide (1 < c)), .way (test .ge (v 10) todo) false, .same (shr (hi (v 10) (n 2863311531)) 1) (v 11), .same (.binary (.sub 32) (v 10) (mul (v 11) (n 3))) (n p),
      .same (and (hi (v 10) (n 2863311531)) (n 4294967294)) (shl (v 11) 1), .same (shr (hi (v 10) (n 2863311531)) 6) (shr (v 11) 5),
      .way (.binary (.or 1) (test .gt (v 1) (n 1)) (test .ge (add (shl (v 11) 1) (v 1)) (v 264))) (decide (2 < c)), .way (test .ge (.binary (.or 32) (shl (v 11) 1) (n 1)) (v 264)) (decide (c = 1 ∨ c = 3))]
  | .tickEnd z => fetch ++ [.way (test .ne (v 1) (n 0)) (!z), .way (test .ge (v 10) todo) true]
  | _ => []
where sides (on : Bool) : List Owe := [.way (.binary (.and 1) (test .gt (add (v 3) (n 4294967292)) (n 7)) (test .ne (and (v 3) (n 4294967292)) (n 20))) on]

def Owe.given : Owe → Bool
  | .way t _ => t.given
  | .same t u => t.given && u.given

set_option maxRecDepth 100000 in
private theorem conds_all : (Tag.all.all fun t => t.log.owes.all fun w => w.2.heard || t.conds.any fun c => decide (w.2 = c) && w.2.given) = true := by decide +kernel

theorem Owe.holds_given {ρ σ : Valuation} (h : ∀ v, sure v = true → ρ v = σ v) : ∀ {w : Owe}, w.given = true → (w.holds ρ ↔ w.holds σ)
  | .way t _, hg => by simp only [Owe.holds, Term.eval_given h hg]
  | .same t u, hg => by
    obtain ⟨h1, h2⟩ := Bool.and_eq_true_iff.1 hg
    simp only [Owe.holds, Term.eval_given h h1, Term.eval_given h h2]

/-! ## Reckoning -/
section
variable {p : Prop} [Decidable p]
theorem ind_way : (ind p != 0) = decide p := by by_cases h : p <;> simp [ind, h]
theorem or_zero : AluOp.apply (.or 1) [0, ind p] = ind p := by by_cases h : p <;> simp [ind, h, AluOp.apply]
theorem or_one : AluOp.apply (.or 1) [1, ind p] = 1 := by by_cases h : p <;> simp [ind, h, AluOp.apply]
theorem and_one : AluOp.apply (.and 1) [1, ind p] = ind p := by by_cases h : p <;> simp [ind, h, AluOp.apply]
theorem a_hi {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : AluOp.apply (.mulHi 32 false) [x, y] = x * y / 2 ^ 32 := by
  have h : x * y / 2 ^ 32 < 2 ^ 32 := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    exact Nat.mul_lt_mul_of_lt_of_lt hx hy
  have := a_wide hx hy
  change ofInt 32 (product 32 false x y / 2 ^ 32) = _
  have hp : product 32 false x y = ((x * y : Nat) : Int) := by
    simp only [product, Bool.false_eq_true, ite_false, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  rw [hp]; exact_mod_cast ofInt_nat h
theorem a_max {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : AluOp.apply (.max 32 false) [x, y] = max x y := by
  change (if decide (((y % 2 ^ 32 : Nat) : Int) > ((x % 2 ^ 32 : Nat) : Int)) = true then y % 2 ^ 32 else x % 2 ^ 32) = _
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  simp only [decide_eq_true_eq, gt_iff_lt, Int.ofNat_lt]
  split <;> omega
private theorem eleven : ∀ z < 1024, z * 38693400 / 2 ^ 32 = z / 111 := by decide +kernel
theorem twenty {x : Nat} (hx : x < 2 ^ 32) : AluOp.apply (.mulHi 32 false) [x, 3435973837] % 2 ^ 32 / 16 = x / 20 := by
  have h : x * 3435973837 = 2 ^ 36 * (x / 20) + (4 * (x / 20) + x % 20 * 3435973837) := by omega
  have hl : 4 * (x / 20) + x % 20 * 3435973837 < 2 ^ 36 := by omega
  have h' : x * 3435973837 / 2 ^ 36 = x / 20 := by rw [h, Nat.mul_add_div (by decide), Nat.div_eq_of_lt hl]; rfl
  have h2 : x * 3435973837 / 2 ^ 32 < 2 ^ 32 := by omega
  rw [a_hi hx (by decide), Nat.mod_eq_of_lt h2, Nat.div_div_eq_div_mul]; exact h'
theorem third {x : Nat} (hx : x < 2 ^ 32) : AluOp.apply (.mulHi 32 false) [x, 2863311531] = x / 3 * 2 + x % 3 / 2 := by
  have h : x * 2863311531 = 2 ^ 33 * (x / 3) + (x / 3 + x % 3 * 2863311531) := by omega
  rw [a_hi hx (by decide), h]
  have := Nat.mod_lt x (show 0 < 3 by decide)
  generalize x % 3 = r at *
  generalize hq : x / 3 = q at *
  have : q < 2 ^ 31 := by omega
  interval_cases r <;> omega
theorem a_even {x : Nat} (hx : x < 2 ^ 32) : AluOp.apply (.and 32) [x, 4294967294] = x / 2 * 2 := by
  rw [a_and (Nat.lt_of_le_of_lt Nat.and_le_left hx)]
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, show (4294967294 : Nat) = 2 * (2 ^ 31 - 1) from rfl, Nat.mul_comm _ 2]
  cases i with
  | zero => simp [Nat.testBit_zero]
  | succ i =>
    rw [Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ, Nat.mul_div_cancel_left _ (by decide), Nat.mul_div_cancel_left _ (by decide), Nat.testBit_two_pow_sub_one]
    by_cases h : i < 31
    · simp [h]
    · simp only [h, decide_false, Bool.and_false]
      exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by omega) (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt h)))).symm
theorem a_odd {x : Nat} (hx : x < 2 ^ 31) : AluOp.apply (.or 32) [x * 2, 1] = x * 2 + 1 := by
  have : x * 2 ||| 1 = x * 2 + 1 := by rw [Nat.mul_comm]; exact (Nat.two_pow_add_eq_or_of_lt (i := 1) (by decide) x).symm
  change (x * 2 ||| 1) % 2 ^ 32 = _
  rw [this, Nat.mod_eq_of_lt (by omega)]
end

/-- Reckons the terms of a condition, down to what `omega` knows. -/
macro "reckon" : tactic => `(tactic| simp only [Owe.holds, Term.eval, a_add, a_mul, a_mad, a_geu, a_gtu, a_ltu, a_eq, a_ne, ind_way, ind_or, ind_and, ind_not, or_zero, or_one, and_one,
  a_shl (show 2 ^ Nat.min (2 % 2 ^ 32) 32 = 4 from rfl), a_shl (show 2 ^ Nat.min (1 % 2 ^ 32) 32 = 2 from rfl), a_shr_div (show 2 ^ Nat.min (1 % 2 ^ 32) 32 = 2 from rfl), a_shr_div (show 2 ^ Nat.min (2 % 2 ^ 32) 32 = 4 from rfl),
  a_shr_div (show 2 ^ Nat.min (4 % 2 ^ 32) 32 = 16 from rfl), a_shr_div (show 2 ^ Nat.min (5 % 2 ^ 32) 32 = 32 from rfl), a_shr_div (show 2 ^ Nat.min (6 % 2 ^ 32) 32 = 64 from rfl), a_shr_div (show 2 ^ Nat.min (10 % 2 ^ 32) 32 = 1024 from rfl),
  a_low (show 3 = 2 ^ 2 - 1 from rfl) (show 2 ≤ 32 by decide)])

/-- Leaves out the wrapping where nothing wraps. -/
macro "unwrap" : tactic => `(tactic| simp (disch := omega) only [Nat.mod_eq_of_lt])

namespace Who
variable {u : Who} {s : Spot}

theorem ends_ok (f : Fits u) {q : Nat} (hd : s.d = u.b + 148 * q) (hq : q < u.splits) : ∀ w ∈ ends (u.last q), w.holds (u.low s) := by
  have h3 := f.rows
  have h7 : u.tiles = (u.rows + 63) / 64 := rfl
  have h6 : u.splits = (20 * u.tiles + 147 - u.b) / 148 := rfl
  have h1 : s.d < 20 * u.tiles := by omega
  have h5 : u.last q = decide (¬s.d + 148 < u.tiles * 20) := decide_eq_decide.2 (by omega)
  clear h6 hq hd
  have m1 : (s.d + 148) % 2 ^ 32 % 2 ^ 32 = s.d + 148 := by omega
  have m2 : u.tiles * 20 % 2 ^ 32 % 2 ^ 32 = u.tiles * 20 := by omega
  have m3 : (u.rows + 63) % 2 ^ 32 % 2 ^ 32 = u.rows + 63 := by omega
  have e9 : u.low s 9 = s.d := rfl
  have e6 : u.low s 6 = u.tiles := rfl
  have e13 : u.low s 13 = s.d / 20 := rfl
  have e14 : u.low s 14 = s.d % 20 := rfl
  have e264 : u.low s 264 = u.rows := rfl
  intro w hw
  simp only [ends, List.mem_cons, List.not_mem_nil, or_false] at hw
  rw [h5] at hw
  rcases hw with rfl | rfl | rfl | rfl | rfl
  · reckon; rw [e9, e13, twenty (by omega)]
  · reckon; rw [e9, e13, e14, Nat.mod_eq_of_lt (by omega), a_sub_nat (by omega) (by omega)]; omega
  · reckon; simp only [e9, e6, ← decide_not, m1, m2, Decidable.not_not]
  · reckon; simp only [e9, e264, ← decide_not, m1, m2, m3, ← h7, Decidable.not_not]
  · reckon; simp only [e9, e264, m1, m2, m3, ← h7]

theorem loop_ok (f : Fits u) {x n c : Nat} (hx : u.low s x = n) (hn : n ≤ 454656) (hc : c = u.shares n) : ∀ w ∈ loop x c, w.holds (u.low s) := by
  have h1 := f.b; have h2 := f.w; have h3 := f.l
  have e5 : u.low s 5 = u.head := rfl
  have e2 : u.low s 2 = u.b := rfl
  have e0 : u.low s 0 = u.tid := rfl
  have hh : u.head = 148 * u.tid + u.b := rfl
  have ht : u.tid = 32 * u.w + u.l := rfl
  have hs : c = (n + 113663 - u.head) / 113664 := hc
  intro w hw
  rcases List.mem_cons.1 hw with rfl | hw
  · reckon; rw [e5, hx, decide_eq_decide]; omega
  split at hw
  · cases hw
  · next h0 =>
    cases List.mem_singleton.1 hw
    generalize u.tid = t at *
    generalize u.head = h at *
    have hlt : h < n := by omega
    reckon
    rw [e5, e2, e0, hx, Nat.mod_eq_of_lt (show h + 113664 < 2 ^ 32 by omega)]
    rw [a_max (by omega) (by omega), a_sub_nat (x := max n (h + 113664)) (y := u.b) (by omega) (by omega)]
    obtain ⟨X, hX⟩ : ∃ X, (max n (h + 113664) - u.b + 4294853632) % 2 ^ 32 = X := ⟨_, rfl⟩
    have hy : X = max n (h + 113664) - u.b - 113664 := by omega
    have m1 : t * 148 % 2 ^ 32 = t * 148 := by omega
    have m2 : (t * 148 + 1) % 2 ^ 32 = t * 148 + 1 := by omega
    have m3 : X % 2 ^ 32 = X := by omega
    rw [hX, m1, m1, m3]
    clear hX
    by_cases hb : n ≤ h + 113664
    · have : X = t * 148 := by omega
      subst this
      rw [ind_zero (by simp), show AluOp.apply .selp [1, 0, 0] = 0 from rfl]
      rw [show (t * 148 + 0) % 2 ^ 32 = t * 148 from m1, a_sub_nat (Nat.le_refl _) (by omega), Nat.sub_self, a_hi (by decide) (by decide)]
      omega
    · have hn : ¬X = t * 148 := by omega
      rw [ind_one hn, show AluOp.apply .selp [1, 0, 1] = 1 from rfl, m2, a_sub_nat (by omega) (by omega)]
      obtain ⟨Y, hY⟩ : ∃ Y, X - (t * 148 + 1) = Y := ⟨_, rfl⟩
      have : Y < 2 ^ 20 := by omega
      rw [hY, a_hi (by omega) (by decide), Nat.mod_eq_of_lt (show Y < 2 ^ 32 by omega), eleven _ (by omega)]
      have : Y = n - h - 113665 := by omega
      have : Y / 1024 / 111 = Y / 113664 := Nat.div_div_eq_div_mul ..
      omega

theorem goes_ok (f : Fits u) : ∀ w ∈ u.goes.conds, w.holds (u.low u.start) := by
  have h1 := f.b; have h2 := f.w; have h4 := f.rows
  have e264 : u.low u.start 264 = u.rows := rfl
  have e2 : u.low u.start 2 = u.b := rfl
  have e3 : u.low u.start 3 = u.w := rfl
  have e6 : u.low u.start 6 = u.tiles := rfl
  have e16 : u.low u.start 16 = u.token 0 := rfl
  have d6 : u.tiles = (u.rows + 63) / 64 := rfl
  intro w hw
  have hv : u.tiles * 20 ≤ u.b ↔ u.splits = 0 := by unfold splits; omega
  have ht : u.rows ≤ u.token 0 ↔ u.tokens = 0 := by unfold tokens; omega
  have dt : u.token 0 = 4 * u.b + (u.w - 16) := rfl
  have key : ∀ r z, w ∈ (Tag.go r z).conds → (3 < r ↔ 3 < u.w) → (r = 0 ↔ u.w = 0) → (r = 1 ↔ u.w = 1) → (r = 2 ↔ u.w = 2) → (r = 4 ∨ r = 7 ∨ r = 8 ↔ 11 < u.w) → (r = 7 ∨ r = 8 ↔ 15 < u.w) → (r = 8 ↔ 19 < u.w) →
      (r = 5 ∨ r = 6 → (r = 6 ↔ 7 < u.w)) → (r < 2 → z < 2 → (z = 1 ↔ u.splits = 0)) → (¬r < 2 → r < 7 → (z = (if r = 3 then 2 else 1) ↔ u.splits = 0)) → (r = 7 → (z = 1 ↔ u.tokens = 0)) → w.holds (u.low u.start) := by
    intro r z hw a3 a0 a1 a2 a11 a15 a19 a7 b1 b2 b3
    simp only [Tag.conds, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
    rcases hw with ((rfl | rfl | rfl | rfl | rfl | rfl | rfl) | hw) | hw
    · reckon; rw [e3, decide_eq_decide]; try unwrap; exact a3.symm
    · reckon; rw [e3, decide_eq_decide]; try unwrap; exact a0.symm
    · reckon; rw [e3, decide_eq_decide]; try unwrap; exact a1.symm
    · reckon; rw [e3, decide_eq_decide]; try unwrap; exact not_congr a2.symm
    · reckon; rw [e3, decide_eq_decide]; try unwrap; exact a11.symm
    · reckon; rw [e3, decide_eq_decide]; try unwrap; exact a15.symm
    · reckon; rw [e3, decide_eq_decide]; try unwrap; exact a19.symm
    · split at hw
      · next hr => cases List.mem_singleton.1 hw; reckon; rw [e3, decide_eq_decide]; try unwrap; exact (a7 hr).symm
      · cases hw
    · split at hw
      · next hr =>
        split at hw
        · next hz => cases List.mem_singleton.1 hw; reckon; rw [e2, e6, decide_eq_decide]; try unwrap; exact hv.trans (b1 hr hz).symm
        · cases List.mem_singleton.1 hw; reckon; rfl
      split at hw
      · next hr hz => cases List.mem_singleton.1 hw; reckon; rw [e2, e6, decide_eq_decide]; try unwrap; exact hv.trans (b2 hr hz).symm
      split at hw
      · next h7 =>
        have := a15.1 (.inl h7)
        have := b3 h7
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl
        · reckon; rw [e3, e2, e16]; omega
        · reckon; rw [e16, e264, decide_eq_decide]; try unwrap; exact ht.trans this.symm
      · cases hw
  unfold goes at hw
  clear ht hv dt
  split at hw
  · next h => refine key _ _ hw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> cases u.el <;> (try split) <;> (try simp) <;> (try omega)
  split at hw
  · refine key _ _ hw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (try split) <;> (try simp) <;> (try omega)
  split at hw
  · refine key _ _ hw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> cases u.el <;> (try split) <;> (try simp) <;> (try omega)
  split at hw
  · rcases (by omega : u.w / 4 = 1 ∨ u.w / 4 = 2) with e | e <;> rw [e] at hw <;> refine key _ _ hw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (try split) <;> (try simp) <;> (try omega)
  split at hw
  · refine key _ _ hw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (try split) <;> (try simp) <;> (try omega)
  split at hw
  · refine key _ _ hw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (try split) <;> (try simp) <;> (try omega)
  · refine key _ _ hw ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> (try split) <;> (try simp) <;> (try omega)

theorem early_ok (f : Fits u) {j : Nat} (hj : j < 7) : ∀ w ∈ (u.early j).conds, w.holds (u.low u.start) := by
  have h1 := f.b; have h2 := f.w; have h3 := f.l; have h4 := f.rows
  have e264 : u.low u.start 264 = u.rows := rfl
  have e0 : u.low u.start 0 = u.tid := rfl
  have e2 : u.low u.start 2 = u.b := rfl
  have e3 : u.low u.start 3 = u.w := rfl
  have e5 : u.low u.start 5 = u.head := rfl
  have e6 : u.low u.start 6 = u.tiles := rfl
  have e7 : u.low u.start 7 = u.mixes := rfl
  have e8 : u.low u.start 8 = u.norms := rfl
  have d5 : u.head = 148 * u.tid + u.b := rfl
  have d0 : u.tid = 32 * u.w + u.l := rfl
  have d6 : u.tiles = (u.rows + 63) / 64 := rfl
  have d7 : u.mixes = (u.rows + 3) / 4 := rfl
  have d8 : u.norms = (3 * ((u.rows + 1) / 2) + 3) / 4 := rfl
  have hon : ∀ on, on = decide (u.head < u.tiles) → (bif on then 1 else 0) = u.shares u.tiles := fun on h => by
    subst h; unfold shares; by_cases h : u.head < u.tiles <;> simp [h] <;> omega
  interval_cases j
  · exact fun _ h => by cases h
  · intro w hw
    simp only [early, Tag.conds, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map, List.mem_range] at hw
    rcases hw with (rfl | rfl | rfl | rfl) | ⟨k, hk, rfl⟩
    · reckon; rw [e264, e6]; omega
    · reckon; rw [e264, e7]; omega
    · reckon; rw [e0, e2, e5]; omega
    · simp only [Owe.holds, Term.eval]; rw [e3]; generalize u.w = w at h2; revert w; decide
    · reckon; rw [e3, decide_eq_decide]; omega
  · exact loop_ok f e6 (by omega) (hon _ rfl)
  · exact loop_ok f e7 (by omega) rfl
  · intro w hw
    rcases List.mem_cons.1 hw with rfl | hw
    · reckon; rw [e264, e8]; unwrap; omega
    · exact loop_ok f e6 (by omega) (hon _ rfl) w hw
  · intro w hw
    rcases List.mem_append.1 hw with hw | hw
    · exact loop_ok f e8 (by omega) rfl w hw
    · cases List.mem_singleton.1 hw
      reckon; rw [e5, e8, decide_eq_false_iff_not]; unwrap; omega
  · exact goes_ok f

theorem turn_ok (f : Fits u) {i : Nat} (hi : i < u.turns) : ∀ w ∈ (u.turn i).1.conds, w.holds (u.low (u.turn i).2) := by
  have h1 := f.b; have h2 := f.w; have h3 := f.l; have h4 := f.rows; have h5 := f.iters
  intro w hw
  unfold turns at hi
  revert hw
  unfold turn
  split
  · next h0 =>
    rw [ite_eq_left (.inl h0)] at hi; split at hi
    · exact ends_ok f rfl hi w
    · omega
  split
  · next h0 =>
    rw [ite_eq_left (.inr h0)] at hi; split at hi
    · exact ends_ok f rfl hi w
    · omega
  next h0 h1 =>
  rw [ite_eq_right (by omega)] at hi
  split
  · next h2 =>
    rw [ite_eq_left h2] at hi
    split
    · exact fun h => nomatch h
    split
    · exact ends_ok f rfl (by omega) w
    · exact fun h => nomatch h
  next h2 =>
  rw [ite_eq_right h2] at hi
  split
  · next h3 => rw [ite_eq_left h3] at hi; exact ends_ok f rfl hi w
  next h3 =>
  rw [ite_eq_right h3] at hi
  have e1 : ∀ s, u.low s 1 = u.l := fun _ => rfl
  have e3 : ∀ s, u.low s 3 = u.w := fun _ => rfl
  split
  · next h12 =>
    rw [ite_eq_left h12] at hi
    split
    · exact fun h => nomatch h
    split
    · intro hw
      rcases List.mem_cons.1 hw with rfl | hw
      · reckon; rw [e1, decide_eq_decide]; omega
      · exact ends_ok f rfl (by omega) w hw
    · exact fun h => nomatch h
  next h12 =>
  rw [ite_eq_right h12] at hi
  split
  · next h16 =>
    rw [ite_eq_left h16] at hi
    intro hw
    rcases List.mem_cons.1 hw with rfl | hw
    · reckon; rw [e1, decide_eq_decide]; omega
    rcases List.mem_cons.1 hw with rfl | hw
    · reckon; rw [e3, ← decide_not, decide_eq_decide]; omega
    · exact ends_ok f rfl hi w hw
  next h16 =>
  rw [ite_eq_right h16] at hi
  split at hi
  · next h20 =>
    have hK : 0 < u.iters + 1 := Nat.succ_pos _
    have ht : i / (u.iters + 1) < u.tokens := (Nat.div_lt_iff_lt_mul hK).2 (by rw [Nat.mul_comm]; omega)
    have hr := Nat.mod_lt i hK
    dsimp only
    generalize i / (u.iters + 1) = t at *
    generalize i % (u.iters + 1) = r at *
    have e16 : u.low (u.spell t r) 16 = u.token t := rfl
    have e17 : u.low (u.spell t r) 17 = r := rfl
    have e214 : u.low (u.spell t r) 214 = u.iters := rfl
    have e264 : u.low (u.spell t r) 264 = u.rows := rfl
    have ht' := token_lt f ht
    split
    · intro hw
      simp only [Tag.conds, List.mem_cons, List.not_mem_nil, or_false] at hw
      have hl : (0 < u.lane ↔ 3 < u.l) ∧ (1 < u.lane ↔ 7 < u.l) ∧ (2 < u.lane ↔ 19 < u.l) ∧ (3 < u.lane ↔ 23 < u.l) := by unfold lane; (repeat' split) <;> omega
      rcases hw with rfl | rfl | rfl | rfl | rfl <;> reckon
      · rw [e1, decide_eq_decide]; unwrap; exact hl.1.symm
      · rw [e1, decide_eq_decide]; unwrap; exact hl.2.1.symm
      · rw [e1, decide_eq_decide]; unwrap; exact hl.2.2.1.symm
      · rw [e1, decide_eq_decide]; unwrap; exact hl.2.2.2.symm
      · rw [e214, decide_eq_decide]; unwrap
    split
    · intro hw
      simp only [Tag.conds, List.mem_cons, List.not_mem_nil, or_false] at hw
      have hd : t + 1 = u.tokens ↔ ¬u.token t + 592 < u.rows := by unfold token tokens token at *; omega
      rcases hw with rfl | rfl <;> reckon
      · rw [e1, decide_eq_decide]; unwrap
      · rw [e16, e264, ← decide_not, decide_eq_decide, hd]; unwrap; omega
    · intro hw
      cases List.mem_singleton.1 hw
      reckon
      rw [e17, e214, ← decide_not, decide_eq_decide]; unwrap
  · omega

theorem sides_ok (f : Fits u) {on : Bool} (h : on = true ↔ u.w < 4 ∨ 12 ≤ u.w ∧ u.w < 20) : ∀ w ∈ Tag.conds.sides on, w.holds (u.low s) := by
  have h2 := f.w
  intro w hw
  cases List.mem_singleton.1 hw
  have e3 : u.low s 3 = u.w := rfl
  simp only [Owe.holds, Term.eval]
  rw [e3]
  generalize u.w = w at *
  have : on = decide (w < 4 ∨ 12 ≤ w ∧ w < 20) := by rw [Bool.eq_iff_iff]; simpa using h
  subst this; clear h
  clear hw e3; revert w; decide

theorem fetch_ok (f : Fits u) : ∀ w ∈ fetch, w.holds (u.low s) := by
  have h1 := f.b
  intro w hw
  cases List.mem_singleton.1 hw
  reckon
  change (s.tk % 2 ^ 32 / 4 * 592 + (s.tk % 2 ^ 2 + u.b * 4 % 2 ^ 32) % 2 ^ 32) % 2 ^ 32 = (s.tk / 4 * 592 + (s.tk % 4 + 4 * u.b)) % 2 ^ 32
  omega

theorem tasks_eval (f : Fits u) : todo.eval (u.low s) = u.tasks := by
  have h1 := f.rows
  have e264 : u.low s 264 = u.rows := rfl
  reckon; rw [e264]; unfold Who.tasks; unwrap; omega

theorem round_ok (f : Fits u) {n : Nat} {x : Tag × Spot} (hw' : 4 ≤ u.w ∧ u.w < 12 ∨ 20 ≤ u.w) (hx : u.round n = some x) : ∀ w ∈ x.1.conds, w.holds (u.low x.2) := by
  have h1 := f.rows; have h2 := f.l; have h3 := f.b
  have ht : u.tasks = 3 * ((u.rows + 1) / 2) := rfl
  unfold round at hx
  split at hx
  · cases hx
    dsimp only
    split
    · next hg =>
      obtain ⟨N, hN⟩ : ∃ N, u.task (u.tk n) = N := ⟨_, rfl⟩
      have hN' : N < u.tasks := hN ▸ of_decide_eq_true hg
      intro w hw
      rcases List.mem_append.1 hw with hw | hw
      · exact fetch_ok f w hw
      have e1 : ∀ s, u.low s 1 = u.l := fun _ => rfl
      have e264 : ∀ s, u.low s 264 = u.rows := fun _ => rfl
      have e10 : u.low { u.done with tk := u.tk n } 10 = N := hN
      have e11 : u.low { u.done with tk := u.tk n } 11 = N / 3 := congrArg (· / 3) hN
      have hp : (1 < u.pair (u.tk n) ↔ u.l ≠ 0) ∧ (2 < u.pair (u.tk n) ↔ 1 < u.l ∨ ¬(2 * (N / 3) + 1 < u.rows) ∧ u.l ≠ 0) ∧ (u.pair (u.tk n) = 1 ∨ u.pair (u.tk n) = 3 ↔ ¬2 * (N / 3) + 1 < u.rows) := by
        unfold pair; rw [hN]; (repeat' split) <;> omega
      generalize u.pair (u.tk n) = c at *
      rw [hN] at hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      have t3 := third (x := N) (by omega)
      have hT : N = 3 * (N / 3) + N % 3 := by omega
      have hR : N % 3 / 2 ≤ 1 := by omega
      have hL : N / 3 < 2 ^ 20 := by omega
      have t5 : (N / 3 * 2 + N % 3 / 2) % 2 ^ 32 = N / 3 * 2 + N % 3 / 2 := by omega
      have t6 : N / 3 * 2 % 2 ^ 32 = N / 3 * 2 := by omega
      have t7 : N / 3 % 2 ^ 32 = N / 3 := by omega
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · reckon; rw [e1, decide_eq_decide, hp.1]; unwrap
      · rw [show Owe.holds _ (.way (test .ge (v 10) todo) false) = ((AluOp.apply (.setp .ge 32 false) [u.low _ 10, todo.eval (u.low _)] != 0) = false) from rfl, tasks_eval f, e10, a_geu, ind_way]
        exact decide_eq_false (by omega)
      · reckon; rw [e10, e11, t3, t5]; omega
      · reckon; rw [e10, e11, Nat.mod_eq_of_lt (by omega), a_sub_nat (by omega) (by omega)]; omega
      · reckon; rw [e10, e11, t3, a_even (by omega), t6]; omega
      · reckon; rw [e10, e11, t3, t5, t7]; omega
      · reckon; rw [e1, e264, e11, decide_eq_decide, hp.2.1]; unwrap; omega
      · reckon; rw [e264, e11, t6, a_odd (by omega), decide_eq_decide, hp.2.2]; unwrap; omega
    · next hg =>
      intro w hw
      rcases List.mem_append.1 hw with hw | hw
      · exact fetch_ok f w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · reckon; rw [show u.low _ 1 = u.l from rfl, ← decide_not, decide_eq_decide]; unwrap
      · rw [show Owe.holds _ (.way (test .ge (v 10) todo) true) = ((AluOp.apply (.setp .ge 32 false) [u.low _ 10, todo.eval (u.low _)] != 0) = true) from rfl, tasks_eval f, a_geu, ind_way]
        have : ¬u.task (u.tk n) < u.tasks := fun h => hg (decide_eq_true h)
        have h5 : u.task (u.tk n) < 2 ^ 32 := Nat.mod_lt _ (by decide)
        refine decide_eq_true ?_
        change _ ≤ u.task (u.tk n) % 2 ^ 32
        omega
  split at hx
  · cases hx
    intro w hw
    cases List.mem_singleton.1 hw
    reckon; rw [show u.low _ 3 = u.w from rfl]; have := f.w; exact decide_eq_true (by omega)
  split at hx <;> cases hx
  exact fun _ h => nomatch h

theorem gate_ok (f : Fits u) {n : Nat} {x : Tag × Spot} (hw' : 4 ≤ u.w ∧ u.w < 12 ∨ 20 ≤ u.w) (hx : u.gate n = some x) : ∀ w ∈ x.1.conds, w.holds (u.low x.2) := by
  have h1 := f.rows; have h2 := f.w; have h3 := f.b
  have ht : u.tasks = 3 * ((u.rows + 1) / 2) := rfl
  have hge : ∀ on, (on = decide (u.tasks ≤ 4 * u.b)) → ∀ s, Owe.holds (u.low s) (.way (test .ge (shl (v 2) 2) todo) on) := by
    intro on hon s
    rw [show Owe.holds _ (.way (test .ge (shl (v 2) 2) todo) on) = ((AluOp.apply (.setp .ge 32 false) [(shl (v 2) 2).eval (u.low s), todo.eval (u.low s)] != 0) = on) from rfl, tasks_eval f, a_geu, ind_way, hon, decide_eq_decide]
    reckon; rw [show u.low s 2 = u.b from rfl]; have : u.tasks < 2 ^ 22 := by omega
    unwrap; omega
  have hs : false = true ↔ u.w < 4 ∨ 12 ≤ u.w ∧ u.w < 20 := by simp; omega
  cases n with
  | zero =>
    cases hx
    dsimp only
    split
    · next h =>
      intro w hw
      rcases List.mem_append.1 hw with hw | hw
      · exact sides_ok f hs w hw
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl
      · exact hge _ (decide_eq_true h).symm _
      · reckon; rw [show u.low _ 3 = u.w from rfl]; exact decide_eq_true (by omega)
    · next h =>
      intro w hw
      rcases List.mem_append.1 hw with hw | hw
      · exact sides_ok f hs w hw
      cases List.mem_singleton.1 hw
      exact hge _ (decide_eq_false h).symm _
  | succ n =>
    simp only [gate] at hx
    split at hx
    · split at hx <;> cases hx; exact fun _ h => nomatch h
    · exact round_ok f hw' hx

theorem tail_ok (f : Fits u) {n : Nat} {x : Tag × Spot} (hx : u.tail n = some x) : ∀ w ∈ x.1.conds, w.holds (u.low x.2) := by
  have h2 := f.w
  unfold tail at hx
  split at hx
  · next hs =>
    split at hx
    · cases hx
      dsimp only
      split
      all_goals
        next h =>
        intro w hw
        rcases List.mem_append.1 hw with hw | hw
        · exact sides_ok f (by simpa using hs) w hw
        cases List.mem_singleton.1 hw
        reckon; rw [show u.low _ 3 = u.w from rfl]
        first | exact decide_eq_true (by omega) | exact decide_eq_false (by omega)
    · split at hx <;> cases hx; exact fun _ h => nomatch h
  · next hs =>
    split at hx
    · split at hx
      · cases hx; exact fun _ h => nomatch h
      · exact gate_ok f (by omega) hx
    · exact gate_ok f (by omega) hx

/-- **What a leg's guards say is so**, in every leg of every route: only what the leg hears is left to show. -/
theorem static (f : Fits u) {j : Nat} {x : Tag × Spot} (hx : u.sched j = some x) {ρ : Valuation} (hρ : ∀ v, sure v = true → ρ v = u.low x.2 v) {w : Nat × Owe} (hw : w ∈ x.1.log.owes) (hh : w.2.heard = false) : w.2.holds ρ := by
  have h := List.all_eq_true.1 (List.all_eq_true.1 conds_all x.1 (Tag.mem_all _ (okay f hx))) w hw
  rw [hh, Bool.false_or, List.any_eq_true] at h
  obtain ⟨c, hc, h⟩ := h
  obtain ⟨h, hg⟩ := Bool.and_eq_true_iff.1 h
  cases of_decide_eq_true h
  refine (Owe.holds_given hρ hg).2 ?_
  unfold sched at hx
  split at hx
  · next hj => cases hx; exact early_ok f hj _ hc
  split at hx
  · next hj => cases hx; exact turn_ok f hj _ hc
  · exact tail_ok f hx _ hc
end Who
end Lachesis.MegaMhc
