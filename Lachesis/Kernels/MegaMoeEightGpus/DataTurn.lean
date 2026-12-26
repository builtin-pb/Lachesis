import Kernels.MegaMoeEightGpus.DataRamp
import Kernels.MegaMoeEightGpus.BufAt
import Kernels.MegaMoeEightGpus.FineA

/-! # A row's numbers in the turn in which a warp fetches it

Behind line 642 each lane knows which rank's row it is (`rankT`), the row and its copy (what 623 gave), and what to add to an address of its own buffer for the same place in that rank's. All stand to the turn's end, and give the addresses from which the row, its weight and its scales are fetched. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Num

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u : Thread k} {i j : Nat}

/-- A term in what stands while a thread stays at the lines from `lo` to `hi`. -/
def heldT (lo hi : Nat) : Term → Bool
  | .lit _ => true
  | .var v => (Nat.blt v 100 || Nat.ble 100000 v || (Nat.blt ((v - 100) / 8) lo || Nat.ble hi ((v - 100) / 8))) && (List.range (hi - lo)).all fun j => !ownBy (lo + j) v
  | .unary _ x | .part x _ _ | .disp x _ _ => heldT lo hi x
  | .binary _ x y => heldT lo hi x && heldT lo hi y
  | .ternary _ x y z => heldT lo hi x && heldT lo hi y && heldT lo hi z
theorem hold_far {lo hi : Nat} (hlen : hi ≤ 6503) (h2 : j ≤ i) (h3 : i ≤ (W.runs t).length) (h : ∀ m, j ≤ m → m ≤ i → lo ≤ W.pc t m ∧ W.pc t m < hi) : ∀ x : Term, heldT lo hi x = true → x.eval (W.ρ t i) = x.eval (W.ρ t j)
  | .lit _, _ => rfl
  | .var v, a => by
    simp only [heldT, Bool.and_eq_true, Bool.or_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at a
    obtain ⟨a1, a2⟩ := a
    show W.ρ t i v = W.ρ t j v
    induction i, h2 using Nat.le_induction with
    | base => rfl
    | succ m hm ih =>
      rw [← ih (by omega) fun q h4 h5 => h q h4 (by omega)]
      have h6 := h m hm (by omega)
      have h7 := h (m + 1) (by omega) le_rfl
      refine (W.way t).keep (i := m) (by omega) (fun h8 => ?_) ?_
      · have h8 : 100 + 8 * W.pc t m + 0 ≤ v ∧ v < 100 + 8 * W.pc t m + 8 := h8
        omega
      · have := List.all_eq_true.1 a2 (W.pc t (m + 1) - lo) (List.mem_range.2 (by omega))
        rw [show lo + (W.pc t (m + 1) - lo) = W.pc t (m + 1) by omega] at this
        simpa using this
  | .unary _ x, a | .part x _ _, a | .disp x _ _, a => by simp only [Term.eval, hold_far hlen h2 h3 h x a]
  | .binary _ x y, a => by
    simp only [heldT, Bool.and_eq_true] at a
    simp only [Term.eval, hold_far hlen h2 h3 h x a.1, hold_far hlen h2 h3 h y a.2]
  | .ternary _ x y z, a => by
    simp only [heldT, Bool.and_eq_true] at a
    simp only [Term.eval, hold_far hlen h2 h3 h x a.1.1, hold_far hlen h2 h3 h y a.1.2, hold_far hlen h2 h3 h z a.2]

/-- The lines of a turn that some lanes leave out. -/
def turnSkip : List Nat := (List.range 8).map (651 + ·) ++ (List.range 15).map (667 + ·) ++ (List.range 9).map (701 + ·) ++ (List.range 10).map (712 + ·) ++ (List.range 29).map (731 + ·)
theorem turn_ramp : rampOk 623 777 turnSkip = true := by decide +kernel
theorem turn_held : heldT 623 777 rankT = true ∧ (heldT 624 777 (.var (ans 623 0)) = true ∧ heldT 643 777 (.var (ans 642 0)) = true ∧ heldT 624 777 rankT = true ∧ heldT 643 777 rankT = true) := by decide +kernel
/-- Back in a turn to one of its lines that all lanes come to. -/
theorem turn_back {p : Nat} (hp : 623 ≤ p) (hs : p ∉ turnSkip) (hi : i ≤ (W.runs t).length) (h1 : p < W.pc t i) (h2 : W.pc t i < 777) : ∃ j < i, W.pc t j = p ∧ ∀ m, j < m → m ≤ i → p + 1 ≤ W.pc t m ∧ W.pc t m < 777 := by
  obtain ⟨j, g1, g2, g3⟩ := climb turn_ramp hp hs hi h1.le h2
  exact ⟨j, by rcases Nat.eq_or_lt_of_le g1 with rfl | h <;> [omega; exact h], g2, g3⟩

theorem p642 : ∃ a, line 642 = (none, .ld .weak (.sp .param) 8 [491] a) ∧ ((rd (bankAt 642) a).any fun t => sameT (strip t) (peerPlaceT rankT)) = true := ⟨_, rfl, by decide +kernel⟩

/-- **What a lane adds to an address of its rank's buffer for the same place in the row's rank's.** -/
theorem turn_peer (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : 643 ≤ W.pc t i ∧ W.pc t i < 777) (hq : rankT.eval (W.ρ t i) < 8) :
    W.ρ t i (ans 642 0) = (C.buffer k.r (rankT.eval (W.ρ t i)) + 2 ^ 64 - C.buffer k.r k.r) % 2 ^ 64 := by
  obtain ⟨j, g1, g2, g3⟩ := turn_back (p := 642) (by decide) (by decide) hi (by omega) h.2
  have hjl : j < (W.runs t).length := by omega
  obtain ⟨-, -, f1, -, f2⟩ := turn_held
  have e2 := hold_far (W := W) (t := t) (by decide) (show j + 1 ≤ i by omega) hi (fun m a b => g3 m (by omega) b) _ f1
  have e3 := hold_far (W := W) (t := t) (by decide) (show j + 1 ≤ i by omega) hi (fun m a b => g3 m (by omega) b) _ f2
  -- the rank's number is the same before the load
  obtain ⟨-, -, -, f3, -⟩ := turn_held
  have e4 : rankT.eval (W.ρ t (j + 1)) = rankT.eval (W.ρ t j) := hold_far (lo := 624) (hi := 777) (by decide) (Nat.le_succ j) hjl (fun m a b => by
    rcases (by omega : m = j ∨ m = j + 1) with rfl | rfl
    · omega
    · have := g3 (j + 1) (by omega) (by omega); omega) _ f3
  obtain ⟨a, hl, ha⟩ := p642
  obtain ⟨tm, h1, h2⟩ := (Option.any_eq_true _ _).1 ha
  have N := W.nx (List.getElem?_eq_getElem hjl)
  have e5 := rd_ok N.win N.lt32 N.on.2 (a := a) (by rw [show (W.st t j).pc = 642 from g2]; exact h1)
  have e : rankT.eval (W.ρ t i) = rankT.eval (W.ρ t j) := e3.trans e4
  rw [e] at hq
  rw [← strip_eval, sameT_eq h2, peer_eval (by omega)] at e5
  have h4 := param_at (j := 3) (o := 8 * (rankT.eval (W.ρ t j) + 1)) (w := 8) hjl (hp j g1) g2 hl (by rw [e5]; congr 1; omega) (by decide) (by omega) (v := ⟨parName 3, .param, 2 ^ 18 * 4, 592, 8, []⟩) (by rfl) (by show 8 * _ + 8 ≤ 592; omega) (by rfl)
  have h5 := (W.way t).gave hjl (k := 0) (r := 491) (by rw [show (W.st t j).pc = 642 from g2, hl]; rfl) (by decide)
  rw [show (W.st t j).pc = 642 from g2, h4, Option.getD_some] at h5
  change W.ρ t i (ans 642 0) = W.ρ t (j + 1) (ans 642 0) at e2
  rw [e2, h5, W.set.host.peers.2.1 _ (by omega), ite_eq_left hq, e]

/-! ## The addresses -/

theorem six_table {n : Nat} (h : n < 12300) : n % 2 ^ 32 * (2863311531 % 2 ^ 32) / 2 ^ 32 % 2 ^ 32 / 2 ^ 2 = n / 6 := by
  have e1 : n % 4294967296 = n := by omega
  have e3 : n * 2863311531 / 4294967296 / 4 = n / 6 := by omega
  have e4 : n * 2863311531 / 4294967296 < 4294967296 := by omega
  rw [show (2 : Nat) ^ 32 = 4294967296 by norm_num, show (2 : Nat) ^ 2 = 4 by norm_num, e1, show 2863311531 % 4294967296 = 2863311531 by norm_num, Nat.mod_eq_of_lt e4, e3]
theorem sixth_num {n m : Nat} (hn : n = m + 1) (h : m < 12300) : (n + 4294967295) % 2 ^ 32 = m := by subst hn; omega
theorem sixth {n x c : Nat} (hn : n = 6 * x + c + 1) (hc : c < 6) (hx : x ≤ 2048) : (n + 4294967295) % 2 ^ 32 = 6 * x + c ∧ (6 * x + c) % 2 ^ 32 * (2863311531 % 2 ^ 32) / 2 ^ 32 % 2 ^ 32 / 2 ^ 2 = x := by
  have h : 6 * x + c < 12300 := by omega
  refine ⟨sixth_num hn h, (six_table h).trans (by omega)⟩
def rowNoT : Term := .binary (.shr 32 false) (.binary (.mulHi 32 false) (.binary (.add 32) (.var 5084) (.lit 4294967295)) (.lit 2863311531)) (.lit 2)
theorem hi_op (x y : Nat) : AluOp.apply (.mulHi 32 false) [x, y] = x % 2 ^ 32 * (y % 2 ^ 32) / 2 ^ 32 % 2 ^ 32 := rfl
theorem six_op (m : Nat) : AluOp.apply (.shr 32 false) [AluOp.apply (.mulHi 32 false) [m, 2863311531], 2] = m % 2 ^ 32 * (2863311531 % 2 ^ 32) / 2 ^ 32 % 2 ^ 32 / 2 ^ 2 := by
  have h : ∀ y, AluOp.apply (.shr 32 false) [AluOp.apply (.mulHi 32 false) [m, y], 2] = m % 2 ^ 32 * (y % 2 ^ 32) / 2 ^ 32 % 2 ^ 32 / 2 ^ 2 := fun y => by
    rw [op_shr _ _ _ (by decide) (by decide), hi_op, Nat.mod_mod]
  exact h _
theorem rowNo_eval {ρ : Valuation} {x c : Nat} (hn : ρ 5084 = 6 * x + c + 1) (hc : c < 6) (hx : x ≤ 2048) : rowNoT.eval ρ = x ∧ (Term.binary (.add 32) (.var 5084) (.lit 4294967295)).eval ρ = 6 * x + c := by
  obtain ⟨h1, h2⟩ := sixth hn hc hx
  have e1 : (Term.binary (.add 32) (.var 5084) (.lit 4294967295)).eval ρ = 6 * x + c := by
    simp only [Term.eval, op_add]
    exact h1
  refine ⟨?_, e1⟩
  have e2 : ∀ m, (Term.binary (.add 32) (.var 5084) (.lit 4294967295)).eval ρ = m → rowNoT.eval ρ = AluOp.apply (.shr 32 false) [AluOp.apply (.mulHi 32 false) [m, 2863311531], 2] := fun m hm => by subst hm; rfl
  rw [e2 _ e1, six_op]
  exact h2
theorem across_num {b b' o S M : Nat} (hb : b < M) (h' : b' + S ≤ M) (ho : o < S) : (b + o + (b' + M - b) % M) % M = b' + o := by
  have h1 : (b' + M - b) % M = if b ≤ b' then b' - b else b' + M - b := by
    split
    · rw [show b' + M - b = b' - b + M by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
    · exact Nat.mod_eq_of_lt (by omega)
  rw [h1]
  split
  · rw [show b + o + (b' - b) = b' + o by omega]; exact Nat.mod_eq_of_lt (by omega)
  · rw [show b + o + (b' + M - b) = b' + o + M by omega, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)

/-- **A lane's turn is for row `x` of rank `q`, copy `c`**: what it has heard of the row's word and its rank. -/
structure Turns (W : World k C) (t : Thread k) (i q x c : Nat) : Prop where
  rank : rankT.eval (W.ρ t i) = q
  low : q < 8
  word : W.ρ t i (ans 623 0) = 6 * x + c + 1
  copy : c < 6
  row : x < 2048

/-- The addresses that the turn's loads take: of the row, of its weight and of a word of its scales. -/
def rowFrom : Term := .disp (.binary (.add 64) (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) rowNoT (.lit 7168))) (.var 5236)) (.lit 165449472)) 64 0
def weightFrom : Term := .disp (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) (.binary (.add 32) (.var 5084) (.lit 4294967295)) (.lit 4))) (.var 5236)) 64 294012672
def scaleFrom (l : Term) : Term := .disp (.binary (.add 64) (.binary (.add 64) (.binary (.add 64) (.var 1036) (.binary (.mulWide 32 false) rowNoT (.lit 224))) (.var 5236)) (.binary (.mulWide 32 false) l (.lit 4))) 64 289312512
def lnT : Term := .var 2
def srcIs (p : Nat) (T : Term) : Bool := match line p with
  | (none, .ld .weak .generic 4 [_] a) => (rd (bankAt p) a).any fun t => sameT (strip t) T
  | (none, .cpBulk .cluster (.sp .global) _ a (.bytes _) (some _) none false) => (rd (bankAt p) a).any fun t => sameT (strip t) T
  | _ => false
theorem turn_srcs : srcIs 680 rowFrom = true ∧ srcIs 687 weightFrom = true ∧ srcIs 705 (scaleFrom lnT) = true ∧ srcIs 716 (scaleFrom (.binary (.add 32) lnT (.lit 32))) = true := by decide +kernel

theorem wide_op {x y : Nat} (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : AluOp.apply (.mulWide 32 false) [x, y] = x * y := by rw [op_wide32, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
/-- Three sums and a displacement, no more than 64 bits together. -/
theorem far_sum {b b' p d o S M : Nat} (hb : b + S ≤ M) (h' : b' + S ≤ M) (ho : p + o < S) (hd : d = (b' + M - b) % M) : (((b + p) % M + d) % M + o) % M = b' + (p + o) := by
  rw [Nat.mod_eq_of_lt (show b + p < M by omega), Nat.mod_add_mod, show b + p + d + o = b + (p + o) + d by omega, hd]
  exact across_num (by omega) h' ho
theorem far_sum4 {b b' p d l o S M : Nat} (hb : b + S ≤ M) (h' : b' + S ≤ M) (ho : p + l + o < S) (hd : d = (b' + M - b) % M) : ((((b + p) % M + d) % M + l) % M + o) % M = b' + (p + l + o) := by
  rw [Nat.mod_eq_of_lt (show b + p < M by omega), Nat.mod_add_mod, Nat.add_assoc _ l o, Nat.mod_add_mod, show b + p + d + (l + o) = b + (p + l + o) + d by omega, hd]
  exact across_num (by omega) h' ho

/-- **The addresses are those of the row's own rank.** -/
theorem turn_from (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : 643 ≤ W.pc t i ∧ W.pc t i < 777) {q x c : Nat} (T : Turns W t i q x c) :
    rowFrom.eval (W.ρ t i) = C.buffer k.r q + (At.token + 7168 * x) ∧ weightFrom.eval (W.ρ t i) = C.buffer k.r q + (At.weight + 4 * (6 * x + c)) ∧
      ∀ l : Term, l.eval (W.ρ t i) < 56 → (scaleFrom l).eval (W.ρ t i) = C.buffer k.r q + (At.scale + 224 * x + 4 * l.eval (W.ρ t i)) := by
  obtain ⟨T1, T2, T3, T4, T5⟩ := T
  have hd := turn_peer hi hp h (by rw [T1]; exact T2)
  rw [T1] at hd
  have hb := buf_at hi hp (by omega) (by change _ < 6503; omega)
  obtain ⟨e1, e2⟩ := rowNo_eval (ρ := W.ρ t i) T3 T4 T5.le
  have r1 := (buf_room W T2).2.1
  have r0 := (buf_room W W.set.gpu).2.1
  have hs : At.size = 3699186432 := rfl
  have ex : (x : Nat) < 2 ^ 32 := by omega
  change W.ρ t i 5236 = _ at hd
  refine ⟨?_, ?_, fun l hl => ?_⟩
  · have : rowFrom.eval (W.ρ t i) = AluOp.apply (.add 64) [AluOp.apply (.add 64) [AluOp.apply (.add 64) [W.ρ t i 1036, AluOp.apply (.mulWide 32 false) [rowNoT.eval (W.ρ t i), 7168]], W.ρ t i 5236], 165449472] % 2 ^ 64 := by
      unfold rowFrom; rw [show (0 : Int) = ((0 : Nat) : Int) from rfl, disp_eval, Nat.add_zero]; rfl
    rw [this, e1, hb, wide_op ex (by decide)]
    simp only [op_add]
    rw [Nat.mod_mod, far_sum (S := At.size) r0 r1 (by omega) hd]
    unfold At.token; omega
  · have : weightFrom.eval (W.ρ t i) = (AluOp.apply (.add 64) [AluOp.apply (.add 64) [W.ρ t i 1036, AluOp.apply (.mulWide 32 false) [(Term.binary (.add 32) (.var 5084) (.lit 4294967295)).eval (W.ρ t i), 4]], W.ρ t i 5236] + 294012672) % 2 ^ 64 := by
      unfold weightFrom; rw [show (294012672 : Int) = ((294012672 : Nat) : Int) from rfl, disp_eval]; rfl
    rw [this, e2, hb, wide_op (by omega) (by decide)]
    simp only [op_add]
    rw [far_sum (S := At.size) r0 r1 (by omega) hd]
    unfold At.weight; omega
  · have : (scaleFrom l).eval (W.ρ t i) = (AluOp.apply (.add 64) [AluOp.apply (.add 64) [AluOp.apply (.add 64) [W.ρ t i 1036, AluOp.apply (.mulWide 32 false) [rowNoT.eval (W.ρ t i), 224]], W.ρ t i 5236], AluOp.apply (.mulWide 32 false) [l.eval (W.ρ t i), 4]] + 289312512) % 2 ^ 64 := by
      unfold scaleFrom; rw [show (289312512 : Int) = ((289312512 : Nat) : Int) from rfl, disp_eval]; rfl
    rw [this, e1, hb, wide_op ex (by decide), wide_op (by omega) (by decide)]
    simp only [op_add]
    rw [far_sum4 (S := At.size) r0 r1 (by omega) hd]
    unfold At.scale; omega

theorem role5803 : ∀ w < 8, ∀ r < 2, (roleAt 5803).testBit (2 * w + r) = false := by decide +kernel
/-- Only the epilogue's warps come to its farewell. -/
theorem never_5803 (hw : wp t < 8) (hi : i ≤ (W.runs t).length) (hp : W.Past t i) : cnt (W.st t) 5803 i = 0 := by
  by_contra h
  obtain ⟨m, h1, h2, -⟩ := (W.way t).nth (K := 5803) (n := 0) (i := i) (by omega)
  have h2 : W.pc t m = 5803 := h2
  have h3 := role (i := m) (by omega) (hp.mono h1.le) (by rw [h2]; decide)
  rw [h2, role5803 _ hw _ (rk_lt t)] at h3; cases h3
end Lachesis.MegaMoeEightGpus
