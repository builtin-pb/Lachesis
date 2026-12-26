import Kernels.MegaMoeEightGpus.GateT

/-!
# How a scheduler asks for a ticket

Four times the text asks in the same way: at home, and if the number is too large and there are tickets enough, at the other side. `Cl` has the lines of one such claim, `ClText` what the text says there, and `Cl.out` what comes of it: a `Turn` of `ArithGate.lean`, and at the claim's end whether it failed, the block and the slice. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Arith

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- The lines of a claim: its loop and matrix; the head where it begins and the line that jumps past the first draw; the shuffle; the last line of the reckoning behind it; the head behind that, the jump to the claim's end, the jump past the second draw; the second shuffle; the claim's end. Then the numbers of heads: the block and slice after the first shuffle; at the end whether it failed, the block, the slice. The number of tickets, the test whether there are few, and the two slices, as terms. -/
structure Cl where
  m : Nat
  two : Bool
  h0 : Nat
  e0 : Nat
  s1 : Nat
  p0 : Nat
  j1 : Nat
  b1 : Nat
  c2 : Nat
  s2 : Nat
  q : Nat
  bl1 : Nat
  sl1 : Nat
  f : Nat
  bl : Nat
  sl : Nat
  lim : Term
  few : Term
  st1 : Term
  st2 : Term

/-- How many slices a half of a matrix has. -/
def wide_ (two : Bool) : Nat := if two then 14 else 12
theorem lim_wide (B : Nat) (two : Bool) : Arith.lim B two = wide_ two * B := by cases two <;> rfl
/-- The block of the ticket that line `s` tells. -/
def quoT (two : Bool) (s : Nat) : Term := if two then .binary (.shr 32 false) (.binary (.mulHi 32 false) (.binary (.shr 32 false) (.var (ans s 0)) (.lit 1)) (.lit 2454267027)) (.lit 2)
  else .binary (.shr 32 false) (.binary (.mulHi 32 false) (.var (ans s 0)) (.lit 2863311531)) (.lit 3)
def geT (s : Nat) (l : Term) : Term := .binary (.setp .ge 32 false) (.var (ans s 0)) l
def goodT (s : Nat) (l f : Term) : Term := .binary (.or 1) (.binary (.setp .lt 32 false) (.var (ans s 0)) l) f
/-- Line `p` jumps to `q` if term `t` is not zero. -/
def brOk (p q : Nat) (t : Term) : Bool := match line p with | (some (r, true), .bra q') => Nat.beq q' q && (look (bankAt p) r).any (sameT · t) | _ => false
theorem brOk_is {p q : Nat} {t : Term} (h : brOk p q t = true) : ∃ r, line p = (some (r, true), .bra q) ∧ look (bankAt p) r = some t := by
  unfold brOk at h; split at h
  · rename_i r q' hl
    rw [Bool.and_eq_true, Option.any_eq_true] at h
    obtain ⟨h1, x, h2, h3⟩ := h
    obtain rfl := Nat.eq_of_beq_eq_true h1
    exact ⟨r, hl, by rw [h2, sameT_eq h3]⟩
  · cases h

/-- The side of a pair as the text reckons it, the other one in its two ways. -/
def sideT : Term := .binary (.and 32) (.binary (.shr 32 false) (.unary .mov (.var 3)) (.lit 1)) (.lit 1)
def otherT : Term := .binary (.and 32) (.unary (.not 32) (.binary (.shr 32 false) (.unary .mov (.var 3)) (.lit 1))) (.lit 1)
def restT (two : Bool) (s : Nat) : Term := .binary (.sub 32) (.var (ans s 0)) (.binary (.mulLo 32) (quoT two s) (.lit (wide_ two)))
def rowsT8 : Term := .binary (.add 32) (.var (ans 1109 0)) (.lit 191)
def blkT8 : Term := .binary (.shr 32 false) (.binary (.mulHi 32 false) rowsT8 (.lit 2863311531)) (.lit 7)
/-- The experts' blocks, as the scheduler's lanes add them up. -/
def sumT8 : Term := .binary (.add 32) (.var (ans 2735 0)) (.var (ans 2757 0))
def limS (two : Bool) : Term := .binary (.mulLo 32) blkT8 (.lit (wide_ two))
def limE (two : Bool) : Term := .binary (.mulLo 32) sumT8 (.lit (wide_ two))
def fewE (two : Bool) : Term := .binary (.setp .lt 32 false) (.binary (.mulLo 32) sumT8 (.lit (2 * wide_ two))) (.lit 148)
def slH (two : Bool) (s : Nat) : Term := .ternary (.madLo 32) sideT (.lit (wide_ two)) (restT two s)
def slO (two : Bool) (s : Nat) : Term := .ternary (.madLo 32) otherT (.lit (wide_ two)) (restT two s)

/-- The shared expert's first products; the experts' first; the experts' second; the shared expert's second. -/
def clA : Cl := ⟨0, false, 1131, 1147, 1150, 1157, 1158, 1162, 1171, 1174, 1184, 115872, 115873, 116384, 116385, 116386, limS false, .binary (.setp .lt 32 false) rowsT8 (.lit 1344),
  .binary (.add 32) (.binary (.mulLo 32) sideT (.lit 12)) (restT false 1150), .binary (.add 32) (restT false 1174) (.binary (.mulLo 32) (.binary (.xor 32) sideT (.lit 1)) (.lit 12))⟩
def clB : Cl := ⟨1, false, 2784, 2804, 2808, 2818, 2819, 2822, 2831, 2834, 2848, 137633, 137632, 138144, 138146, 138145, limE false, fewE false, slH false 2808, slO false 2834⟩
def clC : Cl := ⟨1, true, 2942, 2950, 2953, 2964, 2965, 2968, 2977, 2980, 2995, 139425, 139424, 139936, 139938, 139937, limE true, fewE true, slH true 2953, slO true 2980⟩
def clD : Cl := ⟨2, true, 3126, 3142, 3145, 3156, 3157, 3161, 3170, 3173, 3188, 141984, 141985, 142496, 142497, 142498, limS true, .binary (.setp .lt 32 false) (.binary (.add 32) (.var (ans 3118 0)) (.lit 191)) (.lit 1152), slH true 3145, slO true 3173⟩

/-- **What the text says of a claim.** -/
structure ClText (c : Cl) : Prop where
  ord : 24 ≤ c.h0 ∧ c.h0 ≤ c.e0 ∧ c.e0 + 1 < c.s1 ∧ c.s1 + 2 < c.p0 ∧ c.p0 + 1 = c.j1 ∧ c.j1 < c.b1 ∧ c.b1 < c.c2 ∧ c.c2 + 1 < c.s2 ∧ c.s2 + 4 < c.q ∧ c.q < tlen
  cuts : (cutOf c.s1).isSome = true ∧ (cutOf c.j1).isSome = true ∧ (cutOf c.s2).isSome = true ∧ (cutOf c.q).isSome = true
  heads : headOf c.e0 = c.h0 ∧ headOf (c.s1 - 1) = c.h0 ∧ headOf (c.s1 + 2) = c.s1 ∧ headOf c.p0 = c.s1 ∧ headOf c.b1 = c.j1 ∧ headOf c.c2 = c.j1 ∧ headOf (c.s2 - 1) = c.j1 ∧ headOf (c.s2 + 3) = c.s2 ∧ headOf (c.q - 1) = c.s2
  preds : predT c.s1 = [c.e0, c.s1 - 1] ∧ predT c.j1 = [c.s1 + 2, c.p0] ∧ predT c.s2 = [c.c2, c.s2 - 1] ∧ predT c.q = [c.b1, c.s2 + 3, c.q - 1]
  still : ((List.range (c.q - c.h0)).all fun j => Nat.beq (c.h0 + j) c.s1 || Nat.beq (c.h0 + j) c.s2 || quiet c.m (c.h0 + j)) = true
  brs : brOk (c.s1 + 2) c.j1 (geT c.s1 c.lim) = true ∧ brOk c.b1 c.q (goodT c.s1 c.lim c.few) = true ∧ brOk (c.s2 + 3) c.q (geT c.s2 c.lim) = true
  avoid : (goodT c.s1 c.lim c.few).avoids (ans c.b1 0) (ans c.s2 0) = true ∧ (geT c.s1 c.lim).avoids (ans (c.s1 + 2) 0) (ans c.j1 0) = true ∧ (geT c.s2 c.lim).avoids (ans (c.s2 + 3) 0) (ans c.q 0) = true ∧ (geT c.s1 c.lim).avoids (ans c.b1 0) (ans c.b1 8) = true
  ed1 : (c.bl1, some (quoT c.two c.s1)) ∈ edge c.p0 c.j1 ∧ (c.sl1, some c.st1) ∈ edge c.p0 c.j1
  ed2 : (c.f, some (geT c.s1 c.lim)) ∈ edge c.b1 c.q ∧ (c.bl, some (.var c.bl1)) ∈ edge c.b1 c.q ∧ (c.sl, some (.var c.sl1)) ∈ edge c.b1 c.q
  ed3 : (c.f, some (.lit 1)) ∈ edge (c.s2 + 3) c.q
  ed4 : (c.f, some (.lit 0)) ∈ edge (c.q - 1) c.q ∧ (c.bl, some (quoT c.two c.s2)) ∈ edge (c.q - 1) c.q ∧ (c.sl, some c.st2) ∈ edge (c.q - 1) c.q
  avoid4 : (quoT c.two c.s1).avoids (ans c.p0 0) (ans c.p0 8) = true ∧ c.st1.avoids (ans c.p0 0) (ans c.p0 8) = true ∧ (quoT c.two c.s2).avoids (ans (c.q - 1) 0) (ans (c.q - 1) 8) = true ∧ c.st2.avoids (ans (c.q - 1) 0) (ans (c.q - 1) 8) = true ∧ 100000 ≤ c.bl1 ∧ 100000 ≤ c.sl1
  tells : ∀ h, hears h c.s1 = some (c.m, c.two, h) ∧ hears h c.s2 = some (c.m, c.two, 1 - h)

theorem textA : ClText clA := by constructor <;> first | decide +kernel | exact fun _ => ⟨rfl, rfl⟩
theorem textB : ClText clB := by constructor <;> first | decide +kernel | exact fun _ => ⟨rfl, rfl⟩
theorem textC : ClText clC := by constructor <;> first | decide +kernel | exact fun _ => ⟨rfl, rfl⟩
theorem textD : ClText clD := by constructor <;> first | decide +kernel | exact fun _ => ⟨rfl, rfl⟩

/-! ## What comes of a claim -/

/-- The slice that ticket `a` of side `x` stands_at for. -/
def sliceOf (two : Bool) (x a : Nat) : Nat := wide_ two * x + a % wide_ two
/-- The numbers that a claim goes by, wherever a thread is in it: how many tickets there are, and whether they are few. -/
def Cl.Goes (c : Cl) (W : World k C) (t : Thread k) (M : Nat) (F : Prop) : Prop := ∀ j < (W.runs t).length, W.Past t j → c.h0 ≤ W.pc t j → W.pc t j < c.q → c.lim.eval (W.ρ t j) = M ∧ (c.few.eval (W.ρ t j) ≠ 0 ↔ F)
/-- The terms of the slices say so. -/
def Cl.Says (c : Cl) : Prop := ∀ ρ : Valuation, ρ 3 < 148 → c.st1.eval ρ = sliceOf c.two (ρ 3 / 2 % 2) (ρ (ans c.s1 0) % 2 ^ 32) ∧ c.st2.eval ρ = sliceOf c.two (1 - ρ 3 / 2 % 2) (ρ (ans c.s2 0) % 2 ^ 32)

theorem quo_num {two : Bool} {s : Nat} {ρ : Valuation} : (quoT two s).eval ρ = ρ (ans s 0) % 2 ^ 32 / wide_ two := by
  have h : ρ (ans s 0) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have e := op_hi 32
  cases two
  · have := twelve h
    simp only [quoT, wide_, Bool.false_eq_true, ite_false, Term.eval, op_shr _ _ _ (show 3 ≤ 32 by decide) (show 3 < 2 ^ 32 by decide), e]
    rw [show 2863311531 % 2 ^ 32 = 2863311531 from rfl]
    generalize ρ (ans s 0) % 2 ^ 32 = a at *
    clear e
    rw [Nat.mod_eq_of_lt (a := a * 2863311531 / 2 ^ 32) (by omega)]; exact this
  · have := fourteen h
    simp only [quoT, wide_, ite_true, Term.eval, op_shr _ _ _ (show 2 ≤ 32 by decide) (show 2 < 2 ^ 32 by decide), op_shr _ _ _ (show 1 ≤ 32 by decide) (show 1 < 2 ^ 32 by decide), e]
    rw [show 2454267027 % 2 ^ 32 = 2454267027 from rfl]
    generalize ρ (ans s 0) % 2 ^ 32 = a at *
    clear e
    rw [Nat.pow_one, Nat.mod_eq_of_lt (a := a / 2) (by omega), Nat.mod_eq_of_lt (a := a / 2 * 2454267027 / 2 ^ 32) (by omega)]; exact this
theorem side_num : ∀ c < 148, sideT.eval (fun _ => c) = c / 2 % 2 ∧ otherT.eval (fun _ => c) = 1 - c / 2 % 2 ∧ (Term.binary (.xor 32) sideT (.lit 1)).eval (fun _ => c) = 1 - c / 2 % 2 := by decide +kernel
theorem sub_num (x y : Nat) (h : y % 2 ^ 32 ≤ x % 2 ^ 32) : AluOp.apply (.sub 32) [x, y] = x % 2 ^ 32 - y % 2 ^ 32 := by
  have : AluOp.apply (.sub 32) [x, y] = AluOp.apply (.sub 32) [x % 2 ^ 32, y % 2 ^ 32] := by
    simp only [AluOp.apply, ofInt]; rw [Int.natCast_emod, Int.natCast_emod, show ((2 ^ 32 : Nat) : Int) = 2 ^ 32 by norm_num, ← Int.sub_emod]
  rw [this, op_sub _ _ _ h, Nat.mod_eq_of_lt (by have := Nat.mod_lt x (show 0 < 2 ^ 32 by decide); omega)]
theorem rest_num {two : Bool} {s : Nat} {ρ : Valuation} : (restT two s).eval ρ = ρ (ans s 0) % 2 ^ 32 % wide_ two := by
  have hq := quo_num (two := two) (s := s) (ρ := ρ)
  have h : ρ (ans s 0) % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hw : wide_ two < 2 ^ 32 := by cases two <;> decide
  simp only [restT, Term.eval, op_mul] at hq ⊢
  rw [hq]
  have h1 := Nat.div_mul_le_self (ρ (ans s 0) % 2 ^ 32) (wide_ two)
  have h2 := Nat.div_add_mod' (ρ (ans s 0) % 2 ^ 32) (wide_ two)
  have h3 : ρ (ans s 0) % 2 ^ 32 / wide_ two * wide_ two % 2 ^ 32 = ρ (ans s 0) % 2 ^ 32 / wide_ two * wide_ two := Nat.mod_eq_of_lt (by omega)
  rw [sub_num _ _ (by rw [Nat.mod_mod, h3]; exact h1), Nat.mod_mod, h3]; omega
theorem side_is {ρ : Valuation} (h : ρ 3 < 148) : sideT.eval ρ = ρ 3 / 2 % 2 ∧ otherT.eval ρ = 1 - ρ 3 / 2 % 2 ∧ (Term.binary (.xor 32) sideT (.lit 1)).eval ρ = 1 - ρ 3 / 2 % 2 := side_num _ h
theorem slice_low {x a w : Nat} (h : w = 12 ∨ w = 14) (hx : x < 2) : (x * w + a % w) % 2 ^ 32 = w * x + a % w ∧ (x * w % 2 ^ 32 + a % w) % 2 ^ 32 = w * x + a % w ∧ (a % w + x * w % 2 ^ 32) % 2 ^ 32 = w * x + a % w := by
  rcases h with rfl | rfl <;> omega
theorem wide_is (two : Bool) : wide_ two = 12 ∨ wide_ two = 14 := by cases two <;> simp [wide_]
theorem saysA : clA.Says := fun ρ h => by
  obtain ⟨a1, -, a3⟩ := side_is h
  have r1 := rest_num (two := false) (s := 1150) (ρ := ρ); have r2 := rest_num (two := false) (s := 1174) (ρ := ρ)
  constructor
  · change AluOp.apply (.add 32) [AluOp.apply (.mulLo 32) [sideT.eval ρ, 12], (restT false 1150).eval ρ] = _
    rw [a1, r1, op_mul, op_add]; exact (slice_low (.inl rfl) (by omega)).2.1
  · change AluOp.apply (.add 32) [(restT false 1174).eval ρ, AluOp.apply (.mulLo 32) [(Term.binary (.xor 32) sideT (.lit 1)).eval ρ, 12]] = _
    rw [a3, r2, op_mul, op_add]; exact (slice_low (.inl rfl) (by omega)).2.2
theorem says_mad {two : Bool} {s s' : Nat} {ρ : Valuation} (h : ρ 3 < 148) : (slH two s).eval ρ = sliceOf two (ρ 3 / 2 % 2) (ρ (ans s 0) % 2 ^ 32) ∧ (slO two s').eval ρ = sliceOf two (1 - ρ 3 / 2 % 2) (ρ (ans s' 0) % 2 ^ 32) := by
  obtain ⟨a1, a2, -⟩ := side_is h
  constructor
  · change AluOp.apply (.madLo 32) [sideT.eval ρ, wide_ two, (restT two s).eval ρ] = _
    rw [a1, rest_num, op_mad]; exact (slice_low (wide_is two) (by omega)).1
  · change AluOp.apply (.madLo 32) [otherT.eval ρ, wide_ two, (restT two s').eval ρ] = _
    rw [a2, rest_num, op_mad]; exact (slice_low (wide_is two) (by omega)).1
theorem saysB : clB.Says := fun _ h => says_mad h
theorem saysC : clC.Says := fun _ h => says_mad h
theorem saysD : clD.Says := fun _ h => says_mad h

namespace World
theorem cta_num {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) : W.ρ t i 3 = t.1.val := by
  obtain ⟨-, h1, h2⟩ := (W.way t).inv hi
  rw [h2 _ (by decide)]
  change ((env k t).start.regs _).getD 0 = _
  rw [W.set.initial t]; rfl
end World

variable {t : Thread k} {c : Cl} {i0 : Nat}
/-- From record `i0`, where the claim's turn begins, to record `i` the thread is within the claim. -/
def Cl.In (c : Cl) (W : World k C) (t : Thread k) (i0 i : Nat) : Prop := i0 ≤ i ∧ W.pc t i0 = c.h0 ∧ ∀ x, i0 ≤ x → x < i → c.h0 ≤ W.pc t x ∧ W.pc t x < c.q
/-- A block of the claim is gone through. -/
theorem Cl.In.block {j p : Nat} (hj : j < (W.runs t).length) (hp : W.pc t j = p) (h1 : c.h0 ≤ headOf p) (h2 : p < c.q) (hq : c.q < tlen) (h : c.In W t i0 (j - (p - headOf p))) : c.In W t i0 (j + 1) := by
  obtain ⟨g1, g2, g3, -⟩ := to_head W hj.le hp (by unfold len; unfold tlen at hq; omega)
  refine ⟨by have := h.1; omega, h.2.1, fun x a b => ?_⟩
  by_cases hx : x < j - (p - headOf p)
  · exact h.2.2 x a hx
  · have := headOf_le p
    rw [g3 x (by omega) (by omega)]; omega
/-- What a block that begins with a shuffle adds to the list. -/
theorem heard_block {s p x m j : Nat} {two : Bool} (hj : j < (W.runs t).length) (hp : W.pc t j = p) (hl : p < len) (hh : headOf p = s) (hs : s < p) (ht : hears (home t) s = some (m, two, x)) (hq : ∀ y, s < y → y ≤ p → quiet m y = true) :
    W.tickets t m (j + 1) = W.tickets t m (j - (p - s)) ++ [(two, x, W.ρ t j (ans s 0) % 2 ^ 32)] := by
  obtain ⟨g1, g2, g3, -⟩ := to_head W hj.le hp hl
  rw [hh] at g1 g2 g3
  obtain ⟨b1, b2, b3⟩ := ans_back W hj.le hp hl (s := s) (by omega) hs
  rw [b3, ← tickets_step g2 ht]
  exact tickets_same (by omega) fun y h1 h2 => by rw [g3 y (by omega) (by omega)]; exact hq _ (by omega) (by omega)

theorem ClText.quiet_ (X : ClText c) {y : Nat} (h1 : c.h0 ≤ y) (h2 : y < c.q) (h3 : y ≠ c.s1) (h4 : y ≠ c.s2) : quiet c.m y = true := by
  have := List.all_eq_true.1 X.still (y - c.h0) (List.mem_range.2 (by omega))
  rw [show c.h0 + (y - c.h0) = y by omega, beq_dec, beq_dec, decide_eq_false h3, decide_eq_false h4] at this
  simpa using this
theorem or_num {a b : Prop} [Decidable a] [Decidable b] {y : Nat} (hy : y = if b then 1 else 0) : AluOp.apply (.or 1) [if a then 1 else 0, y] ≠ 0 ↔ a ∨ b := by
  subst hy; by_cases ha : a <;> by_cases hb : b <;> simp only [ha, hb, ite_true, ite_false, true_or, or_true, or_false, iff_true, iff_false] <;> decide
/-- A record in the text is not a thread's first. -/
theorem not_first (W : World k C) {t : Thread k} {i : Nat} (h : 0 < W.pc t i ∧ W.pc t i < tlen) : i ≠ 0 := by
  rintro rfl
  have h1 : W.pc t 0 = (env k t).entry := (W.way t).pc0
  rcases (W.way t).code.cases with ⟨-, h2⟩ | ⟨-, h2⟩ <;> rw [h1, h2] at h <;> unfold tlen at h <;> omega

/-- What has been heard in a claim that goes by `M` tickets, few if `F`: as `Turn`, whatever the numbers are. -/
inductive Asked (M : Nat) (F : Prop) (h : Nat) (two : Bool) : List Draw → Option (Nat × Nat) → Prop
  | home {a} : a < M → Asked M F h two [(two, h, a)] (some (h, a))
  | away {a b} : M ≤ a → ¬F → b < M → Asked M F h two [(two, h, a), (two, 1 - h, b)] (some (1 - h, b))
  | none {a} : M ≤ a → F → Asked M F h two [(two, h, a)] none
  | both {a b} : M ≤ a → ¬F → M ≤ b → Asked M F h two [(two, h, a), (two, 1 - h, b)] none
theorem Asked.turn {B h : Nat} {two : Bool} {d : List Draw} {g : Option (Nat × Nat)} (A : Asked (Arith.lim B two) (2 * Arith.lim B two < 148) h two d g) : Turn B h two d (g.map (·.2)) := by
  cases A with
  | home h1 => exact .home h1
  | away h1 h2 h3 => exact .away h1 (by omega) h3
  | none h1 h2 => exact .none h1 h2
  | both h1 h2 h3 => exact .both h1 (by omega) h3
theorem Asked.last {M h : Nat} {F : Prop} {two : Bool} {d : List Draw} {x a : Nat} (A : Asked M F h two d (some (x, a))) : (∃ l, d = l ++ [(two, x, a)]) ∧ a < M ∧ (x = h ∨ x = 1 - h) := by
  cases A with
  | home h1 => exact ⟨⟨[], rfl⟩, h1, .inl rfl⟩
  | away h1 h2 h3 => exact ⟨⟨[_], rfl⟩, h3, .inr rfl⟩

/-- What a thread in claim `c` goes by. -/
structure Cl.Fit (c : Cl) (W : World k C) (t : Thread k) (M : Nat) (F : Prop) : Prop where
  text : ClText c
  slices : c.Says
  goes : c.Goes W t M F
  low : M < 2 ^ 32
  /-- The test for few tickets gives 0 or 1. -/
  bit : ∀ ρ, c.few.eval ρ ≤ 1

namespace Cl.Fit
variable {M : Nat} {E : Prop} (F : c.Fit W t M E) {j : Nat} (hj : j < (W.runs t).length) (hp : W.Past t (j + 1))
include F hj hp

theorem num {s : Nat} (h1 : c.h0 ≤ W.pc t j) (h2 : W.pc t j < c.q) : ((geT s c.lim).eval (W.ρ t j) = if M ≤ W.ρ t j (ans s 0) % 2 ^ 32 then 1 else 0) ∧ ((goodT s c.lim c.few).eval (W.ρ t j) ≠ 0 ↔ W.ρ t j (ans s 0) % 2 ^ 32 < M ∨ E) := by
  obtain ⟨g1, g2⟩ := F.goes j hj (hp.mono (Nat.le_succ j)) h1 h2
  have hlow := F.low
  refine ⟨?_, ?_⟩
  · simp only [geT, Term.eval, op_ge, g1]; rw [Nat.mod_eq_of_lt hlow]
  · rw [← g2]
    have g3 : c.few.eval (W.ρ t j) = if c.few.eval (W.ρ t j) ≠ 0 then 1 else 0 := by have := F.bit (W.ρ t j); split <;> omega
    simp only [goodT, Term.eval, op_lt, g1]
    rw [Nat.mod_eq_of_lt hlow]
    exact or_num g3

/-- At the first shuffle nothing has been heard yet. -/
theorem at1 (hq : W.pc t (j + 1) = c.s1) : ∃ i0, c.In W t i0 (j + 1) ∧ W.tickets t c.m (j + 1) = W.tickets t c.m i0 := by
  have X := F.text
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := X.ord
  obtain ⟨h1, h2, -⟩ := X.heads
  have hl : c.q < len := by unfold len; unfold tlen at o10; omega
  have hpr := came_from W hj hq (by omega) (by omega) X.cuts.1
  rw [X.preds.1] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  have go : ∀ p, W.pc t j = p → headOf p = c.h0 → c.h0 ≤ p → p < c.s1 → ∃ i0, c.In W t i0 (j + 1) ∧ W.tickets t c.m (j + 1) = W.tickets t c.m i0 := fun p a1 a2 a3 a4 => by
    obtain ⟨g1, g2, g3, -⟩ := to_head W hj.le a1 (by omega)
    refine ⟨_, Cl.In.block hj a1 (by omega) (by omega) o10 ⟨le_rfl, g2.trans a2, fun x a b => by omega⟩, ?_⟩
    exact tickets_same (by omega) fun x b1 b2 => by rw [g3 x b1 (by omega)]; exact X.quiet_ (by omega) (by omega) (by omega) (by omega)
  rcases hpr with h | h
  · exact go _ h h1 (by omega) (by omega)
  · exact go _ h h2 (by omega) (by omega)

/-- After the first shuffle's reckoning. -/
theorem at2 (hq : W.pc t (j + 1) = c.j1) : ∃ i0 a, c.In W t i0 (j + 1) ∧ W.tickets t c.m (j + 1) = W.tickets t c.m i0 ++ [(c.two, home t, a)] ∧ W.ρ t (j + 1) (ans c.s1 0) % 2 ^ 32 = a ∧ (a < M → W.ρ t (j + 1) c.bl1 = a / wide_ c.two ∧ W.ρ t (j + 1) c.sl1 = sliceOf c.two (home t) a) := by
  have X := F.text
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := X.ord
  obtain ⟨-, -, h1, h2, -⟩ := X.heads
  have hl : c.q < len := by unfold len; unfold tlen at o10; omega
  have hpr := came_from W hj hq (by omega) (by omega) X.cuts.2.1
  rw [X.preds.2.1] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  have go : ∀ p, W.pc t j = p → headOf p = c.s1 → c.s1 < p → p < c.j1 → ∃ i0, c.In W t i0 (j + 1) ∧ W.tickets t c.m (j + 1) = W.tickets t c.m i0 ++ [(c.two, home t, W.ρ t j (ans c.s1 0) % 2 ^ 32)] ∧ W.ρ t (j + 1) (ans c.s1 0) = W.ρ t j (ans c.s1 0) := fun p a1 a2 a3 a4 => by
    obtain ⟨g1, g2, g3, -⟩ := to_head W hj.le a1 (by omega)
    have e := heard_block hj a1 (by omega) a2 a3 (X.tells (home t)).1 fun y b1 b2 => X.quiet_ (by omega) (by omega) (by omega) (by omega)
    have g0 : j - (p - headOf p) ≠ 0 := not_first W (t := t) (by rw [g2, a2]; omega)
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero g0
    obtain ⟨i0, b1, b2⟩ := F.at1 (j := n) (by omega) (hp.mono (by omega)) (by rw [← a2, ← g2, hn])
    refine ⟨i0, Cl.In.block hj a1 (by omega) (by omega) o10 (by rw [hn]; exact b1), ?_, ans_next W hj (by omega) (by omega)⟩
    rw [e, ← a2, hn, b2]
  have low : 24 ≤ W.pc t j := by rcases hpr with h | h <;> omega
  rcases hpr with h | h
  · obtain ⟨i0, b1, b2, b3⟩ := go _ h h1 (by omega) (by omega)
    refine ⟨i0, _, b1, b2, by rw [b3], fun ha => ?_⟩
    exfalso
    obtain ⟨r, l1, l2⟩ := brOk_is X.brs.1
    have := (took_br hj h l1 l2).1 (by rw [hq]; omega)
    rw [(F.num hj hp (s := c.s1) (by omega) (by omega)).1, ite_eq_right (by omega)] at this
    exact this rfl
  · obtain ⟨i0, b1, b2, b3⟩ := go _ h h2 (by omega) (by omega)
    refine ⟨i0, _, b1, b2, by rw [b3], fun _ => ?_⟩
    have h3 := cta_num (W := W) (t := t) hj.le
    refine ⟨?_, ?_⟩
    · rw [edge_far W hj h hq rfl X.ed1.1 X.avoid4.1, quo_num]
    · rw [edge_far W hj h hq rfl X.ed1.2 X.avoid4.2.1, (F.slices _ (by rw [h3]; exact W.set.cta t)).1, h3]; rfl

/-- At the second shuffle: at home there was nothing left, and there are tickets enough. -/
theorem at3 (hq : W.pc t (j + 1) = c.s2) : ∃ i0 a, c.In W t i0 (j + 1) ∧ W.tickets t c.m (j + 1) = W.tickets t c.m i0 ++ [(c.two, home t, a)] ∧ M ≤ a ∧ ¬E := by
  have X := F.text
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := X.ord
  obtain ⟨-, -, -, -, h0, h1, h2, -⟩ := X.heads
  have hl : c.q < len := by unfold len; unfold tlen at o10; omega
  have hpr := came_from W hj hq (by omega) (by omega) X.cuts.2.2.1
  rw [X.preds.2.2.1] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  have go : ∀ p, W.pc t j = p → headOf p = c.j1 → c.b1 < p → p < c.s2 → ∃ i0 a, c.In W t i0 (j + 1) ∧ W.tickets t c.m (j + 1) = W.tickets t c.m i0 ++ [(c.two, home t, a)] ∧ M ≤ a ∧ ¬E := fun p a1 a2 a3 a4 => by
    obtain ⟨g1, g2, g3, -⟩ := to_head W hj.le a1 (by omega)
    have g0 : j - (p - headOf p) ≠ 0 := not_first W (t := t) (by rw [g2, a2]; omega)
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero g0
    obtain ⟨i0, a, b1, b2, b3, -⟩ := F.at2 (j := n) (by omega) (hp.mono (by omega)) (by rw [← a2, ← g2, hn])
    refine ⟨i0, a, Cl.In.block hj a1 (by omega) (by omega) o10 (by rw [hn]; exact b1), ?_, ?_⟩
    · rw [← b2]
      exact tickets_same (by omega) fun x b1 b2 => by rw [g3 x (by omega) (by omega)]; exact X.quiet_ (by omega) (by omega) (by omega) (by omega)
    · obtain ⟨r, l1, l2⟩ := brOk_is X.brs.2.1
      have hb : W.pc t (j - (p - c.b1)) = c.b1 := by rw [g3 _ (by omega) (by omega)]; omega
      have hbl : j - (p - c.b1) < (W.runs t).length := by omega
      have e1 := (took_br hbl hb l1 l2).2 (by rw [show j - (p - c.b1) + 1 = j - (p - (c.b1 + 1)) by omega, g3 _ (by omega) (by omega)]; omega)
      have e2 := (F.num hbl (hp.mono (by omega)) (s := c.s1) (by omega) (by omega)).2.not.1 (not_not.2 e1)
      have e3 : W.ρ t (j - (p - c.b1)) (ans c.s1 0) = W.ρ t (n + 1) (ans c.s1 0) := by
        have := (to_head W hbl.le hb (by omega)).2.2.2 (ans c.s1 0) (.inr (by rw [h0]; unfold ans; omega))
        rw [this, h0, show j - (p - c.b1) - (c.b1 - c.j1) = n + 1 by omega]
      rw [e3, b3] at e2; exact ⟨by omega, fun h => e2 (.inr h)⟩
  rcases hpr with h | h
  · exact go _ h h1 (by omega) (by omega)
  · exact go _ h h2 (by omega) (by omega)

/-- **What comes of a claim**: if a ticket was good, the claim's numbers are its block and slice; else it failed. -/
theorem out (hq : W.pc t (j + 1) = c.q) : ∃ i0 d g, c.In W t i0 (j + 1) ∧ W.tickets t c.m (j + 1) = W.tickets t c.m i0 ++ d ∧ Asked M E (home t) c.two d g ∧
    match g with
    | none => W.ρ t (j + 1) c.f = 1
    | some (x, a) => W.ρ t (j + 1) c.f = 0 ∧ W.ρ t (j + 1) c.bl = a / wide_ c.two ∧ W.ρ t (j + 1) c.sl = sliceOf c.two x a := by
  have X := F.text
  obtain ⟨o1, o2, o3, o4, o5, o6, o7, o8, o9, o10⟩ := X.ord
  obtain ⟨-, -, -, -, h0, -, -, h1, h2⟩ := X.heads
  have hl : c.q < len := by unfold len; unfold tlen at o10; omega
  have hpr := came_from W hj hq (by omega) (by omega) X.cuts.2.2.2
  rw [X.preds.2.2.2] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  have hh := home_lt t
  -- behind the second shuffle
  have go : ∀ p, W.pc t j = p → headOf p = c.s2 → c.s2 < p → p < c.q → ∃ i0 a, c.In W t i0 (j + 1) ∧ W.tickets t c.m (j + 1) = W.tickets t c.m i0 ++ [(c.two, home t, a), (c.two, 1 - home t, W.ρ t j (ans c.s2 0) % 2 ^ 32)] ∧ M ≤ a ∧ ¬E := fun p a1 a2 a3 a4 => by
    obtain ⟨g1, g2, g3, -⟩ := to_head W hj.le a1 (by omega)
    have e := heard_block hj a1 (by omega) a2 a3 (X.tells (home t)).2 fun y b1 b2 => X.quiet_ (by omega) (by omega) (by omega) (by omega)
    have g0 : j - (p - headOf p) ≠ 0 := not_first W (t := t) (by rw [g2, a2]; omega)
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero g0
    obtain ⟨i0, a, b1, b2, b3⟩ := F.at3 (j := n) (by omega) (hp.mono (by omega)) (by rw [← a2, ← g2, hn])
    refine ⟨i0, a, Cl.In.block hj a1 (by omega) (by omega) o10 (by rw [hn]; exact b1), ?_, b3⟩
    rw [e, ← a2, hn, b2, List.append_assoc]; rfl
  have low : c.h0 ≤ W.pc t j ∧ W.pc t j < c.q := by rcases hpr with h | h | h <;> omega
  rcases hpr with h | h | h
  · -- at home, and no second try
    obtain ⟨g1, g2, g3, g4⟩ := to_head W hj.le h (by omega)
    rw [h0] at g1 g2 g3 g4
    have g0 : j - (c.b1 - c.j1) ≠ 0 := not_first W (t := t) (by rw [g2]; omega)
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero g0
    obtain ⟨i0, a, b1, b2, b3, b4⟩ := F.at2 (j := n) (by omega) (hp.mono (by omega)) (by rw [← g2, hn])
    have hIn : c.In W t i0 (j + 1) := Cl.In.block hj h (by omega) (by omega) o10 (by rw [h0, hn]; exact b1)
    have hT : W.tickets t c.m (j + 1) = W.tickets t c.m i0 ++ [(c.two, home t, a)] := by
      rw [← b2]
      exact tickets_same (by omega) fun x b1 b2 => by rw [g3 x (by omega) (by omega)]; exact X.quiet_ (by omega) (by omega) (by omega) (by omega)
    have e3 : W.ρ t j (ans c.s1 0) % 2 ^ 32 = a := by rw [g4 _ (.inr (by unfold ans; omega)), hn]; exact b3
    have e1 := F.num hj hp (s := c.s1) low.1 low.2
    rw [e3] at e1
    obtain ⟨r, l1, l2⟩ := brOk_is X.brs.2.1
    have e2 := e1.2.1 ((took_br hj h l1 l2).1 (by rw [hq]; omega))
    have ef : W.ρ t (j + 1) c.f = _ := (edge_far W hj h hq rfl X.ed2.1 X.avoid.2.2.2).trans e1.1
    by_cases ha : a < M
    · refine ⟨i0, _, _, hIn, hT, .home ha, by rw [ef, ite_eq_right (by omega)], ?_, ?_⟩
      · rw [edge_far W hj h hq rfl X.ed2.2.1 (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; have := X.avoid4.2.2.2.2; unfold ans; unfold len at hl; omega)]
        exact (g4 _ (.inl X.avoid4.2.2.2.2.1)).trans (by rw [hn]; exact (b4 ha).1)
      · rw [edge_far W hj h hq rfl X.ed2.2.2 (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; have := X.avoid4.2.2.2.2; unfold ans; unfold len at hl; omega)]
        exact (g4 _ (.inl X.avoid4.2.2.2.2.2)).trans (by rw [hn]; exact (b4 ha).2)
    · exact ⟨i0, _, none, hIn, hT, .none (by omega) (e2.resolve_left ha), by change _ = 1; rw [ef, ite_eq_left (by omega)]⟩
  · obtain ⟨i0, a, b1, b2, b3, b4⟩ := go _ h h1 (by omega) (by omega)
    obtain ⟨r, l1, l2⟩ := brOk_is X.brs.2.2
    have e1 := (took_br hj h l1 l2).1 (by rw [hq]; omega)
    rw [(F.num hj hp (s := c.s2) low.1 low.2).1] at e1
    exact ⟨i0, _, none, b1, b2, .both b3 b4 (ite10 e1), edge_far W hj h hq rfl X.ed3 rfl⟩
  · obtain ⟨i0, a, b1, b2, b3, b4⟩ := go _ h h2 (by omega) (by omega)
    obtain ⟨g1, g2, g3, g4⟩ := to_head W hj.le h (by omega)
    rw [h2] at g1 g2 g3 g4
    obtain ⟨r, l1, l2⟩ := brOk_is X.brs.2.2
    have hb : W.pc t (j - (c.q - 1 - (c.s2 + 3))) = c.s2 + 3 := by rw [g3 _ (by omega) (by omega)]; omega
    have hbl : j - (c.q - 1 - (c.s2 + 3)) < (W.runs t).length := by omega
    have e1 := (took_br hbl hb l1 l2).2 (by rw [show j - (c.q - 1 - (c.s2 + 3)) + 1 = j - (c.q - 1 - (c.s2 + 4)) by omega, g3 _ (by omega) (by omega)]; omega)
    rw [(F.num hbl (hp.mono (by omega)) (s := c.s2) (by omega) (by omega)).1] at e1
    have e2 := ite01 e1
    have e3 : W.ρ t (j - (c.q - 1 - (c.s2 + 3))) (ans c.s2 0) = W.ρ t j (ans c.s2 0) := by
      obtain ⟨-, -, c1⟩ := ans_back W hbl.le hb (s := c.s2) (by omega) (by omega) (by omega)
      obtain ⟨-, -, c2⟩ := ans_back W hj.le h (s := c.s2) (by omega) (by omega) (by omega)
      rw [c1, c2]; congr 2; omega
    rw [e3] at e2
    have h3 := cta_num (W := W) (t := t) hj.le
    refine ⟨i0, _, _, b1, b2, .away b3 b4 (Nat.lt_of_not_le e2), edge_far W hj h hq rfl X.ed4.1 rfl, ?_, ?_⟩
    · rw [edge_far W hj h hq rfl X.ed4.2.1 X.avoid4.2.2.1, quo_num]
    · rw [edge_far W hj h hq rfl X.ed4.2.2 X.avoid4.2.2.2.1, (F.slices _ (by rw [h3]; exact W.set.cta t)).2, h3]; rfl
end Cl.Fit
end Lachesis.MegaMoeEightGpus
