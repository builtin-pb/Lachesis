import Kernels.MegaMoeEightGpus.LateA

/-!
# The last loop's rounds

A lane's rounds are counted by line 6361, over all its half rows; round `n` uses slot `n % 2`. A warp asks for the copy of round `n` once, by an election: at 5870 for a half row's first round, else at 6027, a round ahead. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

/-- The rounds that a lane has ended; the round whose copy it is about to bring. -/
abbrev trnL (W : World k C) (t : Thread k) (i : Nat) : Nat := cnt (W.st t) 6361 i
def bringL (W : World k C) (t : Thread k) (i : Nat) : Nat := trnL W t i + if W.pc t i < 6016 then 0 else 1
/-- The elections for a copy that a lane has been at. -/
def callL (W : World k C) (t : Thread k) (i : Nat) : Nat := cnt (W.st t) 5870 i + cnt (W.st t) 6027 i
/-- How often a lane had been at `K'` when it was last at `K`. -/
def lastCnt (st : Nat → State) (K K' : Nat) : Nat → Nat
  | 0 => 0
  | i + 1 => if (st i).pc = K then cnt st K' i else lastCnt st K K' i
/-- The rounds that a lane had ended when it began its half row. -/
abbrev baseL (W : World k C) (t : Thread k) (i : Nat) : Nat := lastCnt (W.st t) 5835 6361 i

/-- In a round: slot and phase are those of turn `y`, `r` is what is left of `m`, `y - b` rounds after the row's first. -/
def Turn (m b y s f r : Nat) : Prop := s = y % 2 ∧ f = y / 2 % 2 ∧ b ≤ y ∧ y - b ≤ (places m).length ∧ r = rest m (y - b)

/-- **What holds in the last loop**, at line `p`: with `x` elections made and `y` rounds ended, `b` of them before this half row; slot and phase, the ballot `B`, and what is left of it. -/
inductive LateN (p x y b s0 f0 B r0 s f r r' s2 f2 : Nat) : Prop
  | away (h : p < 5834 ∨ 6483 ≤ p)
  | start (h : p = 5834) (h1 : x = 0) (h2 : y = 0)
  | head (h : p = 5835) (h1 : x = y) (h2 : s0 = y % 2 ∧ f0 = y / 2 % 2)
  | look (h : 5836 ≤ p ∧ p < 5847) (h1 : x = y) (h2 : s0 = y % 2 ∧ f0 = y / 2 % 2) (h3 : b = y)
  | said (h : 5847 ≤ p ∧ p < 5871) (h1 : x = y) (h2 : s0 = y % 2 ∧ f0 = y / 2 % 2) (h3 : b = y) (v : 64 ≤ B ∧ B < 128)
  | pick (h : 5871 ≤ p ∧ p < 5898) (h1 : x = y + 1) (h2 : s0 = y % 2 ∧ f0 = y / 2 % 2) (h3 : b = y) (v : 64 ≤ B ∧ B < 128)
  | zero (h : 5898 ≤ p ∧ p < 6016) (h1 : x = y + 1) (h2 : s0 = y % 2 ∧ f0 = y / 2 % 2) (h3 : b = y) (v : 64 ≤ B ∧ B < 128) (h4 : r0 = B - 64)
  | turn (h : 6016 ≤ p ∧ p < 6020) (h1 : x = y + 1) (v : 64 ≤ B ∧ B < 128) (T : Turn (B - 64) b y s f r)
  | some_ (h : 6020 ≤ p ∧ p < 6028) (h1 : x = y + 1) (v : 64 ≤ B ∧ B < 128) (T : Turn (B - 64) b y s f r) (h0 : r ≠ 0)
  | more (h : 6028 ≤ p ∧ p < 6053) (h1 : x = y + 2) (v : 64 ≤ B ∧ B < 128) (T : Turn (B - 64) b y s f r) (h0 : r ≠ 0)
  | wait (h : 6053 ≤ p ∧ p < 6362) (h1 : r = 0 ∧ x = y + 1 ∨ r ≠ 0 ∧ x = y + 2) (v : 64 ≤ B ∧ B < 128) (T : Turn (B - 64) b y s f r) (h2 : r' = drop r)
  | past (h : 6362 ≤ p ∧ p < 6366) (h0 : 0 < y) (h1 : r = 0 ∧ x = y ∨ r ≠ 0 ∧ x = y + 1) (v : 64 ≤ B ∧ B < 128) (T : Turn (B - 64) b (y - 1) s f r) (h2 : r' = drop r)
  | again (h : p = 6366) (h0 : 0 < y) (h1 : r ≠ 0 ∧ x = y + 1) (v : 64 ≤ B ∧ B < 128) (T : Turn (B - 64) b (y - 1) s f r) (h2 : r' = drop r)
  | done (h : 6367 ≤ p ∧ p < 6483) (h1 : x = y) (v : 64 ≤ B ∧ B < 128) (h2 : s2 = y % 2 ∧ f2 = y / 2 % 2) (h3 : y = b + (places (B - 64)).length + 1)

/-- So of thread `t`. -/
def LateIs (W : World k C) (t : Thread k) (i : Nat) : Prop :=
  LateN (W.pc t i) (callL W t i) (trnL W t i) (baseL W t i) (W.ρ t i 164001) (W.ρ t i 164002) (W.ρ t i 46868) (W.ρ t i 165024) (W.ρ t i 165392) (W.ρ t i 165393) (W.ρ t i 165394) (W.ρ t i 165792) (W.ρ t i 166048) (W.ρ t i 166161)

/-- A round's numbers in the next one. -/
theorem Turn.next {m b y s f r : Nat} (hm : m < 64) (h : Turn m b y s f r) (h0 : r ≠ 0) : Turn m b (y + 1) (AluOp.apply (.xor 32) [s, 1]) (AluOp.apply (.xor 32) [f, s]) (drop r) := by
  obtain ⟨rfl, rfl, h1, h2, rfl⟩ := h
  have h3 := (not_congr (rest_zero hm h2)).1 h0
  obtain ⟨x1, x2⟩ := xor_turn' y
  exact ⟨x2, x1, by omega, by omega, by rw [show y + 1 - b = y - b + 1 by omega]; rfl⟩

theorem Turn.lt {m b y s f r : Nat} (hm : m < 64) (h : Turn m b y s f r) : r < 64 := by
  obtain ⟨-, -, -, h2, rfl⟩ := h
  exact (rest_all m hm _ (by have := places_le m; omega)).2.2
theorem Turn.zero {m b y s f r : Nat} (hm : m < 64) (h : Turn m b y s f r) (h0 : r % 2 ^ 32 = 0) : r = 0 := by have := h.lt hm; omega

set_option hygiene false in
/-- What a line of the region at hand leaves as it is. -/
local macro "as_was" : tactic => `(tactic| (
  try replace cx := cx.resolve_left fun h' => by clear * - h h'; omega
  try replace cy := cy.resolve_left fun h' => by clear * - h h'; omega
  try replace cb := cb.resolve_left fun h' => by clear * - h h'; omega
  try replace eH := eH.resolve_left fun h' => by clear * - h h'; omega
  try replace eB := eB.resolve_left fun h' => by clear * - h h'; omega
  try replace e0 := e0.resolve_left fun h' => by clear * - h h'; omega
  try replace eT := eT.resolve_left fun h' => by clear * - h h'; omega
  try replace e' := e'.resolve_left fun h' => by clear * - h h'; omega))

section
variable {p x y b s0 f0 B r0 s f r r' s2 f2 x1 y1 b1 S0 F0 B1 R0 S F R R' S2 F2 : Nat}
/-- A line on. -/
theorem LateN.on (I : LateN p x y b s0 f0 B r0 s f r r' s2 f2) (hp : 5834 ≤ p ∧ p < 6482) (h66 : p ≠ 6366) (cx : (p = 5870 ∨ p = 6027) ∧ x1 = x + 1 ∨ ¬(p = 5870 ∨ p = 6027) ∧ x1 = x) (cy : p = 6361 ∧ y1 = y + 1 ∨ p ≠ 6361 ∧ y1 = y) (cb : p = 5835 ∧ b1 = y ∨ p ≠ 5835 ∧ b1 = b)
    (eH : p = 5834 ∧ S0 = 0 ∧ F0 = 0 ∨ p ≠ 5834 ∧ S0 = s0 ∧ F0 = f0) (eB : p = 5846 ∧ 64 ≤ B1 ∧ B1 < 128 ∨ p ≠ 5846 ∧ B1 = B) (e0 : p = 5897 ∧ R0 = drop B ∨ p ≠ 5897 ∧ R0 = r0)
    (eT : p = 6015 ∧ S = s0 ∧ F = f0 ∧ R = r0 ∨ p ≠ 6015 ∧ S = s ∧ F = f ∧ R = r) (e' : p = 6052 ∧ R' = drop r ∨ p ≠ 6052 ∧ R' = r') (e2 : S2 = s2 ∧ F2 = f2) (c1 : p = 6019 → r ≠ 0) (c2 : p = 6365 → r ≠ 0) : LateN (p + 1) x1 y1 b1 S0 F0 B1 R0 S F R R' S2 F2 := by
  obtain ⟨rfl, rfl⟩ := e2
  rcases I with h | ⟨h, h1, h2⟩ | ⟨h, h1, h2⟩ | ⟨h, h1, h2, h3⟩ | ⟨h, h1, h2, h3, v⟩ | ⟨h, h1, h2, h3, v⟩ | ⟨h, h1, h2, h3, v, h4⟩ | ⟨h, h1, v, T⟩ | ⟨h, h1, v, T, h0⟩ | ⟨h, h1, v, T, h0⟩ | ⟨h, h1, v, T, h2⟩ | ⟨h, h0, h1, v, T, h2⟩ | ⟨h, h0, h1, v, T, h2⟩ | ⟨h, h1, v, h2, h3⟩
  all_goals as_was
  · exfalso; omega
  · exact .head (by omega) (by omega) (by omega)
  · exact .look (by omega) (by omega) (by omega) (by omega)
  · by_cases hp' : p = 5846
    · exact .said (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact .look (by omega) (by omega) (by omega) (by omega)
  · by_cases hp' : p = 5870
    · exact .pick (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact .said (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hp' : p = 5897
    · obtain ⟨m, hm, rfl⟩ : ∃ m < 64, B = 64 + m := ⟨B - 64, by omega, by omega⟩
      rw [(sel_all m hm).2] at e0
      exact .zero (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    · exact .pick (by omega) (by omega) (by omega) (by omega) (by omega)
  · by_cases hp' : p = 6015
    · obtain ⟨-, rfl, rfl, rfl⟩ := eT.resolve_right fun h => h.1 hp'
      obtain rfl : y1 = y := by omega
      obtain rfl : B1 = B := by omega
      refine .turn (by omega) (by omega) v ⟨h2.1, h2.2, by omega, by omega, ?_⟩
      rw [show y1 - b1 = 0 by omega]; exact h4
    · exact .zero (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  all_goals
    obtain ⟨-, rfl⟩ := eB
    obtain ⟨-, rfl⟩ := cb
    obtain ⟨-, rfl, rfl, rfl⟩ := eT
  · obtain rfl : y1 = y := by omega
    by_cases hp' : p = 6019
    · exact .some_ (by omega) (by omega) v T (c1 hp')
    · exact .turn (by omega) (by omega) v T
  · obtain rfl : y1 = y := by omega
    by_cases hp' : p = 6027
    · exact .more (by omega) (by omega) v T h0
    · exact .some_ (by omega) (by omega) v T h0
  · obtain rfl : y1 = y := by omega
    by_cases hp' : p = 6052
    · exact .wait (by omega) (.inr ⟨h0, by omega⟩) v T (by omega)
    · exact .more (by omega) (by omega) v T h0
  · obtain rfl : R' = r' := by omega
    by_cases hp' : p = 6361
    · obtain rfl : y1 = y + 1 := by omega
      exact .past (by omega) (by omega) (by omega) v (by rw [Nat.add_sub_cancel]; exact T) h2
    · obtain rfl : y1 = y := by omega
      exact .wait (by omega) (by omega) v T h2
  · obtain rfl : R' = r' := by omega
    obtain rfl : y1 = y := by omega
    by_cases hp' : p = 6365
    · exact .again (by omega) h0 (by have := c2 hp'; omega) v T h2
    · exact .past (by omega) h0 (by omega) v T h2
  · exact absurd h h66
  · exact .done (by omega) (by omega) v (by omega) (by omega)

/-- A jump. -/
theorem LateN.jump {q : Nat} (I : LateN p x y b s0 f0 B r0 s f r r' s2 f2) (hq : q ≠ 5835 → S0 = s0 ∧ F0 = f0) (h0 : q ≠ 5898 → R0 = r0) (h1 : q ≠ 6016 → S = s ∧ F = f ∧ R = r) (h' : q ≠ 6053 → R' = r') (h2 : q ≠ 6367 → S2 = s2 ∧ F2 = f2)
    (hj : p = 5838 ∧ q = 5843 ∨ p = 5856 ∧ q = 5858 ∨ p = 5862 ∧ q = 5898 ∧ B % 2 ^ 32 = 0 ∨ p = 5874 ∧ q = 5894 ∨ p = 6011 ∧ q = 6367 ∧ B % 2 ^ 32 = 0 ∨ p = 6019 ∧ q = 6053 ∧ r % 2 ^ 32 = 0 ∧ R' = 0 ∨ p = 6031 ∧ q = 6049 ∨
      p = 6365 ∧ q = 6367 ∧ r % 2 ^ 32 = 0 ∧ S2 = AluOp.apply (.xor 32) [s, 1] ∧ F2 = AluOp.apply (.xor 32) [f, s] ∨ p = 6366 ∧ q = 6016 ∧ S = AluOp.apply (.xor 32) [s, 1] ∧ F = AluOp.apply (.xor 32) [f, s] ∧ R = r' ∨ p = 6481 ∧ q = 5835 ∧ S0 = s2 ∧ F0 = f2) :
    LateN q x y b S0 F0 B R0 S F R R' S2 F2 := by
  rcases hj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, h⟩ | ⟨rfl, rfl, h, e⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl, h, e1, e2⟩ | ⟨rfl, rfl, e1, e2, e3⟩ | ⟨rfl, rfl, e1, e2⟩
  · obtain ⟨rfl, rfl⟩ := hq (by decide)
    rcases I with h | ⟨h⟩ | ⟨h⟩ | ⟨h, a1, a2, a3⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ <;> first | exact .look (by decide) a1 a2 a3 | (exfalso; omega)
  · obtain ⟨rfl, rfl⟩ := hq (by decide)
    rcases I with h | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h, a1, a2, a3, v⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ <;> first | exact .said (by decide) a1 a2 a3 v | (exfalso; omega)
  · exfalso; rcases I with h | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h, a1, a2, a3, v⟩ | ⟨h, a1, a2, a3, v⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ <;> omega
  · obtain ⟨rfl, rfl⟩ := hq (by decide)
    rcases I with h | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h, a1, a2, a3, v⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ <;> first | exact .pick (by decide) a1 a2 a3 v | (exfalso; omega)
  · exfalso; rcases I with h | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h, a1, a2, a3, v⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ <;> omega
  · obtain ⟨rfl, rfl, rfl⟩ := h1 (by decide)
    rcases I with h | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h3, a1, v, T⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ <;> first | exact .wait (by decide) (.inl ⟨T.zero (by omega) h, a1⟩) v T (by rw [T.zero (by omega) h, drop_zero]; exact e) | (exfalso; omega)
  · obtain ⟨rfl, rfl, rfl⟩ := h1 (by decide)
    rcases I with h | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h, a1, v, T, h0⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ <;> first | exact .more (by decide) a1 v T h0 | (exfalso; omega)
  · rcases I with h | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h3, h0, a1, v, T, a2⟩ | ⟨h⟩ | ⟨h⟩
    all_goals first | (exfalso; omega) | skip
    have h := T.zero (by omega) h
    obtain ⟨rfl, rfl, g1, g2, g3⟩ := T
    obtain ⟨x1, x2⟩ := xor_turn' (y - 1)
    rw [Nat.sub_add_cancel h0] at x1 x2
    have g4 := (rest_zero (by omega) g2).1 (g3.symm.trans h)
    exact .done (by decide) (by omega) v ⟨e1.trans x2, e2.trans x1⟩ (by omega)
  · rcases I with h | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h3, h0, a1, v, T, a2⟩ | ⟨h⟩
    all_goals first | (exfalso; omega) | skip
    have g := T.next (by omega) a1.1
    rw [Nat.sub_add_cancel h0, ← a2, ← e1, ← e2, ← e3] at g
    exact .turn (by decide) (by omega) v g
  · rcases I with h | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h, a1, v, a2, a3⟩ <;> first | exact .head rfl a1 ⟨e1.trans a2.1, e2.trans a2.2⟩ | (exfalso; omega)
end

namespace World
theorem half_sel : AluOp.apply .selp [6, 4294967295, 0] = 4294967295 ∧ AluOp.apply .selp [6, 4294967295, 1] = 6 ∧ AluOp.apply (.setp .gt 32 true) [4294967295, 4294967295] = 0 ∧ AluOp.apply (.setp .gt 32 true) [6, 4294967295] = 1 := by decide +kernel
/-- What each lane says at the ballot. -/
def saysT : Term := .binary (.setp .gt 32 true) (.var 164256) (.lit 4294967295)
theorem ballot_tabs : (line 5846 = (none, .vote .ballot 5196 (.reg 5194) false (.reg 5195)) ∧ rd (bankAt 5846) (.reg 5194) = some saysT) ∧ headOf 5846 = 5843 ∧ predT 5843 = [5838, 5842] ∧ (164256, some (Term.unary .mov (.ternary .selp (.lit 6) (.lit 4294967295) (.binary (.setp .eq 32 false) (.unary .mov (.var 2)) (.lit 6))))) ∈ edge 5838 5843 ∧
    (line 5838 = (some (5187, true), .bra 5843) ∧ look (bankAt 5838) 5187 = some (.binary (.setp .gt 32 false) (.unary .mov (.var 2)) (.lit 5))) ∧ headOf 5842 ≤ 5838 := by decide +kernel
/-- **A lane from the seventh on says no, and the seventh yes**: they have no expert to look up. -/
theorem says_none {u : Thread k} {i : Nat} (hi : i < (W.runs u).length) (hp : W.Past u i) (h : W.pc u i = 5846) (hl : 6 ≤ ln u) : saysT.eval (W.ρ u i) = if ln u = 6 then 1 else 0 := by
  obtain ⟨-, a1, a2, a3, ⟨a4, a5⟩, a6⟩ := ballot_tabs
  obtain ⟨h1, h2⟩ := at_head W hi.le h (by decide) a1 (by decide)
  obtain ⟨m, hm⟩ := stepped h1 (by decide) (by decide)
  have hml : m < (W.runs u).length := by omega
  rw [hm] at h1 h2
  have h3 := came_from W hml h1 (by decide) (by decide) (by decide +kernel)
  rw [a2] at h3
  have h4 : W.pc u m = 5838 := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h3
    refine h3.resolve_right fun h5 => ?_
    have := passed_br hml.le h5 (by decide) a6 (by decide) a4 a5 (by decide) (by decide)
    simp only [Term.eval, op_mov, op_gt, ln_num hml.le] at this
    have := ite01 this; have := ln_lt u; omega
  have h5 := edge_far W hml h4 h1 rfl a3 (by decide)
  have h6 := h2 164256 (.inl (by decide))
  obtain ⟨b1, b2, b3, b4⟩ := half_sel
  have := ln_lt u
  simp only [saysT, Term.eval, h6, h5, op_mov, op_eq, ln_num hml.le]
  by_cases h7 : ln u = 6
  · rw [ite_eq_left (by omega), ite_eq_left h7, b2, b4]
  · rw [ite_eq_right (by omega), ite_eq_right h7, b1, b3]

/-- **The ballot**: 64 and what the first six lanes say. -/
theorem ballot_is {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hpc : W.pc t i = 5846) :
    ∃ m < 64, W.ρ t (i + 1) 46868 = 64 + m ∧ ∀ q < 6, ∃ n, Says W t i q saysT n ∧ (m.testBit q = true ↔ n ≠ 0) := by
  have hpi := hp.mono (Nat.le_succ i)
  obtain ⟨⟨l1, l2⟩, -⟩ := ballot_tabs
  obtain ⟨ins, g1, g2⟩ := vote_all hi hpi (hp i (Nat.lt_succ_self i)) (by rw [hpc]; exact l1) (by rw [hpc]; exact l2)
  have e0 : W.ρ t (i + 1) 46868 = voteOf .ballot ins := by
    rw [ans_is W hi (by decide) (by rw [hpc]; decide), hpc, l1]
    change ((W.st t (i + 1)).regs 5196).getD 0 = _
    rw [g1, Option.getD_some]
  have said : ∀ q : Fin 32, 6 ≤ q.val → (ins q).any (·.arg != 0) = decide (q.val = 6) := fun q hq => by
    obtain ⟨n, ⟨u, i', d1, d2, d3, d4, d5, d6, d7, d8⟩, d9⟩ := g2 q
    rw [d9, d8, says_none d4 d5 (d7.trans hpc) (by omega), d3]
    by_cases h : q.val = 6 <;> simp [h]
  obtain ⟨m, hm, h1, h2⟩ := ballot_bits ins (by rw [said 6 (by decide)]; rfl) fun q hq => by rw [said q (by omega)]; exact decide_eq_false (by omega)
  refine ⟨m, hm, e0.trans h1, fun q hq => ?_⟩
  obtain ⟨n, d, d9⟩ := g2 ⟨q, by omega⟩
  exact ⟨n, d, by rw [h2 ⟨q, by omega⟩ hq, d9]; simp⟩

/-- Whence a line of the loop is reached. -/
theorem late_pred {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (h : 5835 ≤ W.pc t (i + 1) ∧ W.pc t (i + 1) < 6483) :
    (5834 ≤ W.pc t i ∧ W.pc t (i + 1) = W.pc t i + 1 ∧ W.pc t i ≠ 6366 ∧ W.pc t i ≠ 6482) ∨ W.pc t i = 5838 ∧ W.pc t (i + 1) = 5843 ∨ W.pc t i = 5856 ∧ W.pc t (i + 1) = 5858 ∨ W.pc t i = 5862 ∧ W.pc t (i + 1) = 5898 ∨ W.pc t i = 5874 ∧ W.pc t (i + 1) = 5894 ∨ W.pc t i = 6011 ∧ W.pc t (i + 1) = 6367 ∨
      W.pc t i = 6019 ∧ W.pc t (i + 1) = 6053 ∨ W.pc t i = 6031 ∧ W.pc t (i + 1) = 6049 ∨ W.pc t i = 6365 ∧ W.pc t (i + 1) = 6367 ∨ W.pc t i = 6366 ∧ W.pc t (i + 1) = 6016 ∨ W.pc t i = 6481 ∧ W.pc t (i + 1) = 5835 := by
  have g2 := ((W.way t).came hi (by change W.pc t (i + 1) < tlen; unfold tlen; omega) (by change W.pc t (i + 1) ≠ 0; omega)).2
  change W.pc t i ∈ (match cutOf (W.pc t (i + 1)) with | some _ => predT (W.pc t (i + 1)) | none => [W.pc t (i + 1) - 1]) at g2
  generalize W.pc t i = p at *
  generalize W.pc t (i + 1) = q at *
  have g3 := List.all_eq_true.1 late_from (q - 5835) (List.mem_range.2 (by omega))
  simp only [show 5835 + (q - 5835) = q by omega] at g3
  have g3 := List.all_eq_true.1 g3 p g2
  rw [Bool.or_eq_true] at g3
  rcases g3 with g3 | g3
  · simp only [Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq, Nat.beq_eq, Bool.not_eq_true', List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_false_iff, beq_dec, decide_eq_false_iff_not] at g3
    exact .inl ⟨g3.1.1.1, g3.1.2, by omega, by omega⟩
  · simp only [lateJ, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq] at g3
    right
    rcases g3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
/-- The loop's numbers change at their heads alone. -/
theorem late_keep {t : Thread k} {i v H : Nat} (hi : i < (W.runs t).length) (hv : (v, H) ∈ lateV) (h : 5835 ≤ W.pc t (i + 1) ∧ W.pc t (i + 1) < 6483) (hne : W.pc t (i + 1) ≠ H) : W.ρ t (i + 1) v = W.ρ t i v := by
  have hv1 := (by decide : ∀ x ∈ lateV, 100000 ≤ x.1) _ hv
  have hl := (W.way t).pc_lt hi
  refine (W.way t).keep hi (by unfold ans; unfold len at hl; dsimp only at hv1; omega) ?_
  by_contra ho
  have h6 := List.all_eq_true.1 (List.all_eq_true.1 lateV_ok _ hv) (W.pc t (i + 1)) (List.mem_range.2 (by unfold len; omega))
  dsimp only at h6
  rw [show ownBy (W.pc t (i + 1)) v = true from Bool.eq_true_of_not_eq_false ho] at h6; exact hne (by simpa using h6)
theorem late_counts {t : Thread k} {i : Nat} : (W.pc t i = 6361 ∧ trnL W t (i + 1) = trnL W t i + 1 ∨ W.pc t i ≠ 6361 ∧ trnL W t (i + 1) = trnL W t i) ∧ ((W.pc t i = 5870 ∨ W.pc t i = 6027) ∧ callL W t (i + 1) = callL W t i + 1 ∨ ¬(W.pc t i = 5870 ∨ W.pc t i = 6027) ∧ callL W t (i + 1) = callL W t i) ∧
    (W.pc t i = 5835 ∧ baseL W t (i + 1) = trnL W t i ∨ W.pc t i ≠ 5835 ∧ baseL W t (i + 1) = baseL W t i) := by
  obtain ⟨p, hpc⟩ : ∃ p, (W.st t i).pc = p := ⟨_, rfl⟩
  rw [show W.pc t i = p from hpc]
  refine ⟨?_, ?_, ?_⟩
  · simp only [trnL, cnt, hpc]; by_cases h : p = 6361 <;> simp [h]
  · simp only [callL, cnt, hpc]; by_cases h : p = 5870 <;> by_cases h' : p = 6027 <;> simp [h, h'] <;> omega
  · simp only [baseL, lastCnt, hpc]; by_cases h : p = 5835 <;> simp [h]

/-- **The last loop**, everywhere. -/
theorem late_is {t : Thread k} : ∀ {i}, i ≤ (W.runs t).length → W.Past t i → LateIs W t i := by
  have T := W.way t
  intro i
  induction i with
  | zero =>
    intro _ _
    refine .away ?_
    have h0 : W.pc t 0 = (env k t).entry := T.pc0
    rcases T.code.cases with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
  | succ i ih =>
    intro hi hp
    have hi : i < (W.runs t).length := hi
    have I := ih hi.le (hp.mono (Nat.le_succ i))
    unfold LateIs at I ⊢
    obtain ⟨p, hpc⟩ : ∃ p, W.pc t i = p := ⟨_, rfl⟩
    obtain ⟨q, hqc⟩ : ∃ q, W.pc t (i + 1) = q := ⟨_, rfl⟩
    have hpc' : (W.st t i).pc = p := hpc
    have hqc' : (W.st t (i + 1)).pc = q := hqc
    rw [hpc] at I; rw [hqc]
    by_cases hq : q = 5834
    · have z : ∀ {K}, (∀ q < tlen, potOk (tab [(0, 286, 0), (1088, 1095, 0), (1102, 1107, 0), (3249, 3256, 0), (3257, 5835, 0), (6492, 6502, 0)]) [(K, 1)] q = true) → cnt (W.st t) K (i + 1) = 0 := fun hK => by
        have := T.pot hK (i := i + 1) hi (a := 0) (by rw [hqc', hq]; decide) (by rw [hqc', hq]; decide +kernel)
        simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at this; omega
      exact .start hq (by unfold callL; rw [z lz5870, z lz6027]) (z lz6361)
    by_cases hin : 5835 ≤ q ∧ q < 6483
    swap
    · exact .away (by omega)
    have g3 := late_pred hi (by rw [hqc]; exact hin)
    obtain ⟨cy, cx, cb⟩ := late_counts (W := W) (t := t) (i := i)
    rw [hpc] at cy cx cb g3
    rw [hqc] at g3
    have keep : ∀ {v H : Nat}, (v, H) ∈ lateV → q ≠ H → W.ρ t (i + 1) v = W.ρ t i v := fun hv hne => late_keep hi hv (by rw [hqc]; exact hin) (by rw [hqc]; exact hne)
    have eB : p ≠ 5846 → W.ρ t (i + 1) 46868 = W.ρ t i 46868 := fun h => keep_ans W hi (by decide) (by rw [hpc]; unfold ans; omega)
    have go : ∀ {p' q' v : Nat} {u : Term}, (v, some u) ∈ edge p' q' → u.avoids (ans p' 0) (ans p' 8) = true → p = p' → q = q' → W.ρ t (i + 1) v = u.eval (W.ρ t i) := fun h1 h2 h3 h4 => edge_far W hi (hpc.trans h3) (hqc.trans h4) rfl h1 h2
    obtain ⟨⟨a1, a2⟩, a3, a4⟩ := late_edgeA
    obtain ⟨b1, b2, b3⟩ := late_edgeB
    obtain ⟨c1, c2, c3⟩ := late_edgeC
    obtain ⟨d1, d2, d3⟩ := late_edgeD
    obtain ⟨e1, e2⟩ := late_edgeE
    obtain ⟨⟨r1, r2⟩, ⟨r3, r4⟩, ⟨r5, r6⟩, r7, r8⟩ := late_br
    have K1 := fun h => And.intro (keep (v := 164001) (H := 5835) (by decide) h) (keep (v := 164002) (H := 5835) (by decide) h)
    have K2 := fun h => keep (v := 165024) (H := 5898) (by decide) h
    have K3 := fun h => And.intro (keep (v := 165392) (H := 6016) (by decide) h) (And.intro (keep (v := 165393) (H := 6016) (by decide) h) (keep (v := 165394) (H := 6016) (by decide) h))
    have K4 := fun h => keep (v := 165792) (H := 6053) (by decide) h
    have K5 := fun h => And.intro (keep (v := 166048) (H := 6367) (by decide) h) (keep (v := 166161) (H := 6367) (by decide) h)
    rcases g3 with ⟨g4, g6, g7, g8⟩ | hx'
    · have g5 : p < 6483 := by omega
      subst g6
      refine I.on ⟨g4, by omega⟩ (by omega) cx cy cb ?_ ?_ ?_ ?_ ?_ (K5 (by omega)) (fun h => ?_) fun h => ?_
      · by_cases h : p = 5834
        · exact .inl ⟨h, go a1 rfl h (by omega), go a2 rfl h (by omega)⟩
        · exact .inr ⟨h, K1 (by omega)⟩
      · by_cases h : p = 5846
        · obtain ⟨m, hm, h1, -⟩ := ballot_is hi hp (hpc.trans h)
          exact .inl ⟨h, by omega, by omega⟩
        · exact .inr ⟨h, eB h⟩
      · by_cases h : p = 5897
        · exact .inl ⟨h, go b1 (by decide) h (by omega)⟩
        · exact .inr ⟨h, K2 (by omega)⟩
      · by_cases h : p = 6015
        · exact .inl ⟨h, go c1 (by decide) h (by omega), go c2 (by decide) h (by omega), go c3 (by decide) h (by omega)⟩
        · exact .inr ⟨h, K3 (by omega)⟩
      · by_cases h : p = 6052
        · exact .inl ⟨h, go b3 (by decide) h (by omega)⟩
        · exact .inr ⟨h, K4 (by omega)⟩
      · have := (took_br hi (hpc.trans h) r5 r6).2 (by rw [hqc]; omega)
        intro h0; simp only [Term.eval, op_eq, h0] at this; exact absurd this (by decide)
      · have := (took_br hi (hpc.trans h) r7 r8).2 (by rw [hqc]; omega)
        intro h0; simp only [Term.eval, op_eq, h0] at this; exact absurd this (by decide)
    · have h6 : p ≠ 5870 ∧ p ≠ 6027 ∧ p ≠ 6361 ∧ p ≠ 5835 ∧ p ≠ 5846 := by omega
      rw [eB h6.2.2.2.2, (cx.resolve_left (by omega)).2, (cy.resolve_left (by omega)).2, (cb.resolve_left (by omega)).2]
      have bz : ∀ {r u v}, line p = (some (r, true), .bra q) → look (bankAt p) r = some (.binary (.setp .eq 32 false) (.var v) (.lit 0)) → q ≠ p + 1 → u = W.ρ t i v → u % 2 ^ 32 = 0 := fun h1 h2 h3 h4 => by
        have := (took_br hi hpc h1 h2).1 (by rw [hqc]; exact h3)
        simp only [Term.eval, op_eq] at this
        rw [h4]; exact ite10 this
      refine I.jump K1 K2 K3 K4 K5 ?_
      rcases hx' with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
      · simp [h, h']
      · simp [h, h']
      · subst h h'; exact .inr (.inr (.inl ⟨rfl, rfl, bz r1 r2 (by decide) rfl⟩))
      · simp [h, h']
      · subst h h'; exact .inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, bz r3 r4 (by decide) rfl⟩))))
      · subst h h'; exact .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, bz r5 r6 (by decide) rfl, go b2 rfl rfl rfl⟩)))))
      · simp [h, h']
      · subst h h'; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, bz r7 r8 (by decide) rfl, go e1 (by decide) rfl rfl, go e2 (by decide) rfl rfl⟩)))))))
      · subst h h'; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, rfl, go d1 (by decide) rfl rfl, go d2 (by decide) rfl rfl, go d3 (by decide) rfl rfl⟩))))))))
      · subst h h'; exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, rfl, go a3 (by decide) rfl rfl, go a4 (by decide) rfl rfl⟩))))))))

/-- What is left of a ballot in a round is below 64. -/
theorem mask_le {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : 6016 ≤ W.pc t i ∧ W.pc t i < 6367) : W.ρ t i 165394 < 64 := by
  rcases late_is hi hp with h | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h, h1, v, T⟩ | ⟨h, h1, v, T, h0⟩ | ⟨h, h1, v, T, h0⟩ | ⟨h, h1, v, T, h2⟩ | ⟨h, h0, h1, v, T, h2⟩ | ⟨h, h0, h1, v, T, h2⟩ | ⟨h⟩ <;> first | exact T.lt (by omega) | (exfalso; omega)

/-! ## What the others take from it -/

/-- The slot that a copy is brought to is its round's, at 5892 and 5893; and at 6047 and 6048, with the phase, of the round after the next's wait. -/
theorem slot_in {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : 5871 ≤ W.pc t i ∧ W.pc t i < 5894) : W.ρ t i 164001 = bringL W t i % 2 := by
  have h1 : bringL W t i = trnL W t i := by unfold bringL; rw [ite_eq_left (by omega)]; rfl
  rw [h1]
  rcases late_is hi hp with h | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h, -, h2, -⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ <;> first | exact h2.1 | (exfalso; omega)
/-- In a round slot and phase are those of its number. -/
theorem slot_out {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : 6016 ≤ W.pc t i ∧ W.pc t i < 6362) : W.ρ t i 165392 = trnL W t i % 2 ∧ W.ρ t i 165393 = trnL W t i / 2 % 2 := by
  rcases late_is hi hp with h | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h, -, -, T⟩ | ⟨h, -, -, T, -⟩ | ⟨h, -, -, T, -⟩ | ⟨h, -, -, T, -⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ <;> first | exact ⟨T.1, T.2.1⟩ | (exfalso; omega)
theorem slot_next {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : 6016 ≤ W.pc t i ∧ W.pc t i < 6049) : AluOp.apply (.xor 32) [W.ρ t i 165392, 1] = bringL W t i % 2 := by
  have h1 : bringL W t i = trnL W t i + 1 := by unfold bringL; rw [ite_eq_right (by omega)]
  rw [h1, (slot_out hi hp (by omega)).1]; exact (xor_turn' _).2

/-- The elections before a line at which a copy is brought. -/
theorem ask_bring {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : 5871 ≤ W.pc t i ∧ W.pc t i < 5894 ∨ 6028 ≤ W.pc t i ∧ W.pc t i < 6049) : callL W t i = bringL W t i + 1 := by
  have e : bringL W t i = trnL W t i + if W.pc t i < 6016 then 0 else 1 := rfl
  rw [e]
  rcases late_is hi hp with h | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h, h1, -⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h, h1, -⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ <;> first | (split <;> omega) | (exfalso; omega)

/-- The lines at which a copy is brought, or its arrival made, with the election before. -/
def bringLs : List (Nat × Nat) := [(5892, 5870), (5893, 5870), (6047, 6027), (6048, 6027)]
theorem bring_ok : ∀ x ∈ bringLs, soleOk x.2 x.1 = true ∧ together x.2 = true ∧ sharedVar (ans x.2 0) = true ∧ x.2 < tlen ∧ (line x.2).2.mask.isSome ∧ ∃ y c m, line x.2 = (none, .elect y c m) := by
  have h : ∀ x ∈ bringLs, soleOk x.2 x.1 = true ∧ together x.2 = true ∧ sharedVar (ans x.2 0) = true ∧ x.2 < tlen ∧ (line x.2).2.mask.isSome := by decide +kernel
  exact fun x hx => ⟨(h x hx).1, (h x hx).2.1, (h x hx).2.2.1, (h x hx).2.2.2.1, (h x hx).2.2.2.2, sole_elect (h x hx).1⟩
/-- The election behind a line at which a copy is brought. -/
theorem bring_elect {t : Thread k} {i K : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hx : (W.pc t i, K) ∈ bringLs) : ∃ e < i, i = e + (W.pc t i - K) ∧ W.pc t e = K ∧ W.ρ t (e + 1) (ans K 0) = ln t ∧ callL W t e = bringL W t i := by
  obtain ⟨h1, -⟩ := bring_ok _ hx
  obtain ⟨a1, a2, a3, -, a5, -⟩ := sole hi rfl (W.clean hp) h1
  have hc := (by decide : ∀ x ∈ bringLs, 5870 ≤ x.2 ∧ x.2 < 6016 ∧ x.1 < 5894 ∧ 5871 ≤ x.1 ∧ x.2 = 5870 ∨ x.2 = 6027 ∧ 6028 ≤ x.1 ∧ x.1 < 6049) _ hx
  dsimp only at hc a1 a2 a3 a5
  have T := W.way t
  have hh : headOf (W.pc t i) ≤ K := by
    unfold soleOk at h1; split at h1
    · simp only [Bool.and_eq_true, ble_dec, decide_eq_true_eq] at h1; exact h1.1.1.2
    · cases h1
  refine ⟨i - (W.pc t i - K), by omega, by omega, a3, a5, ?_⟩
  have h2 := ask_bring hi.le hp (by omega)
  have h3 := (late_counts (W := W) (t := t) (i := i - (W.pc t i - K))).2.1
  rw [a3] at h3
  have h4 : callL W t i = callL W t (i - (W.pc t i - K) + 1) := by
    have : ∀ K', K' = 5870 ∨ K' = 6027 → cnt (W.st t) K' i = cnt (W.st t) K' (i - (W.pc t i - K) + 1) := fun K' hK' => ((W.way t).cnt_same (by omega) fun m m1 m2 hm => by
      obtain ⟨-, b1, -⟩ := T.at_ (p := W.pc t i) (q := W.pc t i - (i - m)) hi.le rfl (T.pc_lt hi) (by omega) (by omega)
      rw [show i - (W.pc t i - (W.pc t i - (i - m))) = m by omega, hm] at b1
      omega).symm
    unfold callL; rw [this _ (.inl rfl), this _ (.inr rfl)]
  omega

/-- Two mates' elections for one round's copy are one election. -/
theorem ask_one {t u : Thread k} (hm : Mate t u) {i j : Nat} (hi : i < (W.runs t).length) (hj : j < (W.runs u).length) (hp : W.Past t (i + 1)) (hp' : W.Past u (j + 1)) (h1 : W.pc t i = 5870 ∨ W.pc t i = 6027) (h2 : W.pc u j = 5870 ∨ W.pc u j = 6027) (hn : callL W t i = callL W u j) :
    W.pc t i = W.pc u j ∧ Tog (env k t).code.length (W.st t) (W.st u) (W.ρ t) (W.ρ u) i j := by
  have mk : ∀ K, K = 5870 ∨ K = 6027 → (line K).2.mask.isSome ∧ together K = true := by rintro K (rfl | rfl) <;> decide +kernel
  have key : ∀ {t u : Thread k} {i j : Nat}, Mate t u → i < (W.runs t).length → j < (W.runs u).length → W.Past t (i + 1) → W.Past u (j + 1) → (W.pc t i = 5870 ∨ W.pc t i = 6027) → (W.pc u j = 5870 ∨ W.pc u j = 6027) → callL W t i = callL W u j → ¬(W.st u j).meets < (W.st t i).meets := fun {t u i j} hm hi hj hp hp' h1 h2 hn hlt => by
    have h3 := meets_next hj hp' (mk _ h2).1
    have h4 := fun {K} (hK : together K = true) => behind_cnt hm (F := j + 1) hi hj (hp.mono (Nat.le_succ i)) hp' (mk _ h1).1 (by omega) hK
    have h5 := h4 (mk 5870 (.inl rfl)).2
    have h6 := h4 (mk 6027 (.inr rfl)).2
    have h7 := (late_counts (W := W) (t := u) (i := j)).2.1
    unfold callL at *; omega
  have a := key hm hi hj hp hp' h1 h2 hn
  have b := key hm.symm hj hi hp' hp h2 h1 hn.symm
  exact at_meet hm hi hj (hp.mono (Nat.le_succ i)) (hp'.mono (Nat.le_succ j)) (mk _ h1).1 (mk _ h2).1 (by omega)

/-- **One lane of a warp brings a round's copy, and once**; and likewise arrives for it: never both at 5892 and at 6047. -/
theorem late_lone {t u : Thread k} (hm : Mate t u) {i j : Nat} (hi : i < (W.runs t).length) (hj : j < (W.runs u).length) (hp : W.Past t i) (hp' : W.Past u j)
    (h1 : W.pc t i ∈ [5892, 6047] ∧ W.pc u j ∈ [5892, 6047] ∨ W.pc t i ∈ [5893, 6048] ∧ W.pc u j ∈ [5893, 6048]) (hn : bringL W t i = bringL W u j) : t = u ∧ i = j := by
  have fact : ∀ p, p ∈ [5892, 6047] ∨ p ∈ [5893, 6048] → ∃ K, (p, K) ∈ bringLs ∧ (K = 5870 ∨ K = 6027) := by
    intro p h
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with (rfl | rfl) | rfl | rfl <;> first | exact ⟨5870, by decide, .inl rfl⟩ | exact ⟨6027, by decide, .inr rfl⟩
  obtain ⟨K, k1, k2⟩ := fact _ (h1.imp And.left And.left)
  obtain ⟨K', k1', k2'⟩ := fact _ (h1.imp And.right And.right)
  obtain ⟨e, e1, e2, e3, e4, e5⟩ := bring_elect hi hp k1
  obtain ⟨e', e1', e2', e3', e4', e5'⟩ := bring_elect hj hp' k1'
  obtain ⟨g1, g2⟩ := ask_one hm (show e < _ by omega) (show e' < _ by omega) (hp.mono e1) (hp'.mono e1') (by rw [e3]; exact k2) (by rw [e3']; exact k2') (by rw [e5, e5', hn])
  obtain rfl : K = K' := by rw [← e3, ← e3', g1]
  obtain ⟨-, b2, b3, -, -, b6⟩ := bring_ok _ k1
  obtain ⟨rfl, rfl⟩ := elected_one hm b2 b3 b6 (show e < _ by omega) (show e' < _ by omega) (hp.mono e1) (hp'.mono e1') e3 e3' (g2.cnt K b2) e4 e4'
  refine ⟨rfl, ?_⟩
  have : W.pc t i = W.pc t j := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, bringLs, Prod.mk.injEq] at h1 k1 k1'; omega
  omega

/-- How many elections there have been, region by region. -/
theorem ask_look {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : 5835 ≤ W.pc t i ∧ W.pc t i < 5871) : callL W t i = trnL W t i := by
  rcases late_is hi hp with h | ⟨h⟩ | ⟨h, h1, -⟩ | ⟨h, h1, -⟩ | ⟨h, h1, -⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ <;> first | exact h1 | (exfalso; omega)
theorem ask_zero {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : 5898 ≤ W.pc t i ∧ W.pc t i < 6020) : callL W t i = trnL W t i + 1 := by
  rcases late_is hi hp with h | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h, h1, -⟩ | ⟨h, h1, -⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ <;> first | exact h1 | (exfalso; omega)
theorem ask_left {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : 6053 ≤ W.pc t i ∧ W.pc t i < 6362) (h0 : W.ρ t i 165394 ≠ 0) : callL W t i = trnL W t i + 2 := by
  rcases late_is hi hp with h | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h, h1, -⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ <;> first | exact (h1.resolve_left fun h2 => h0 h2.1).2 | (exfalso; omega)
theorem again_left {t : Thread k} {i : Nat} (hi : i ≤ (W.runs t).length) (hp : W.Past t i) (h : W.pc t i = 6366) : W.ρ t i 165394 ≠ 0 := by
  rcases late_is hi hp with h | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h⟩ | ⟨h, -, h1, -⟩ | ⟨h⟩ <;> first | exact h1.1 | (exfalso; omega)

/-- At record `i'` the lane met its warp behind the election of the one who brings round `n`'s copy. -/
def Brought (W : World k C) (t : Thread k) (i n : Nat) : Prop := ∃ i' < i, W.pc t i' = 5894 ∧ trnL W t i' = n ∨ W.pc t i' = 6049 ∧ trnL W t i' + 1 = n
theorem Brought.mono {t : Thread k} {i n : Nat} (h : Brought W t i n) : Brought W t (i + 1) n := let ⟨i', h1, h2⟩ := h; ⟨i', by omega, h2⟩
/-- A lane in a round has met its warp behind that election; and, where a copy is left, behind the next. -/
theorem brought {t : Thread k} : ∀ {i}, i ≤ (W.runs t).length → W.Past t i → (5895 ≤ W.pc t i ∧ W.pc t i < 6362 → Brought W t i (trnL W t i)) ∧
    (6050 ≤ W.pc t i ∧ W.pc t i < 6362 → W.ρ t i 165394 ≠ 0 → Brought W t i (trnL W t i + 1)) ∧ (6362 ≤ W.pc t i ∧ W.pc t i < 6367 → W.ρ t i 165394 ≠ 0 → Brought W t i (trnL W t i)) := by
  intro i
  induction i with
  | zero =>
    intro _ _
    have h0 : W.pc t 0 = (env k t).entry := (W.way t).pc0
    have : W.pc t 0 = 0 ∨ W.pc t 0 = 6503 := by rcases (W.way t).code.cases with ⟨-, h⟩ | ⟨-, h⟩ <;> omega
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> omega
  | succ i ih =>
    intro hi hp
    have hi : i < (W.runs t).length := hi
    have hpi := hp.mono (Nat.le_succ i)
    obtain ⟨I1, I2, I3⟩ := ih hi.le hpi
    by_cases hin : 5895 ≤ W.pc t (i + 1) ∧ W.pc t (i + 1) < 6367
    swap
    · refine ⟨fun h => ?_, fun h => ?_, fun h => ?_⟩ <;> omega
    have g := late_pred hi (by omega)
    obtain ⟨cy, cx, -⟩ := late_counts (W := W) (t := t) (i := i)
    have hr : W.pc t (i + 1) ≠ 6016 → W.ρ t (i + 1) 165394 = W.ρ t i 165394 := fun h => late_keep (H := 6016) hi (by decide) (by omega) h
    have here : ∀ {n}, W.pc t i = 5894 ∧ trnL W t i = n ∨ W.pc t i = 6049 ∧ trnL W t i + 1 = n → Brought W t (i + 1) n := fun h => ⟨i, Nat.lt_succ_self i, h⟩
    refine ⟨fun h => ?_, fun h h0 => ?_, fun h h0 => ?_⟩
    · by_cases h1 : W.pc t i = 5894
      · exact here (.inl ⟨h1, by omega⟩)
      by_cases h2 : W.pc t i = 6366
      · have h3 := again_left hi.le hpi h2
        have := (I3 (by omega) h3).mono
        rwa [show trnL W t (i + 1) = trnL W t i by omega]
      by_cases h3 : W.pc t i = 5862
      · exfalso
        have a := ask_look hi.le hpi (by omega)
        have b := ask_zero (i := i + 1) hi hp (by omega)
        omega
      have := (I1 (by omega)).mono
      rwa [show trnL W t (i + 1) = trnL W t i by omega]
    · rw [hr (by omega)] at h0
      by_cases h1 : W.pc t i = 6049
      · exact here (.inr ⟨h1, by omega⟩)
      by_cases h2 : W.pc t i = 6019
      · exfalso
        have a := ask_zero hi.le hpi (by omega)
        have b := ask_left (i := i + 1) hi hp (by omega) (by rw [hr (by omega)]; exact h0)
        omega
      have := (I2 (by omega) h0).mono
      rwa [show trnL W t (i + 1) = trnL W t i by omega]
    · rw [hr (by omega)] at h0
      by_cases h1 : W.pc t i = 6361
      · have := (I2 (by omega) h0).mono
        rwa [show trnL W t (i + 1) = trnL W t i + 1 by omega]
      · have := (I3 (by omega) h0).mono
        rwa [show trnL W t (i + 1) = trnL W t i by omega]

/-- **Whoever waits for a round's copy** has a mate that has brought it, at `p`, and one that has arrived for it, at `p + 1`; `p` is 5892 or 6047. -/
theorem late_filled {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (h : 5895 ≤ W.pc t i ∧ W.pc t i < 6362) : ∃ p ∈ [5892, 6047], ∀ q ∈ [p, p + 1], ∃ (u : Thread k) (j : Nat), Mate u t ∧ W.pc u j = q ∧ j < (W.runs u).length ∧ W.Past u j ∧ W.Done u j ∧ bringL W u j = trnL W t i := by
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := come_both
  obtain ⟨i', a1, ⟨a2, a3⟩ | ⟨a2, a3⟩⟩ := (brought hi.le hp).1 h
  · refine ⟨5892, by decide, fun q hq => ?_⟩
    obtain ⟨d1, d2, d3⟩ := come_ok q hq
    have hr := (by decide : ∀ q ∈ [5892, 5893], 5892 ≤ q ∧ q < 5894) q hq
    have h0 := (W.way t).pot ask5870 (i := i') (by omega) (a := 1) (by rw [show (W.st t i').pc = 5894 from a2]; decide) (by rw [show (W.st t i').pc = 5894 from a2]; decide +kernel)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h0
    obtain ⟨u, j, e1, e2, e3, e4, e5, e6⟩ := chosen_at d1 d2 (by omega) hr.2 c1 c2 c3 d3 ask5870 (β := 1) (by decide +kernel) (show i' < _ by omega) (hp.mono a1) a2 (by omega)
    refine ⟨u, j, e1, e2, e3, e4, e5, ?_⟩
    have := e6 6361 c7 (.inr (by decide))
    unfold bringL; rw [ite_eq_left (by omega), ← a3]; exact this
  · refine ⟨6047, by decide, fun q hq => ?_⟩
    obtain ⟨d1, d2, d3⟩ := come_ok' q hq
    have hr := (by decide : ∀ q ∈ [6047, 6048], 6047 ≤ q ∧ q < 6049) q hq
    have h0 := (W.way t).pot ask6027 (i := i') (by omega) (a := 1) (by rw [show (W.st t i').pc = 6049 from a2]; decide) (by rw [show (W.st t i').pc = 6049 from a2]; decide +kernel)
    simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h0
    obtain ⟨u, j, e1, e2, e3, e4, e5, e6⟩ := chosen_at d1 d2 (by omega) hr.2 c4 c5 c6 d3 ask6027 (β := 1) (by decide +kernel) (show i' < _ by omega) (hp.mono a1) a2 (by omega)
    refine ⟨u, j, e1, e2, e3, e4, e5, ?_⟩
    have := e6 6361 c7 (.inr (by decide))
    unfold bringL; rw [ite_eq_right (by omega), ← a3]; exact congrArg (· + 1) this
end World
end Lachesis.MegaMoeEightGpus
