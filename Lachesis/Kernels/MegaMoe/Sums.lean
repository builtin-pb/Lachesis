import Kernels.MegaMoe.Heard
import Kernels.MegaMoe.Own7

/-! # Which expert a block of numbers is, and how many rows it has

The scheduler's lane `e` below 16 knows expert `e`'s rows, `N e`; it has `blk (N e)` blocks. Five shuffles give each lane the sum of the blocks up to its own; one lane finds the block between two sums; from it all take the block's rows. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

theorem blk_low {n : Nat} (h : n ≤ 17280) : blk n = (n + 239) / 240 := by unfold blk; omega
/-- What lane `l` knows. -/
def nOf (N : Nat → Nat) (l : Nat) : Nat := if l < 16 then N l else 0
def sumTo (N : Nat → Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => sumTo N m + blk (nOf N m)
/-- The sum over the last `2 ^ k` lanes up to `l`. -/
def lev (N : Nat → Nat) : Nat → Nat → Nat
  | 0, l => blk (nOf N l)
  | k + 1, l => (if l < 2 ^ k then 0 else lev N k (l - 2 ^ k)) + lev N k l
theorem lev_sum (N : Nat → Nat) : ∀ k l, sumTo N (l + 1) = lev N k l + sumTo N (l + 1 - 2 ^ k)
  | 0, l => by simp [sumTo, lev, Nat.add_comm]
  | k + 1, l => by
    have h1 := lev_sum N k l
    simp only [lev]
    have hp : 0 < 2 ^ k := Nat.two_pow_pos k
    have h2k : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [Nat.pow_succ]; omega
    split
    · rename_i h
      rw [show l + 1 - 2 ^ (k + 1) = 0 by omega]
      rw [show l + 1 - 2 ^ k = 0 by omega] at h1
      omega
    · rename_i h
      have h2 := lev_sum N k (l - 2 ^ k)
      rw [show l - 2 ^ k + 1 = l + 1 - 2 ^ k by omega, show l + 1 - 2 ^ k - 2 ^ k = l + 1 - 2 ^ (k + 1) by omega] at h2
      omega
theorem sumTo_mono (N : Nat → Nat) {a b : Nat} (h : a ≤ b) : sumTo N a ≤ sumTo N b := by
  induction b with
  | zero => rw [Nat.le_zero.1 h]
  | succ b ih => rcases Nat.lt_or_eq_of_le h with h1 | rfl
                 · exact (ih (by omega)).trans (Nat.le_add_right _ _)
                 · exact le_rfl
theorem lev_le (N : Nat → Nat) {k l : Nat} (h : l < 32) : lev N k l ≤ sumTo N 32 := by
  have := lev_sum N k l; have := sumTo_mono N (show l + 1 ≤ 32 by omega); omega
theorem lev_five (N : Nat → Nat) {l : Nat} (h : l < 32) : lev N 5 l = sumTo N (l + 1) := by
  have := lev_sum N 5 l; rw [show l + 1 - 2 ^ 5 = 0 by omega] at this; exact this.symm
theorem nOf_le {N : Nat → Nat} (hN : ∀ e < 16, N e ≤ 17280) (l : Nat) : nOf N l ≤ 17280 := by unfold nOf; split <;> [exact hN _ ‹_›; decide]
theorem sum_blk {N : Nat → Nat} (h : N 0 + N 1 + N 2 + N 3 + N 4 + N 5 + N 6 + N 7 + N 8 + N 9 + N 10 + N 11 + N 12 + N 13 + N 14 + N 15 ≤ 17280) : sumTo N 32 ≤ 88 := by
  have hb : ∀ n, n ≤ 17280 → 240 * blk n ≤ n + 239 := fun n h => by rw [blk_low h]; omega
  have h0 : blk 0 = 0 := by decide
  have h16 : sumTo N 32 = sumTo N 16 := by simp [sumTo, nOf, h0]
  rw [h16]
  simp only [sumTo, nOf, show (0 : Nat) < 16 by decide, show (1 : Nat) < 16 by decide, show (2 : Nat) < 16 by decide, show (3 : Nat) < 16 by decide, show (4 : Nat) < 16 by decide, show (5 : Nat) < 16 by decide, show (6 : Nat) < 16 by decide, show (7 : Nat) < 16 by decide, show (8 : Nat) < 16 by decide, show (9 : Nat) < 16 by decide, show (10 : Nat) < 16 by decide, show (11 : Nat) < 16 by decide, show (12 : Nat) < 16 by decide, show (13 : Nat) < 16 by decide, show (14 : Nat) < 16 by decide, show (15 : Nat) < 16 by decide, ite_true]
  have a0 := hb (N 0) (by omega); have a1 := hb (N 1) (by omega); have a2 := hb (N 2) (by omega); have a3 := hb (N 3) (by omega)
  have a4 := hb (N 4) (by omega); have a5 := hb (N 5) (by omega); have a6 := hb (N 6) (by omega); have a7 := hb (N 7) (by omega)
  have a8 := hb (N 8) (by omega); have a9 := hb (N 9) (by omega); have a10 := hb (N 10) (by omega); have a11 := hb (N 11) (by omega)
  have a12 := hb (N 12) (by omega); have a13 := hb (N 13) (by omega); have a14 := hb (N 14) (by omega); have a15 := hb (N 15) (by omega)
  generalize blk (N 0) = b0 at *; generalize blk (N 1) = b1 at *; generalize blk (N 2) = b2 at *; generalize blk (N 3) = b3 at *
  generalize blk (N 4) = b4 at *; generalize blk (N 5) = b5 at *; generalize blk (N 6) = b6 at *; generalize blk (N 7) = b7 at *
  generalize blk (N 8) = b8 at *; generalize blk (N 9) = b9 at *; generalize blk (N 10) = b10 at *; generalize blk (N 11) = b11 at *
  generalize blk (N 12) = b12 at *; generalize blk (N 13) = b13 at *; generalize blk (N 14) = b14 at *; generalize blk (N 15) = b15 at *
  omega

/-- The terms of the five sums, from line `s` on. -/
def levT (s : Nat) : Nat → Term
  | 0 => blkT
  | k + 1 => .binary (.add 32) (.ternary .selp (.lit 0) (.var (ans (s + 3 * k) 0)) (match k with | 0 => .binary (.setp .eq 32 false) (.var 2) (.lit 0) | _ => .binary (.setp .lt 32 false) (.var 2) (.lit (2 ^ k)))) (levT s k)
def upOk (s k : Nat) : Bool := match line (s + 3 * k) with
  | (none, .shfl .up x p a (.imm dd) (.imm 0) _) => !(Nat.beq x p) && Nat.beq dd (2 ^ k) && (rd (bankAt (s + 3 * k)) a).any fun t => sameT (strip t) (levT s k)
  | _ => false
theorem up1 : (List.range 5).all (upOk 1324) = true := by decide +kernel
theorem up2 : (List.range 5).all (upOk 2635) = true := by decide +kernel
theorem hd1 : ((List.range 36).all fun q => Nat.ble (headOf (1324 + q)) 1324) = true := by decide +kernel
theorem hd2 : ((List.range 36).all fun q => Nat.ble (headOf (2635 + q)) 2635) = true := by decide +kernel
theorem ups_ok : ∀ s ∈ [1324, 2635], (List.range 5).all (upOk s) = true ∧ ((List.range 36).all fun q => Nat.ble (headOf (s + q)) s) = true := by
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with rfl | rfl
  · exact ⟨up1, hd1⟩
  · exact ⟨up2, hd2⟩

namespace World
/-- The scheduler's lanes know their experts' rows at these lines. -/
def Knows (W : World k d C) (N : Nat → Nat) (s : Nat) : Prop := ∀ (u : Thread k) (j : Nat), j < (W.runs u).length → W.Past u j → s ≤ W.pc u j → W.pc u j < s + 36 → W.ρ u j 119200 = nOf N (ln u)

theorem line_up {s k : Nat} (h : upOk s k = true) : ∃ x p a m, line (s + 3 * k) = (none, .shfl .up x p a (.imm (2 ^ k)) (.imm 0) m) ∧ x ≠ p ∧ ∃ ta, rd (bankAt (s + 3 * k)) a = some ta ∧ ∀ ρ, ta.eval ρ = (levT s k).eval ρ := by
  unfold upOk at h
  split at h
  · rename_i x p a dd m hl
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_dec, decide_eq_true_eq, decide_eq_false_iff_not] at h
    obtain ⟨⟨h1, rfl⟩, h3⟩ := h
    obtain ⟨t, h4, h5⟩ := (Option.any_eq_true _ _).1 h3
    exact ⟨x, p, a, m, hl, h1, t, h4, fun ρ => by rw [← sameT_eq h5, strip_eval]⟩
  · cases h

/-- What a line gave, seen later in its block. -/
theorem ans_seen (W : World k d C) {t : Thread k} {i p q : Nat} (hi : i < (W.runs t).length) (hpc : W.pc t i = p) (h1 : headOf p ≤ q) (h2 : q < p) :
    i - (p - q) < (W.runs t).length ∧ i - (p - q) < i ∧ W.pc t (i - (p - q)) = q ∧ ∀ n < 8, W.ρ t i (ans q n) = (((Instr.dsts (line q).2)[n]?).bind (W.st t (i - (p - q) + 1)).regs).getD 0 := by
  have T := W.way t
  have hl : p < len := hpc ▸ T.pc_lt hi
  obtain ⟨m1, m2, m3, m4⟩ := T.at_ (q := q) hi.le hpc hl h1 h2
  refine ⟨m3, by omega, m2, fun n hn => ?_⟩
  have f1 := T.still' (q := q + 1) hi.le hpc hl (by omega) (by omega) (t := .var (ans q n)) (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; omega)
  have f1 : W.ρ t i (ans q n) = W.ρ t (i - (p - (q + 1))) (ans q n) := f1
  have m2 : W.pc t (i - (p - q)) = q := m2
  rw [f1, show i - (p - (q + 1)) = i - (p - q) + 1 by omega, ans_is W m3 (by unfold ans; unfold len at hl; omega) (by rw [m2]; unfold ans; omega), m2, show ans q n - ans q 0 = n by unfold ans; omega]

theorem level {N : Nat → Nat} (hN : ∀ e < 16, N e ≤ 17280) (hB : sumTo N 32 ≤ 88) {s : Nat} (hs : s ∈ [1324, 2635]) (hK : Knows W N s) : ∀ m ≤ 5, ∀ (u : Thread k) (j : Nat), j < (W.runs u).length → W.Past u j → s + 3 * m ≤ W.pc u j + 2 → s ≤ W.pc u j → W.pc u j < s + 36 → (levT s m).eval (W.ρ u j) = lev N m (ln u) := by
  have hok := ups_ok s hs
  have hsl : s + 36 < len := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hs; unfold len; omega
  intro m
  induction m with
  | zero =>
    intro _ u j hj hp _ h1 h2
    change blkT.eval (W.ρ u j) = _
    rw [blk_eval, hK u j hj hp h1 h2]; rfl
  | succ m ih =>
    intro hm u j hj hp h0 h1 h2
    have IH := ih (by omega)
    obtain ⟨x, p, a, m', hl, hxp, ta, hrd, hta⟩ := line_up (List.all_eq_true.1 hok.1 m (List.mem_range.2 (by omega)))
    have hhead := List.all_eq_true.1 hok.2 (W.pc u j - s) (List.mem_range.2 (by omega))
    rw [ble_dec, decide_eq_true_eq, show s + (W.pc u j - s) = W.pc u j by omega] at hhead
    obtain ⟨a1, a2, a3, a4⟩ := ans_seen W hj rfl (q := s + 3 * m) (by omega) (by omega)
    generalize j - (W.pc u j - (s + 3 * m)) = i0 at a1 a2 a3 a4
    have hln := ln_lt u
    have h2m : 2 ^ m < 32 := by have : 2 ^ m ≤ 2 ^ 4 := Nat.pow_le_pow_right (by decide) (by omega); omega
    obtain ⟨n, ⟨u', i', -, -, b3, b4, b5, -, b7, b8⟩, hreg⟩ := shfl_up a1 (hp.mono a2.le) (hp i0 a2) h2m (by rw [a3]; exact hl) hxp (by rw [a3]; exact hrd)
    have b9 := IH u' i' b4 b5 (by rw [b7, a3]; omega) (by rw [b7, a3]; omega) (by rw [b7, a3]; omega)
    have hlt : ∀ l < 32, lev N m l < 2 ^ 32 := fun l hl => (lev_le N hl).trans_lt (hB.trans_lt (by decide))
    have hv : W.ρ u j (ans (s + 3 * m) 0) = lev N m (if 2 ^ m ≤ ln u then ln u - 2 ^ m else ln u) := by
      rw [a4 0 (by decide), hl]
      change ((W.st u (i0 + 1)).regs x).getD 0 = _
      rw [hreg, b8, hta, b9, b3, Option.getD_some, Nat.mod_eq_of_lt]
      have := Nat.two_pow_pos m
      refine hlt _ ?_; split <;> omega
    have hc : (match m with | 0 => Term.binary (.setp .eq 32 false) (.var 2) (.lit 0) | _ => Term.binary (.setp .lt 32 false) (.var 2) (.lit (2 ^ m))).eval (W.ρ u j) = if ln u < 2 ^ m then 1 else 0 := by
      have hn : W.ρ u j 2 = ln u := ln_num hj.le
      cases m with
      | zero => simp only [Term.eval, hn, op_eq, Nat.pow_zero, Nat.lt_one_iff, Nat.zero_mod, Nat.mod_eq_of_lt (show ln u < 2 ^ 32 by omega)]
      | succ m => simp only [Term.eval, hn, op_lt, Nat.mod_eq_of_lt (show ln u < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show 2 ^ (m + 1) < 2 ^ 32 by omega)]
    have e1 : (levT s (m + 1)).eval (W.ρ u j) = AluOp.apply (.add 32) [AluOp.apply .selp [0, W.ρ u j (ans (s + 3 * m) 0), (match m with | 0 => Term.binary (.setp .eq 32 false) (.var 2) (.lit 0) | _ => Term.binary (.setp .lt 32 false) (.var 2) (.lit (2 ^ m))).eval (W.ρ u j)], (levT s m).eval (W.ρ u j)] := rfl
    rw [e1, hc, hv, IH u j hj hp (by omega) h1 h2, op_add, op_sel]
    have hz := lev_le N (k := m + 1) (l := ln u) hln
    simp only [lev] at hz ⊢
    by_cases hc : ln u < 2 ^ m
    · rw [ite_eq_left hc] at hz ⊢
      rw [ite_eq_left hc, ite_eq_right (by decide)]
      exact Nat.mod_eq_of_lt (by omega)
    · rw [ite_eq_right hc] at hz ⊢
      rw [ite_eq_right hc, ite_eq_left rfl, ite_eq_left (by omega)]
      exact Nat.mod_eq_of_lt (by omega)
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.level
