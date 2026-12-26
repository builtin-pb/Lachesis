import Kernels.MegaMoe.Sums

/-! # The rows of a task's block -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- Rows are cut into blocks of `per`, all full but the last. -/
def most (n : Nat) : Nat := if (n + 239) % 2 ^ 32 < 240 then 1 else blk n
def per (n : Nat) : Nat := (max ((n + most n - 1) / most n + 15) 16) / 16 * 16

theorem step239 {n q : Nat} (h0 : 0 < n) (h : n ≤ 17280) (hq : q < blk n) : 1 ≤ min (n - q * per n) (per n) ∧ min (n - q * per n) (per n) ≤ 240 ∧ q * per n ≤ n ∧ per n ≤ 240 := by
  rw [blk_low h] at hq
  have hm : most n = (n + 239) / 240 := by
    unfold most; rw [blk_low h]; split <;> omega
  unfold per
  rw [hm]
  obtain ⟨m, hm⟩ : ∃ m, m = (n + 239) / 240 := ⟨_, rfl⟩
  rw [← hm] at hq ⊢
  have h1 : 240 * m ≤ n + 239 ∧ n + 239 < 240 * m + 240 := by omega
  have hm72 : m ≤ 72 := by omega
  have hm0 : 0 < m := by omega
  obtain ⟨c, hc⟩ : ∃ c, c = (n + m - 1) / m := ⟨_, rfl⟩
  rw [← hc]
  have h2 : m * c ≤ n + m - 1 := by rw [hc]; exact Nat.mul_div_le _ _
  have h3 : n + m - 1 < m * c + m := by rw [hc]; exact Nat.lt_mul_div_succ _ hm0 |>.trans_eq (by ring)
  have h4 : c ≤ 240 := by
    by_contra h5
    have : m * 241 ≤ m * c := Nat.mul_le_mul_left _ (by omega)
    omega
  have h5 : 1 ≤ c := by
    by_contra h6; rw [show c = 0 by omega] at h3; omega
  -- all blocks but the last are full
  have h6 : (max (c + 15) 16) / 16 * 16 ≤ c + 15 ∧ c ≤ (max (c + 15) 16) / 16 * 16 ∧ (max (c + 15) 16) / 16 * 16 ≤ 240 := by omega
  obtain ⟨p, hp⟩ : ∃ p, p = (max (c + 15) 16) / 16 * 16 := ⟨_, rfl⟩
  have hp16 : p = 16 * (p / 16) := by omega
  rw [← hp] at h6 ⊢
  have key : q * p < n := by
    have h7 : q * p ≤ (m - 1) * p := Nat.mul_le_mul_right _ (by omega)
    refine h7.trans_lt ?_
    clear hm hc
    by_cases h8 : 15 ≤ m
    · have : p ≤ 240 := h6.2.2
      have := Nat.mul_le_mul_left (m - 1) this
      omega
    · obtain ⟨e, rfl⟩ : ∃ e, p = 16 * e := ⟨_, hp16⟩
      interval_cases m <;> omega
  omega

theorem mask16 {x : Nat} (h : x < 2 ^ 32) : x &&& 4294967280 = x / 16 * 16 := by
  rw [show (4294967280 : Nat) = (2 ^ 28 - 1) <<< 4 by decide, show x / 16 * 16 = (x >>> 4) <<< 4 by rw [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow]]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_and, Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one]
  by_cases h4 : 4 ≤ i
  · rw [show 4 + (i - 4) = i by omega]
    by_cases h32 : i - 4 < 28
    · simp [h4, h32]
    · simp [Nat.testBit_lt_two_pow (h.trans_le (Nat.pow_le_pow_right (by decide) (show 32 ≤ i by omega)))]
  · simp [h4]

/-- The two claims: from which line on, and the number of the block. -/
def picks : List (Nat × Nat) := [(1324, 120481), (2635, 137890)]
def offT (s b : Nat) : Term := .binary (.sub 32) (.var b) (.binary (.sub 32) (.var (ans (s + 14) 0)) blkT)
def perT : Term := .binary (.and 32) (.binary (.max 32 false) (.binary (.add 32) (.var 9764) (.lit 15)) (.lit 16)) (.lit 4294967280)
def voteT (s b : Nat) : Term := .binary (.and 1) (.binary (.setp .lt 32 false) (.var 2) (.lit 16)) (.binary (.and 1) (.binary (.setp .lt 32 false) (.var b) (.var (ans (s + 14) 0))) (.binary (.setp .ge 32 false) (.var b) (.binary (.sub 32) (.var (ans (s + 14) 0)) blkT)))
def laneT (s : Nat) : Term := .unary (.bfind 32 false true) (.unary (.brev 32) (.var (ans (s + 21) 0)))
def rowsT (s b : Nat) : Term := .binary (.min 32 false) (.binary (.sub 32) (.var 119200) (.binary (.mulLo 32) (offT s b) perT)) perT
def pickOk (s b : Nat) : Bool := (raw (s + 14)).any (fun t => sameT (strip t) (levT s 5) && t.avoids (ans (s + 14) 0) (ans (s + 35) 8)) &&
  (match line (s + 21) with | (none, .vote .ballot _ a false _) => (rd (bankAt (s + 21)) a).any fun t => sameT (strip t) (voteT s b) | _ => false) &&
  (match line (s + 35) with | (none, .shfl .idx x p a q (.imm 31) _) => !(Nat.beq x p) && (rd (bankAt (s + 35)) a).any (fun t => sameT (strip t) (rowsT s b)) && (rd (bankAt (s + 35)) q).any fun t => sameT (strip t) (laneT s) | _ => false) &&
  (match line (s + 33) with | (none, .shfl .idx x p a q (.imm 31) _) => !(Nat.beq x p) && (rd (bankAt (s + 33)) a).any (fun t => sameT (strip t) (.var 2)) && (rd (bankAt (s + 33)) q).any fun t => sameT (strip t) (laneT s) | _ => false) && sharedVar b
theorem pick1 : pickOk 1324 120481 = true := by decide +kernel
theorem pick2 : pickOk 2635 137890 = true := by decide +kernel

theorem ballot_one : ∀ e : Fin 32, ((List.finRange 32).filter fun k => decide (k = e)).foldl (fun a k => a + 2 ^ k.val) 0 = 2 ^ e.val := by decide +kernel
theorem lowest : ∀ e < 32, AluOp.apply (.bfind 32 false true) [AluOp.apply (.brev 32) [2 ^ e]] = e := by decide +kernel
theorem ballot_is {ins : Offers} (e : Fin 32) (h : ∀ q, (ins q).any (·.arg != 0) = decide (q = e)) : voteOf .ballot ins = 2 ^ e.val := by
  unfold voteOf
  rw [show (fun k => (ins k).any (·.arg != 0)) = fun k => decide (k = e) from funext h]
  exact ballot_one e

/-- The lane whose blocks hold block `b`. -/
theorem which {N : Nat → Nat} {b : Nat} (hb : b < sumTo N 32) : ∃ e < 16, sumTo N e ≤ b ∧ b < sumTo N (e + 1) := by
  have h0 : ∀ m, 16 ≤ m → sumTo N m = sumTo N 16 := fun m hm => by
    induction m with
    | zero => omega
    | succ m ih =>
      rcases Nat.lt_or_eq_of_le hm with h | h
      · rw [sumTo, ih (by omega)]; simp only [nOf, show ¬m < 16 by omega, ite_false]; rfl
      · rw [← h]
  rw [h0 32 (by decide)] at hb
  have key : ∀ m, b < sumTo N m → ∃ e < m, sumTo N e ≤ b ∧ b < sumTo N (e + 1) := fun m => by
    induction m with
    | zero => intro h; cases h
    | succ m ih =>
      intro h
      by_cases h1 : b < sumTo N m
      · obtain ⟨e, h2, h3⟩ := ih h1; exact ⟨e, by omega, h3⟩
      · exact ⟨m, by omega, by omega, h⟩
  exact key 16 hb

theorem sum_one {N : Nat → Nat} {b l e : Nat} (h1 : sumTo N l ≤ b) (h2 : b < sumTo N (l + 1)) (h3 : sumTo N e ≤ b) (h4 : b < sumTo N (e + 1)) : l = e := by
  rcases lt_trichotomy l e with h | h | h
  · have := sumTo_mono N (show l + 1 ≤ e by omega); omega
  · exact h
  · have := sumTo_mono N (show e + 1 ≤ l by omega); omega

theorem and_bits (a b c : Prop) [Decidable a] [Decidable b] [Decidable c] : (((if a then 1 else 0) &&& ((if b then 1 else 0) &&& (if c then 1 else 0)) % 2 ^ 1) % 2 ^ 1 ≠ 0) ↔ a ∧ b ∧ c := by
  by_cases ha : a <;> by_cases hb : b <;> by_cases hc : c <;> simp [ha, hb, hc]

/-- What a lane says at the vote. -/
theorem vote_num {N : Nat → Nat} {l b P : Nat} (hl : l < 32) (hP : P = sumTo N (l + 1)) (hB : sumTo N 32 ≤ 88) (hb : b ≤ 88) {B : Nat} (hBl : B = blk (nOf N l)) :
    (AluOp.apply (.and 1) [AluOp.apply (.setp .lt 32 false) [l, 16], AluOp.apply (.and 1) [AluOp.apply (.setp .lt 32 false) [b, P], AluOp.apply (.setp .ge 32 false) [b, AluOp.apply (.sub 32) [P, B]]]] ≠ 0) ↔ l < 16 ∧ sumTo N l ≤ b ∧ b < sumTo N (l + 1) := by
  have h1 : sumTo N (l + 1) = sumTo N l + blk (nOf N l) := rfl
  have h2 := sumTo_mono N (show l + 1 ≤ 32 by omega)
  rw [op_sub _ _ _ (show B ≤ P by omega), op_lt, op_lt, op_ge, op_and, op_and]
  rw [Nat.mod_eq_of_lt (show l < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show b < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show P < 2 ^ 32 by omega), Nat.mod_mod, Nat.mod_eq_of_lt (show P - B < 2 ^ 32 by omega), show 16 % 2 ^ 32 = 16 by rfl]
  rw [and_bits]
  constructor
  · rintro ⟨h3, h4, h5⟩; exact ⟨h3, by omega, by omega⟩
  · rintro ⟨h3, h4, h5⟩; exact ⟨h3, by omega, by omega⟩

/-- The rows that the lane of an expert says. -/
theorem rows_num {n o p : Nat} (hn : n ≤ 17280) (h1 : o * p ≤ n) (hp : p ≤ 240) (ho : o ≤ 88) : AluOp.apply (.min 32 false) [AluOp.apply (.sub 32) [n, AluOp.apply (.mulLo 32) [o, p]], p] = min (n - o * p) p := by
  have h2 : o * p ≤ 88 * 240 := Nat.mul_le_mul ho hp
  rw [op_mul, Nat.mod_eq_of_lt (show o * p < 2 ^ 32 by omega), op_sub _ _ _ h1, op_min, Nat.mod_mod, Nat.mod_eq_of_lt (show n - o * p < 2 ^ 32 by omega), Nat.mod_eq_of_lt (show p < 2 ^ 32 by omega)]

theorem per_num {n c : Nat} (hn : n ≤ 17280) (hc : c = (n + most n - 1) / most n) : AluOp.apply (.and 32) [AluOp.apply (.max 32 false) [AluOp.apply (.add 32) [c, 15], 16], 4294967280] = per n := by
  have hm : 1 ≤ most n ∧ most n ≤ 73 := by unfold most; rw [blk_low hn]; split <;> omega
  have h1 : c ≤ n + most n - 1 := by rw [hc]; exact Nat.div_le_self _ _
  rw [op_add, op_max, Nat.mod_mod, Nat.mod_eq_of_lt (show c + 15 < 2 ^ 32 by omega), show 16 % 2 ^ 32 = 16 by rfl, op_and, mask16 (by omega), Nat.mod_eq_of_lt (by omega), hc]; rfl

namespace World
/-- What the scheduler's lanes know of their experts. -/
def Knows2 (W : World k d C) (N : Nat → Nat) (s : Nat) : Prop := ∀ (u : Thread k) (j : Nat), j < (W.runs u).length → W.Past u j → s ≤ W.pc u j → W.pc u j < s + 36 → W.ρ u j 119200 = nOf N (ln u) ∧ W.ρ u j 9764 = (nOf N (ln u) + most (nOf N (ln u)) - 1) / most (nOf N (ln u))

/-- Mates at one meeting have the same numbers where the text says so. -/
theorem same_at {t u : Thread k} {i i' : Nat} (h1 : u.1 = t.1) (h2 : wp u = wp t) (hi : i < (W.runs t).length) (hi' : i' < (W.runs u).length) (hp : W.Past t i) (hp' : W.Past u i') (hpc : W.pc u i' = W.pc t i) (hm : (line (W.pc t i)).2.mask.isSome) (hn : (W.st u i').meets = (W.st t i).meets) {v : Nat} (hv : sharedVar v = true) : W.ρ t i v = W.ρ u i' v := by
  obtain ⟨⟨hT, -⟩, -⟩ := (prem W).meet ⟨h1.symm, h2.symm⟩ hi hi' hp hp' (W.clean hp) (W.clean hp') hm (by rw [hpc]; exact hm) trivial hn.symm
  exact hT.same v hv

/-- **One lane finds the block**: its bit alone is in the ballot. -/
theorem voted {N : Nat → Nat} (hN : ∀ e < 16, N e ≤ 17280) (hB : sumTo N 32 ≤ 88) {s b : Nat} (hs : (s, b) ∈ picks) (hK : Knows2 W N s) {t : Thread k} {i p : Nat} (hi : i < (W.runs t).length) (hpi : W.Past t i) (hpc : W.pc t i = p) (hp1 : s + 21 < p) (hp2 : p < s + 36) (hb : W.ρ t i b < sumTo N 32) :
    ∃ e < 16, sumTo N e ≤ W.ρ t i b ∧ W.ρ t i b < sumTo N (e + 1) ∧ W.ρ t i (ans (s + 21) 0) = 2 ^ e := by
  have hs' : s ∈ [1324, 2635] := by simp only [picks, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hs ⊢; tauto
  have hok : pickOk s b = true := by
    simp only [picks, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hs
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact pick1; exact pick2]
  have hbig : 100000 ≤ b := by simp only [picks, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hs; omega
  have hsl : s + 36 < len := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'; unfold len; omega
  have hh : ∀ q < 36, headOf (s + q) ≤ s := fun q hq => by
    have := List.all_eq_true.1 (ups_ok s hs').2 q (List.mem_range.2 hq)
    rwa [ble_dec, decide_eq_true_eq] at this
  unfold pickOk at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨h1, h2⟩, -⟩, -⟩, h5⟩ := hok
  have hhp : headOf p ≤ s := by have := hh (p - s) (by omega); rwa [show s + (p - s) = p by omega] at this
  -- the sums that each lane has
  have hP : ∀ (u : Thread k) (j : Nat), j < (W.runs u).length → W.Past u j → s + 15 ≤ W.pc u j → W.pc u j < s + 36 → W.ρ u j (ans (s + 14) 0) = sumTo N (ln u + 1) := fun u j hj hpj h6 h7 => by
    obtain ⟨tm, g1, g2⟩ := (Option.any_eq_true _ _).1 h1
    rw [Bool.and_eq_true] at g2
    have g3 := (W.way u).gave_raw (q := s + 14) hj.le rfl ((W.way u).pc_lt hj) (by have := hh (W.pc u j - s) (by omega); rw [show s + (W.pc u j - s) = W.pc u j by omega] at this; change headOf (W.pc u j) ≤ _; omega) (by change s + 14 < W.pc u j; omega) g1
      (avoid_less g2.2 (by change ans (W.pc u j) 8 ≤ _; unfold ans; omega))
    rw [show W.ρ u j (ans (s + 14) 0) = _ from g3, ← strip_eval, sameT_eq g2.1, level hN hB hs' (fun u j a b c d => (hK u j a b c d).1) 5 le_rfl u j hj hpj (by omega) (by omega) h7, lev_five N (ln_lt u)]
  obtain ⟨e, he, h6, h7⟩ := which hb
  have hb88 : W.ρ t i b ≤ 88 := by omega
  -- the vote
  obtain ⟨m1, m2, m3, m4⟩ := ans_seen W hi hpc (q := s + 21) (by omega) (by omega)
  have hbv : ∀ {j}, s + 21 ≤ W.pc t j → j < (W.runs t).length → j = i - (p - (s + 21)) → W.ρ t j b = W.ρ t i b := fun {j} _ _ hj => by
    have := (W.way t).still' (q := s + 21) hi.le hpc (by omega) (by omega) (by omega) (t := .var b) (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; unfold len at hsl; omega)
    rw [hj]; exact this.symm
  have hb0 := hbv (by rw [m3]) m1 rfl
  generalize i - (p - (s + 21)) = i0 at m1 m2 m3 m4 hb0
  have hpow : W.ρ t i (ans (s + 21) 0) = 2 ^ e := by
    split at h2
    swap
    · cases h2
    rename_i x a mm hl
    obtain ⟨ta, g1, g2⟩ := (Option.any_eq_true _ _).1 h2
    obtain ⟨ins, g3, g4⟩ := vote_all m1 (hpi.mono m2.le) (hpi i0 m2) (by rw [m3]; exact hl) (by rw [m3]; exact g1)
    rw [m4 0 (by decide), hl]
    change ((W.st t (i0 + 1)).regs x).getD 0 = _
    rw [g3, Option.getD_some]
    refine ballot_is ⟨e, by omega⟩ fun q => ?_
    obtain ⟨n, ⟨u, i', c1, c2, c3, c4, c5, c6, c7, c8⟩, g5⟩ := g4 q
    rw [g5]
    have d1 : W.ρ t i0 b = W.ρ u i' b := same_at c1 c2 m1 c4 (hpi.mono m2.le) c5 c7 (by rw [m3, hl]; rfl) c6 h5
    have hK' := (hK u i' c4 c5 (by rw [c7, m3]; omega) (by rw [c7, m3]; omega)).1
    have hln : W.ρ u i' 2 = ln u := ln_num c4.le
    have d2 : n = AluOp.apply (.and 1) [AluOp.apply (.setp .lt 32 false) [ln u, 16], AluOp.apply (.and 1) [AluOp.apply (.setp .lt 32 false) [W.ρ t i b, sumTo N (ln u + 1)], AluOp.apply (.setp .ge 32 false) [W.ρ t i b, AluOp.apply (.sub 32) [sumTo N (ln u + 1), blk (nOf N (ln u))]]]] := by
      rw [c8, ← strip_eval, sameT_eq g2, voteT]
      simp only [Term.eval, hln, ← d1, hb0, hP u i' c4 c5 (by rw [c7, m3]; omega) (by rw [c7, m3]; omega)]
      rw [blk_eval, hK']
    have d3 := vote_num (N := N) (ln_lt u) rfl hB hb88 rfl
    rw [← d2] at d3
    rw [Bool.eq_iff_iff, bne_iff_ne, decide_eq_true_eq, d3]
    constructor
    · rintro ⟨d4, d5, d6⟩; exact Fin.ext (c3.symm.trans (sum_one d5 d6 h6 h7))
    · rintro rfl; rw [c3]; exact ⟨he, h6, h7⟩
  exact ⟨e, he, h6, h7, hpow⟩

/-- **A block's rows**, as all lanes hear them. -/
theorem picked {N : Nat → Nat} (hN : ∀ e < 16, N e ≤ 17280) (hB : sumTo N 32 ≤ 88) {s b : Nat} (hs : (s, b) ∈ picks) (hK : Knows2 W N s) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hpc : W.pc t i = s + 35) (hb : W.ρ t i b < sumTo N 32) :
    ∃ e < 16, sumTo N e ≤ W.ρ t i b ∧ W.ρ t i b < sumTo N (e + 1) ∧ W.ρ t i (ans (s + 21) 0) = 2 ^ e ∧ W.ρ t (i + 1) (ans (s + 35) 0) = min (N e - (W.ρ t i b - sumTo N e) * per (N e)) (per (N e)) := by
  have hs' : s ∈ [1324, 2635] := by simp only [picks, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hs ⊢; tauto
  have hok : pickOk s b = true := by
    simp only [picks, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hs
    rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> [exact pick1; exact pick2]
  have hbig : 100000 ≤ b := by simp only [picks, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hs; omega
  have hsl : s + 36 < len := by simp only [List.mem_cons, List.not_mem_nil, or_false] at hs'; unfold len; omega
  have hh : ∀ q < 36, headOf (s + q) ≤ s := fun q hq => by
    have := List.all_eq_true.1 (ups_ok s hs').2 q (List.mem_range.2 hq)
    rwa [ble_dec, decide_eq_true_eq] at this
  unfold pickOk at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨h1, -⟩, h3⟩, -⟩, h5⟩ := hok
  have hpi := hp.mono (Nat.le_succ i)
  -- the sums that each lane has
  have hP : ∀ (u : Thread k) (j : Nat), j < (W.runs u).length → W.Past u j → s + 15 ≤ W.pc u j → W.pc u j < s + 36 → W.ρ u j (ans (s + 14) 0) = sumTo N (ln u + 1) := fun u j hj hpj h6 h7 => by
    obtain ⟨tm, g1, g2⟩ := (Option.any_eq_true _ _).1 h1
    rw [Bool.and_eq_true] at g2
    have g3 := (W.way u).gave_raw (q := s + 14) hj.le rfl ((W.way u).pc_lt hj) (by have := hh (W.pc u j - s) (by omega); rw [show s + (W.pc u j - s) = W.pc u j by omega] at this; change headOf (W.pc u j) ≤ _; omega) (by change s + 14 < W.pc u j; omega) g1
      (avoid_less g2.2 (by change ans (W.pc u j) 8 ≤ _; unfold ans; omega))
    rw [show W.ρ u j (ans (s + 14) 0) = _ from g3, ← strip_eval, sameT_eq g2.1, level hN hB hs' (fun u j a b c d => (hK u j a b c d).1) 5 le_rfl u j hj hpj (by omega) (by omega) h7, lev_five N (ln_lt u)]
  have hb88 : W.ρ t i b ≤ 88 := by omega
  obtain ⟨e, he, h6, h7, hpow⟩ := voted hN hB hs hK hi hpi hpc (by omega) (by omega) hb
  refine ⟨e, he, h6, h7, hpow, ?_⟩
  -- the rows
  split at h3
  swap
  · cases h3
  rename_i x pp a q mm hl
  simp only [Bool.and_eq_true, Bool.not_eq_true', beq_dec, decide_eq_false_iff_not] at h3
  obtain ⟨⟨hxp, h3⟩, h4⟩ := h3
  obtain ⟨ta, g1, g2⟩ := (Option.any_eq_true _ _).1 h3
  obtain ⟨tq, g3, g4⟩ := (Option.any_eq_true _ _).1 h4
  have hq : tq.eval (W.ρ t i) = e := by
    rw [← strip_eval, sameT_eq g4, laneT]; simp only [Term.eval, hpow]; exact lowest e (by omega)
  obtain ⟨n, ⟨u, i', c1, c2, c3, c4, c5, c6, c7, c8⟩, g5⟩ := shfl_idx hi hpi (hp i (Nat.lt_succ_self i)) (by rw [hpc]; exact hl) hxp (by rw [hpc]; exact g1) (by rw [hpc]; exact g3) (by rw [hq]; omega)
  rw [hq] at c3
  have d1 : W.ρ t i b = W.ρ u i' b := same_at c1 c2 hi c4 hpi c5 c7 (by rw [hpc, hl]; rfl) c6 h5
  obtain ⟨k1, k2⟩ := hK u i' c4 c5 (by rw [c7, hpc]; omega) (by rw [c7, hpc]; omega)
  have hn : nOf N (ln u) = N e := by rw [c3]; simp [nOf, he]
  rw [hn] at k1 k2
  have hNe := hN e he
  have hstep : sumTo N (e + 1) = sumTo N e + blk (N e) := by simp [sumTo, nOf, he]
  have hpos : 0 < N e := by
    by_contra h0; rw [show N e = 0 by omega, show blk 0 = 0 by decide] at hstep; omega
  obtain ⟨a1, a2, a3, a4⟩ := step239 (q := W.ρ t i b - sumTo N e) hpos hNe (by omega)
  have d2 : n = min (N e - (W.ρ t i b - sumTo N e) * per (N e)) (per (N e)) := by
    rw [c8, ← strip_eval, sameT_eq g2, rowsT, offT, perT]
    simp only [Term.eval]
    rw [per_num hNe k2, blk_eval, k1, ← d1, hP u i' c4 c5 (by rw [c7, hpc]; omega) (by rw [c7, hpc]; omega), c3, op_sub _ _ _ (show blk (N e) ≤ sumTo N (e + 1) by omega),
      show sumTo N (e + 1) - blk (N e) = sumTo N e by omega, Nat.mod_eq_of_lt (show sumTo N e < 2 ^ 32 by omega), op_sub _ _ _ h6, Nat.mod_eq_of_lt (show W.ρ t i b - sumTo N e < 2 ^ 32 by omega)]
    exact rows_num hNe a3 a4 (by omega)
  have hlt : ans (s + 35) 0 < 100000 := by unfold ans; unfold len at hsl; omega
  rw [ans_is W hi hlt (by rw [hpc]; exact ⟨le_rfl, by unfold ans; omega⟩), hpc, hl, Nat.sub_self]
  change ((W.st t (i + 1)).regs x).getD 0 = _
  rw [g5, Option.getD_some, d2, Nat.mod_eq_of_lt (by omega)]
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.picked
