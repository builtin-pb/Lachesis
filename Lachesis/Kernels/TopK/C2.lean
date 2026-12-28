import Kernels.TopK.C1

/-! # A long row's second phase: the copies -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

/-- Stage `i` and what follows it: its copy, in whole vectors of eight scores, and the arrival. -/
def stg (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) (r q L i : Nat) (X : Tree) : Tree :=
  .act (.copy (win k (tb h hρ r q) + (1280 + (17024 + 32768 * i))) (sbase k ρ + 2 * (st L r + 16384 * i)) (cpn L r i) (win k (tb h hρ r q) + (1280 + 8 * i))) fun _ =>
    .act (.expect (win k (tb h hρ r q) + (1280 + 8 * i)) 1 (cpn L r i)) fun _ => X
/-- `T` does the stages from `i` on, each once and in order, in `b` steps at most, and then `X`. -/
inductive Stgs (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) (r q L : Nat) (X : Tree) : Nat → Nat → Tree → Prop
  | done {b} : Stgs h hρ r q L X (sg L r) b X
  | tau {i b T} : Stgs h hρ r q L X i b T → Stgs h hρ r q L X i (b + 1) (.tau T)
  | stage {i b T} : i < sg L r → Stgs h hρ r q L X (i + 1) b T → Stgs h hρ r q L X i (b + 2) (stg h hρ r q L i T)

/-- The four numbers of stage `i + j`, as a round that begins at stage `i` has them. -/
theorem stage_nums {r q L i j : Nat} (hr : r < 8) (hL : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hi : i + j < sg L r) :
    dis 32 (AluOp.apply (.add 32) [AluOp.apply (.add 32) [v50 k (tb h hρ r q), AluOp.apply (.shl 32) [i, 15]], 17024 + 32768 * j]) 0 = win k (tb h hρ r q) + (1280 + (17024 + 32768 * (i + j))) ∧
    AluOp.apply (.add 64) [v9 k (tb h hρ r q), AluOp.apply (.shl 64) [AluOp.apply (.add 64) [AluOp.apply (.add 64) [AluOp.apply (.cvt 64 32 false) [st L r], v29 k (tb h hρ r q)], AluOp.apply (.cvt 64 32 false) [AluOp.apply (.shl 32) [i, 14]]], 1]] = sbase k ρ + 2 * (st L r + 16384 * i) ∧
    sbase k ρ + 2 * (st L r + 16384 * (i + j)) < 2 ^ 64 ∧
    AluOp.apply (.sub 32) [AluOp.apply (.and 32) [AluOp.apply (.add 32) [ln L r, 7], 4294967288], AluOp.apply (.shl 32) [i, 14]] = 8 * ((ln L r + 7) / 8) - 16384 * i ∧
    AluOp.apply (.shl 32) [AluOp.apply (.min 32 false) [8 * ((ln L r + 7) / 8) - 16384 * (i + j), 16384], 1] = cpn L r (i + j) ∧
    AluOp.apply (.madLo 32) [i, 4294934536, AluOp.apply (.add 32) [v50 k (tb h hρ r q), AluOp.apply (.shl 32) [i, 15]]] = win k (tb h hρ r q) + (1280 + 8 * i) ∧ win k (tb h hρ r q) ≤ 7 * 2 ^ 24 := by
  have hw := win_r h hρ (q := q) hr
  have h43 : v43 k (tb h hρ r q) = sbase k ρ := by
    have := (s43 h (tb h hρ r q) (by have := len_le h hρ; omega)).1
    rwa [show rw_ k (tb h hρ r q).1 = ρ from blk_row h hρ r] at this
  have hn := ln_le (r := r) hL2.2
  have hb := h.row57 (tb h hρ r q)
  rw [show rw_ k (tb h hρ r q).1 = ρ from blk_row h hρ r] at hb
  have hst := (len_le h hρ).1; have hse := scores_end h hρ
  have hs := st_le hr hL2.1
  have hge : st L r + ln L r ≤ L := by rw [ln_end hr hL2.1]; omega
  have hsg : sg L r = (ln L r + 16383) / 16384 := rfl
  have h4 := sg_le (r := r) hL2.2
  have hz : win k (tb h hρ r q) ≤ 7 * 2 ^ 24 := by rw [hw]; omega
  have x0 : AluOp.apply (.shl 32) [i, 14] = 16384 * i := by rw [a_shl, show Nat.min (14 % 2 ^ 32) 32 = 14 from rfl]; omega
  have z0 : AluOp.apply (.add 32) [v50 k (tb h hρ r q), AluOp.apply (.shl 32) [i, 15]] = win k (tb h hρ r q) + (1280 + 32768 * i) := by
    rw [show v50 k (tb h hρ r q) = win k (tb h hρ r q) + 1280 from rfl, a_shl, show Nat.min (15 % 2 ^ 32) 32 = 15 from rfl, a_add]; omega
  have hcp : cpn L r (i + j) = 16 * ((min (ln L r - 16384 * (i + j)) 16384 + 7) / 8) := rfl
  rw [x0, z0]
  refine ⟨?_, ?_, by omega, ?_, ?_, ?_, hz⟩
  · rw [a_add]; exact (dis0 (Nat.mod_lt _ (by decide))).trans (by omega)
  · have h42 := h43
    rw [show v43 k (tb h hρ r q) = AluOp.apply (.add 64) [v9 k (tb h hρ r q), AluOp.apply (.shl 64) [v29 k (tb h hρ r q), 1]] from rfl, a_add64, a_shl64, show Nat.min (1 % 2 ^ 32) 64 = 1 from rfl] at h42
    rw [a_cvt64, a_cvt64, a_add64, a_add64, a_shl64, a_add64, show Nat.min (1 % 2 ^ 32) 64 = 1 from rfl]
    omega
  · rw [a_and, show 4294967288 = (2 ^ 29 - 1) * 2 ^ 3 from rfl, and_mid, a_add, a_sub]; unfold ofInt; omega
  · rw [min_eq h hρ (by omega) (by omega), a_shl, show Nat.min (1 % 2 ^ 32) 32 = 1 from rfl, hcp]; omega
  · rw [a_mad]; omega

set_option maxRecDepth 100000 in
/-- The loop of one stage a round, where fewer than four are to do. -/
theorem one_loop {r q F L : Nat} (hr : r < 8) (hL : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (h3 : sg L r < 4) : ∀ m i, i < sg L r → sg L r ≤ i + m →
    Stgs h hρ r q L (T1804 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r)) i (3 * (sg L r - i)) (T33481 (t := tb h hρ r q) F m L (st L r) (ln L r) (sg L r) i i)
  | 0, i, hi, hm => absurd hi (by omega)
  | m + 1, i, hi, hm => by
    obtain ⟨a1, a2, a3, a4, a5, a6, a7⟩ := stage_nums h hρ (q := q) (i := i) (j := 0) hr hL hL2 hi
    simp only [Nat.mul_zero, Nat.add_zero] at a1 a3 a5
    have hc : AluOp.apply (.setp .ne 32 false) [AluOp.apply (.add 32) [i, 1], AluOp.apply (.and 32) [sg L r, 3]] = ind (¬i + 1 = sg L r) := by
      rw [a_ne, a_add, a_and, show 3 = 2 ^ 2 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]; exact ind_iff (by omega)
    have h1 : AluOp.apply (.add 32) [i, 1] = i + 1 := by rw [a_add]; omega
    have e : T33481 (t := tb h hρ r q) F (m + 1) L (st L r) (ln L r) (sg L r) i i = .tau (stg h hρ r q L i (if i + 1 = sg L r then T1804 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r) else T33481 (t := tb h hρ r q) F m L (st L r) (ln L r) (sg L r) (i + 1) (i + 1))) := by
      refine congrArg Tree.tau (show B33481 (t := tb h hρ r q) F (T33481 (t := tb h hρ r q) F m) L (st L r) (ln L r) (sg L r) i i = _ from ?_)
      unfold B33481 stg
      rw [a1, a2, a4, a5, a6, hc, h1, dis0 (by omega), dis0 (by omega), br_ind]
      simp only [ite_not]
    rw [e, show 3 * (sg L r - i) = 3 * (sg L r - (i + 1)) + 2 + 1 by omega]
    refine .tau (.stage hi ?_)
    split
    · rename_i h1; rw [h1]; exact .done
    · exact one_loop hr hL hL2 h3 m (i + 1) (by omega) (by omega)

set_option maxRecDepth 100000 in
/-- Four stages are one round. -/
theorem four_loop {r q F m L : Nat} (hr : r < 8) (hL : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (h4 : sg L r = 4) :
    Stgs h hρ r q L (T1804 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r)) 0 9 (T1733 (t := tb h hρ r q) F (m + 1) L (st L r) (ln L r) (sg L r) 0 0) := by
  have hz : win k (tb h hρ r q) ≤ 7 * 2 ^ 24 := (stage_nums h hρ (q := q) (i := 0) (j := 0) hr hL hL2 (by omega)).2.2.2.2.2.2
  have w0 : dis 32 (win k (tb h hρ r q) + 1280) 0 = win k (tb h hρ r q) + 1280 := dis0 (by omega)
  have p (j : Nat) (hj : j < 4) : sbase k ρ + 2 * st L r + 32768 * j < 2 ^ 64 := by
    have := (stage_nums h hρ (q := q) (i := 0) (j := j) hr hL hL2 (by omega)).2.2.1; omega
  have g (x : Nat) (j : Nat) (hj : x + j < 2 ^ 64) : dis 64 (AluOp.apply (.add 64) [x, j]) 0 = x + j := by rw [a_add64, Nat.mod_eq_of_lt (by omega)]; exact dis0 (by omega)
  have w (j : Nat) (hj : j ≤ 24) : dis 32 (AluOp.apply (.add 32) [win k (tb h hρ r q) + 1280, j]) 0 = win k (tb h hρ r q) + (1280 + j) := by rw [a_add, Nat.mod_eq_of_lt (by omega)]; exact (dis0 (by omega)).trans (by omega)
  have p0 : dis 64 (sbase k ρ + 2 * st L r) 0 = sbase k ρ + 2 * st L r := dis0 (p 0 (by decide))
  obtain ⟨a1, a2, -, a4, a5, a6, -⟩ := stage_nums h hρ (q := q) (i := 0) (j := 0) hr hL hL2 (by omega)
  obtain ⟨b1, -, -, -, b5, -, -⟩ := stage_nums h hρ (q := q) (i := 0) (j := 1) hr hL hL2 (by omega)
  obtain ⟨c1, -, -, -, c5, -, -⟩ := stage_nums h hρ (q := q) (i := 0) (j := 2) hr hL hL2 (by omega)
  obtain ⟨d1, -, -, -, d5, -, -⟩ := stage_nums h hρ (q := q) (i := 0) (j := 3) hr hL hL2 (by omega)
  have hn := ln_le (r := r) hL2.2
  have hsg : sg L r = (ln L r + 16383) / 16384 := rfl
  simp only [Nat.mul_zero, Nat.add_zero, Nat.zero_add, Nat.mul_one, Nat.reduceMul, Nat.reduceAdd, Nat.sub_zero] at a1 a2 a4 a5 a6 b1 b5 c1 c5 d1 d5
  have m1 : AluOp.apply (.add 32) [8 * ((ln L r + 7) / 8), 4294950912] = 8 * ((ln L r + 7) / 8) - 16384 := by rw [a_add]; omega
  have m2 : AluOp.apply (.add 32) [8 * ((ln L r + 7) / 8), 4294934528] = 8 * ((ln L r + 7) / 8) - 32768 := by rw [a_add]; omega
  have m3 : AluOp.apply (.add 32) [8 * ((ln L r + 7) / 8), 4294918144] = 8 * ((ln L r + 7) / 8) - 49152 := by rw [a_add]; omega
  have hc : AluOp.apply (.setp .ne 32 false) [AluOp.apply (.add 32) [0, 4], AluOp.apply (.and 32) [sg L r, 262140]] = ind (¬True) := by rw [h4]; decide +kernel
  have hc' : AluOp.apply (.setp .eq 32 false) [AluOp.apply (.and 32) [sg L r, 3], 0] = ind True := by rw [h4]; decide +kernel
  have e0 (i i' : Nat) : T1733 (t := tb h hρ r q) F (m + 1) L (st L r) (ln L r) (sg L r) i i' = .tau (B1733 (t := tb h hρ r q) F (T1733 (t := tb h hρ r q) F m) L (st L r) (ln L r) (sg L r) i i') := rfl
  have e : T1733 (t := tb h hρ r q) F (m + 1) L (st L r) (ln L r) (sg L r) 0 0 = .tau (stg h hρ r q L 0 (stg h hρ r q L 1 (stg h hρ r q L 2 (stg h hρ r q L 3 (T1804 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r)))))) := by
    refine (e0 0 0).trans (congrArg Tree.tau ?_)
    unfold B1733 stg
    rw [a1, a2, a4, a5, a6, b1, c1, d1, m1, m2, m3, b5, c5, d5, g _ _ (p 1 (by decide)), g _ _ (p 2 (by decide)), g _ _ (p 3 (by decide)), w 8 (by decide), w 16 (by decide), w 24 (by decide), p0, w0, hc, hc', br_not (not_not.2 trivial), br_yes trivial]
    simp only [Nat.mul_zero, Nat.add_zero, Nat.mul_one, Nat.reduceMul, Nat.reduceAdd, Nat.mul_add, Nat.add_assoc]
  rw [e]
  have dn : Stgs h hρ r q L (T1804 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r)) 4 0 (T1804 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r)) := h4 ▸ .done
  exact .tau (.stage (by omega) (.stage (by omega) (.stage (by omega) (.stage (by omega) dn))))

/-- What the first thread does after its zeros: the stages, by fours or by ones. -/
noncomputable def tS (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) (r q F L : Nat) : Tree :=
  br (ind (ln L r + 16383 < 65536)) (T1733 (t := tb h hρ r q) F F L (st L r) (ln L r) (sg L r) 0 0) (T33480 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r) 0)
theorem stgs {r q F L : Nat} (hF : 4 ≤ F) (hr : r < 8) (hL : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) :
    ∃ b, b ≤ 12 ∧ Stgs h hρ r q L (T1804 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r)) 0 b (tS h hρ r q F L) := by
  have hn := ln_le (r := r) hL2.2
  have hp := (sg_pos hr hL2.1).1
  have hsg : sg L r = (ln L r + 16383) / 16384 := rfl
  unfold tS; rw [br_ind]; split
  · exact ⟨3 * (sg L r - 0), by omega, one_loop h hρ hr hL hL2 (by omega) F 0 hp (by omega)⟩
  · obtain ⟨m, rfl⟩ : ∃ m, F = m + 1 := ⟨F - 1, by omega⟩
    exact ⟨9, by omega, four_loop h hρ hr hL hL2 (by omega)⟩
end
end Lachesis.TopK
#print axioms Lachesis.TopK.stgs
