import Kernels.TopK.C1

/-! # A long row's second phase: the copies -/

namespace Lachesis.TopK
open Front
variable {k : KLaunch} {d : KDecoded}

/-- The eight scores behind a stage's last whole vector, stored by hand: the `j`-th is `v`; of those to come, the ones before the stage's end `m` are loaded from `g`, and the rest are 0. -/
def tlT (z g b m : Nat) (X : Tree) : Nat → Nat → Nat → Tree
  | 0, j, v => .act (.st (.sp .shared) 2 (z + 2 * j) [v]) fun _ => X
  | n + 1, j, v => .act (.st (.sp .shared) 2 (z + 2 * j) [v]) fun _ => br (ind (m ≤ b + (j + 1))) (.act (.ld (.sp .global) 2 1 (g + 2 * (j + 1))) fun a => tlT z g b m X n (j + 1) (a.getD 0 0)) (tlT z g b m X n (j + 1) 0)
theorem tlT_7 (z g b m : Nat) (X : Tree) (v : Nat) : tlT z g b m X 7 0 v = .act (.st (.sp .shared) 2 z [v]) fun _ => br (ind (m ≤ b + 1)) (.act (.ld (.sp .global) 2 1 (g + 2)) fun a => tlT z g b m X 6 1 (a.getD 0 0)) (tlT z g b m X 6 1 0) := rfl
/-- One stage: its tail by hand, its whole vectors by a copy, and the arrival. -/
def stgT (z zm g m : Nat) (X : Tree) : Tree :=
  let Y := br (ind (m / 8 = 0)) (.act (.copy z g (16 * (m / 8)) zm) fun _ => .act (.expect zm 1 (16 * (m / 8))) fun _ => X) (.act (.expect zm 1 0) fun _ => X)
  br (ind (m % 8 = 0)) (.act (.ld (.sp .global) 2 1 (g + 2 * (8 * (m / 8)))) fun a => tlT (z + 16 * (m / 8)) (g + 2 * (8 * (m / 8))) (8 * (m / 8)) m Y 7 0 (a.getD 0 0)) Y

set_option maxRecDepth 100000 in
theorem tail_eq {t : Thread k} {F : Nat} {rc : Nat → Nat → Nat → Nat → Nat → Tree} {L s n g0 e a3 a4 a5 b m g o z v : Nat} (hb : b + 8 < 2 ^ 32) (hm : m < 2 ^ 32) (hg : g + 16 ≤ 2 ^ 64) (ho : z = o + 17024) (hz : z + 16 ≤ 2 ^ 32) :
    T1750 (t := t) F rc L s n g0 a3 a4 a5 m b g o v e = tlT z g b m (T1787 (t := t) F rc L s n g0 a3 a4 a5 b e) 6 1 v := by
  have hc (j : Nat) (hj : j < 8) : AluOp.apply (.setp .ge 32 false) [AluOp.apply (.add 32) [b, j], m] = ind (m ≤ b + j) := by
    rw [a_add, a_geu, Nat.mod_mod, Nat.mod_eq_of_lt hm, Nat.mod_eq_of_lt (by omega)]
  have hg' (j : Nat) (hj : j < 16) : dis 64 g j = g + j := disp (by omega)
  have hs (j : Nat) (hj : j < 16) : dis 32 o ((17024 + j : Nat) : Int) = z + j := by rw [disp (by omega)]; omega
  have s1 := hs 2 (by omega); have s2 := hs 4 (by omega); have s3 := hs 6 (by omega); have s4 := hs 8 (by omega); have s5 := hs 10 (by omega); have s6 := hs 12 (by omega); have s7 := hs 14 (by omega)
  have g2 := hg' 4 (by omega); have g3 := hg' 6 (by omega); have g4 := hg' 8 (by omega); have g5 := hg' 10 (by omega); have g6 := hg' 12 (by omega); have g7 := hg' 14 (by omega)
  simp only [Nat.reduceAdd, Nat.cast_ofNat] at s1 s2 s3 s4 s5 s6 s7 g2 g3 g4 g5 g6 g7
  unfold T1750 T1756 T1762 T1768 T1774 T1780 T1786
  simp only [tlT, hc 2 (by omega), hc 3 (by omega), hc 4 (by omega), hc 5 (by omega), hc 6 (by omega), hc 7 (by omega), s1, s2, s3, s4, s5, s6, s7, g2, g3, g4, g5, g6, g7, Nat.reduceAdd, Nat.reduceMul]
  rfl

section
variable (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k)
include h hρ

/-- The loop over the stages, at stage `i`. -/
noncomputable def lp (k : KLaunch) (d : KDecoded) (h : Setup k d) {ρ : Nat} (hρ : ρ < rows k) (r q F m L i : Nat) : Tree :=
  T1733 (t := tb h hρ r q) F m L (st L r) (ln L r) (sg L r) i

set_option maxRecDepth 100000 in
/-- One round of the loop is one stage. -/
theorem lp_eq {r q F m L i : Nat} (hr : r < 8) (hL : L = len k ρ) (hL2 : 16384 < L ∧ L ≤ 2 ^ 19) (hi : i < sg L r) :
    lp k d h hρ r q F (m + 1) L i = .tau (stgT (win k (tb h hρ r q) + (1280 + (17024 + 32768 * i))) (win k (tb h hρ r q) + (1280 + 8 * i)) (sbase k ρ + 2 * (st L r + 16384 * i)) (min (ln L r - 16384 * i) 16384)
      (if i + 1 = sg L r then T1804 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r) else lp k d h hρ r q F m L (i + 1))) := by
  have hw := win_r h hρ (q := q) hr
  have h43 : v43 k (tb h hρ r q) = sbase k ρ := by
    have := (s43 h (tb h hρ r q) (by have := len_le h hρ; omega)).1
    rwa [show rw_ k (tb h hρ r q).1 = ρ from blk_row h hρ r] at this
  have hn := ln_le (r := r) hL2.2
  have hb := h.row57 (tb h hρ r q)
  rw [show rw_ k (tb h hρ r q).1 = ρ from blk_row h hρ r] at hb
  have hst := (len_le h hρ).1
  have hs := st_le hr hL2.1
  have hge : st L r + ln L r ≤ L := by rw [ln_end hr hL2.1]; omega
  have hsg : sg L r = (ln L r + 16383) / 16384 := rfl
  have h4 := sg_le (r := r) hL2.2
  have hz : win k (tb h hρ r q) ≤ 7 * 2 ^ 24 := by rw [hw]; omega
  generalize hmm : min (ln L r - 16384 * i) 16384 = ℓ
  have x0 : AluOp.apply (.shl 32) [i, 14] = 16384 * i := by rw [a_shl, show Nat.min (14 % 2 ^ 32) 32 = 14 from rfl]; omega
  have n0 : AluOp.apply (.sub 32) [ln L r, 16384 * i] = ln L r - 16384 * i := by rw [a_sub]; unfold ofInt; omega
  have z0 : AluOp.apply (.add 32) [v50 k (tb h hρ r q), AluOp.apply (.shl 32) [i, 15]] = win k (tb h hρ r q) + (1280 + 32768 * i) := by
    rw [show v50 k (tb h hρ r q) = win k (tb h hρ r q) + 1280 from rfl, a_shl, show Nat.min (15 % 2 ^ 32) 32 = 15 from rfl, a_add]; omega
  have e1 : AluOp.apply (.min 32 false) [ln L r - 16384 * i, 16384] = ℓ := by rw [min_eq h hρ (by omega) (by omega), hmm]
  have e2 : AluOp.apply (.and 32) [ℓ, 32760] = 8 * (ℓ / 8) := by rw [a_and, show 32760 = (2 ^ 12 - 1) * 2 ^ 3 from rfl, and_mid]; omega
  have e3 : AluOp.apply (.setp .eq 32 false) [8 * (ℓ / 8), ℓ] = ind (ℓ % 8 = 0) := by rw [a_eq]; exact ind_iff (by omega)
  have e4 (hc : ¬ℓ % 8 = 0) : AluOp.apply (.add 64) [v43 k (tb h hρ r q), AluOp.apply (.mulWide 32 false) [AluOp.apply (.add 32) [AluOp.apply (.add 32) [16384 * i, st L r], 8 * (ℓ / 8)], 2]] = sbase k ρ + 2 * (st L r + 16384 * i) + 2 * (8 * (ℓ / 8)) := by
    rw [h43, a_add, a_add, a_mulWide, a_add64]; omega
  have f4 : AluOp.apply (.shl 32) [8 * (ℓ / 8), 1] = 16 * (ℓ / 8) := by rw [a_shl, show Nat.min (1 % 2 ^ 32) 32 = 1 from rfl]; omega
  have e5 : AluOp.apply (.add 32) [win k (tb h hρ r q) + (1280 + 32768 * i), 16 * (ℓ / 8)] = win k (tb h hρ r q) + (1280 + 32768 * i) + 16 * (ℓ / 8) := by rw [a_add]; omega
  have hY (rc : Nat → Nat → Nat → Nat → Nat → Tree) (hrc : rc L (st L r) (ln L r) (sg L r) (i + 1) = lp k d h hρ r q F m L (i + 1)) :
      T1787 (t := tb h hρ r q) F rc L (st L r) (ln L r) (sg L r) (16384 * i) (ln L r - 16384 * i) (win k (tb h hρ r q) + (1280 + 32768 * i)) (8 * (ℓ / 8)) i =
      br (ind (ℓ / 8 = 0)) (.act (.copy (win k (tb h hρ r q) + (1280 + (17024 + 32768 * i))) (sbase k ρ + 2 * (st L r + 16384 * i)) (16 * (ℓ / 8)) (win k (tb h hρ r q) + (1280 + 8 * i))) fun _ => .act (.expect (win k (tb h hρ r q) + (1280 + 8 * i)) 1 (16 * (ℓ / 8))) fun _ => if i + 1 = sg L r then T1804 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r) else lp k d h hρ r q F m L (i + 1))
        (.act (.expect (win k (tb h hρ r q) + (1280 + 8 * i)) 1 0) fun _ => if i + 1 = sg L r then T1804 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r) else lp k d h hρ r q F m L (i + 1)) := by
    unfold T1787 T1795
    have f1 : AluOp.apply (.setp .eq 32 false) [8 * (ℓ / 8), 0] = ind (ℓ / 8 = 0) := by rw [a_eq]; exact ind_iff (by omega)
    have f2 : dis 32 (AluOp.apply (.add 32) [win k (tb h hρ r q) + (1280 + 32768 * i), 17024]) 0 = win k (tb h hρ r q) + (1280 + (17024 + 32768 * i)) := by
      rw [show AluOp.apply (.add 32) [win k (tb h hρ r q) + (1280 + 32768 * i), 17024] = _ from ad_eq (by omega)]; exact (dis0 (by omega)).trans (by omega)
    have f3 : dis 64 (AluOp.apply (.add 64) [v9 k (tb h hρ r q), AluOp.apply (.shl 64) [AluOp.apply (.add 64) [AluOp.apply (.add 64) [AluOp.apply (.cvt 64 32 false) [st L r], v29 k (tb h hρ r q)], AluOp.apply (.cvt 64 32 false) [16384 * i]], 1]]) 0 = sbase k ρ + 2 * (st L r + 16384 * i) := by
      have h42 := h43
      rw [show v43 k (tb h hρ r q) = AluOp.apply (.add 64) [v9 k (tb h hρ r q), AluOp.apply (.shl 64) [v29 k (tb h hρ r q), 1]] from rfl, a_add64, a_shl64, show Nat.min (1 % 2 ^ 32) 64 = 1 from rfl] at h42
      rw [a_cvt64, a_cvt64, a_add64, a_add64, a_shl64, a_add64, show Nat.min (1 % 2 ^ 32) 64 = 1 from rfl]
      exact (dis0 (Nat.mod_lt _ (by decide))).trans (by omega)
    have f5 : dis 32 (AluOp.apply (.madLo 32) [i, 4294934536, win k (tb h hρ r q) + (1280 + 32768 * i)]) 0 = win k (tb h hρ r q) + (1280 + 8 * i) := by
      rw [a_mad]; exact (dis0 (Nat.mod_lt _ (by decide))).trans (by omega)
    have f6 : AluOp.apply (.add 32) [i, 1] = i + 1 := ad_eq (by omega)
    have f7 : AluOp.apply (.setp .ne 32 false) [i + 1, sg L r] = ind (¬i + 1 = sg L r) := by rw [a_ne]; exact ind_iff (by omega)
    have hG : br (ind (¬i + 1 = sg L r)) (T1804 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r)) (lp k d h hρ r q F m L (i + 1)) = if i + 1 = sg L r then T1804 (t := tb h hρ r q) F L (st L r) (ln L r) (sg L r) else lp k d h hρ r q F m L (i + 1) := by
      by_cases hc : i + 1 = sg L r
      · rw [br_not (not_not.2 hc), ite_eq_left hc]
      · rw [br_yes hc, ite_eq_right hc]
    rw [f1, f2, f3, f4, f5, f6, f7, hrc, hG]
  unfold stgT
  refine congrArg Tree.tau (show B1733 (t := tb h hρ r q) F (T1733 (t := tb h hρ r q) F m) L (st L r) (ln L r) (sg L r) i = _ from ?_)
  unfold B1733
  have hm8 : st L r % 8 = 0 := by unfold st; omega
  have hs8 : stride k % 8 = 0 := by have := h.host.stride_.1; omega
  rw [x0, n0, z0]
  by_cases hc : ℓ % 8 = 0
  · rw [e1, e2, e3, br_yes hc, br_yes hc]
    exact hY _ rfl
  · have g1 : dis 64 (sbase k ρ + 2 * (st L r + 16384 * i) + 2 * (8 * (ℓ / 8))) 0 = sbase k ρ + 2 * (st L r + 16384 * i) + 2 * (8 * (ℓ / 8)) := dis0 (by omega)
    have g2 : dis 64 (sbase k ρ + 2 * (st L r + 16384 * i) + 2 * (8 * (ℓ / 8))) 2 = sbase k ρ + 2 * (st L r + 16384 * i) + 2 * (8 * (ℓ / 8)) + 2 := disp (j := 2) (by omega)
    have g3 : dis 32 (win k (tb h hρ r q) + (1280 + 32768 * i) + 16 * (ℓ / 8)) 17024 = win k (tb h hρ r q) + (1280 + (17024 + 32768 * i)) + 16 * (ℓ / 8) := (disp (j := 17024) (by omega)).trans (by omega)
    have g4 : AluOp.apply (.setp .ge 32 false) [AluOp.apply (.add 32) [8 * (ℓ / 8), 1], ℓ] = ind (ℓ ≤ 8 * (ℓ / 8) + 1) := by rw [a_add, a_geu]; exact ind_iff (by omega)
    rw [e1, e2, e3, br_not hc, br_not hc, e4 hc, f4, e5, g1, g2, g3, g4]
    have ht (v : Nat) := (tail_eq (t := tb h hρ r q) (F := F) (rc := T1733 (t := tb h hρ r q) F m) (L := L) (s := st L r) (n := ln L r) (g0 := sg L r) (e := i) (a3 := 16384 * i) (a4 := ln L r - 16384 * i) (a5 := win k (tb h hρ r q) + (1280 + 32768 * i))
      (b := 8 * (ℓ / 8)) (m := ℓ) (g := sbase k ρ + 2 * (st L r + 16384 * i) + 2 * (8 * (ℓ / 8))) (o := win k (tb h hρ r q) + (1280 + 32768 * i) + 16 * (ℓ / 8)) (z := win k (tb h hρ r q) + (1280 + (17024 + 32768 * i)) + 16 * (ℓ / 8)) (v := v) (by omega) (by omega) (by omega) (by omega) (by omega))
    simp only [tlT_7]
    refine congrArg (Tree.act _) (funext fun a => congrArg (Tree.act _) (funext fun _ => congrArg₂ (br _) (congrArg (Tree.act _) (funext fun a' => (ht _).trans ?_)) ((ht _).trans ?_))) <;> rw [hY _ rfl]
end
end Lachesis.TopK
