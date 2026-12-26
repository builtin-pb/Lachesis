import Kernels.MegaMoeEightGpus.Places5
import Kernels.MegaMoeEightGpus.CountR

/-! # The clearing of the tiles' words: which blocks clear which tiles

Block `e + 1` clears the words of expert `e`'s tiles (829–971): it works out how many they are and how many come before (838, 848), and lane `l` of its warps, as thread `l + 32 w`, takes each 128th. So when a kernel has ended every tile of an expert's has been cleared. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

local notation "Nr" => rowsFor k C

/-! ## The way of a thread that ends -/

theorem reach784 : ∀ r ∈ List.range 8, ∀ q < tlen, potR (tab [(0, 785, 0), (785, 1088, 1), (6486, 6487, 1), (6487, 6492, 0)]) [(784, 1)] r q = true := tabR_ok (by decide +kernel)
/-- Lines `p` to `p + m` are each followed by the next alone. -/
def flatOk (p m : Nat) : Bool := (List.range m).all fun j => decide (Warp.succs (p + j) (line (p + j)).1 (line (p + j)).2 = [p + j + 1])

namespace World
/-- A thread that comes to line `z` at record `n` goes on until then. -/
theorem walk_flat {t : Thread k} {i n p m z : Nat} (hn : n < (W.runs t).length) (he : W.pc t n = z) (hi : i ≤ n) (hp : W.pc t i = p) (ok : flatOk p m = true) (hm : p + m ≤ z) : i + m ≤ n ∧ ∀ j ≤ m, W.pc t (i + j) = p + j := by
  have T := W.way t
  induction m with
  | zero => exact ⟨hi, fun j hj => by rw [show j = 0 by omega]; exact hp⟩
  | succ m ih =>
    have ok' : flatOk p m = true := by
      unfold flatOk at ok ⊢; rw [List.range_succ, List.all_append, Bool.and_eq_true] at ok; exact ok.1
    obtain ⟨h1, h2⟩ := ih ok' (by omega)
    have h3 := h2 m le_rfl
    have hlt : i + m < n := lt_of_le_of_ne h1 fun h => by rw [h, he] at h3; omega
    have h4 := List.all_eq_true.1 ok m (List.mem_range.2 (Nat.lt_succ_self m))
    rw [decide_eq_true_eq] at h4
    refine ⟨hlt, fun j hj => ?_⟩
    rcases Nat.lt_or_eq_of_le hj with hj | rfl
    · exact h2 j (by omega)
    rcases T.goes (i := i + m) (by omega) with h | ⟨h, -⟩
    · exact (T.goes_len (i := i + m + 1) (by omega) h).elim
    · rw [show (W.st t (i + m)).pc = p + m from h3, h4] at h; exact List.mem_singleton.1 h
theorem past_line {t : Thread k} {i n p z : Nat} (hn : n < (W.runs t).length) (he : W.pc t n = z) (hi : i ≤ n) (hp : W.pc t i = p) (hne : p ≠ z) : i + 1 ≤ n ∧ W.pc t (i + 1) ∈ Warp.succs p (line p).1 (line p).2 := by
  have T := W.way t
  have hlt : i < n := lt_of_le_of_ne hi fun h => by rw [h, he] at hp; exact hne hp.symm
  refine ⟨hlt, ?_⟩
  rcases T.goes (i := i) (by omega) with h | ⟨h, -⟩
  · exact (T.goes_len (i := i + 1) (by omega) h).elim
  · rwa [show (W.st t i).pc = p from hp] at h
/-- Which way a branch goes. -/
theorem fork_at {t : Thread k} {i p q r : Nat} {c : Term} (hi : i < (W.runs t).length) (hp : W.pc t i = p) (h : line p = (some (r, true), .bra q) ∧ look (bankAt p) r = some c) : (c.eval (W.ρ t i) ≠ 0 → W.pc t (i + 1) = q) ∧ (c.eval (W.ρ t i) = 0 → W.pc t (i + 1) = p + 1) := by
  have h1 := took_br hi hp h.1 h.2
  exact ⟨fun h2 => by_contra fun h3 => h2 (h1.2 h3), fun h2 => by_contra fun h3 => h1.1 h3 h2⟩

theorem line786a : line 786 = (some (603, true), .bra 829) ∧ look (bankAt 786) 603 = some (.binary (.setp .ne 32 false) (.unary .mov (.var 3)) (.lit 0)) := by decide +kernel
theorem line830a : line 830 = (some (622, true), .bra 972) ∧ look (bankAt 830) 622 = some (.binary (.setp .gt 32 false) (.unary .mov (.var 3)) (.lit 48)) := by decide +kernel
theorem ways829 : flatOk 784 2 = true ∧ flatOk 829 1 = true ∧ flatOk 831 22 = true ∧ flatOk 860 10 = true ∧ flatOk 871 3 = true ∧ flatOk 874 1 = true ∧ flatOk 854 1 = true ∧ flatOk 856 3 = true := by decide +kernel
theorem forks829 : Warp.succs 853 (line 853).1 (line 853).2 = [860, 854] ∧ Warp.succs 870 (line 870).1 (line 870).2 = [874, 871] ∧ Warp.succs 855 (line 855).1 (line 855).2 = [875, 856] ∧ Warp.succs 859 (line 859).1 (line 859).2 = [875] := by decide +kernel

/-- **A thread of a block's first four warps that ends has come to line 875**, in blocks 1 to 48. -/
theorem reach875 {t : Thread k} {n : Nat} (hn : n < (W.runs t).length) (hp : W.Past t n) (he : W.pc t n = 6486) (hw : wp t < 4) (hc : 1 ≤ t.1.val ∧ t.1.val ≤ 48) : ∃ i ≤ n, W.pc t i = 875 := by
  have T := W.way t
  have h0 := potR_at (t := t) (reach784 _ (by have := rk_lt t; rw [List.mem_range]; omega)) hn.le hp (a := 1) (by rw [he]; decide) (by rw [he]; decide)
  simp only [weigh, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at h0
  obtain ⟨i, h1, h2, -⟩ := T.nth (K := 784) (n := 0) (i := n) (by omega)
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8⟩ := ways829
  obtain ⟨f1, f2, f3, f4⟩ := forks829
  have cta : ∀ {j}, j ≤ n → W.ρ t j 3 = t.1.val := fun hj => by
    rw [(T.inv (by omega)).2.2 3 (by decide)]; change ((env k t).start.regs _).getD 0 = _; rw [W.set.initial t]; rfl
  obtain ⟨a1, a2⟩ := walk_flat hn he h1.le h2 w1 (by decide)
  have g1 := (fork_at (by omega) (a2 2 le_rfl) line786a).1 (by
    simp only [Term.eval, op_ne, op_mov, cta a1]; rw [ite_eq_left (by omega)]; decide)
  have n1 := (past_line hn he a1 (a2 2 le_rfl) (by decide)).1
  obtain ⟨b1, b2⟩ := walk_flat hn he n1 g1 w2 (by decide)
  have g2 := (fork_at (by omega) (b2 1 le_rfl) line830a).2 (by
    simp only [Term.eval, op_gt, op_mov, cta b1]; rw [ite_eq_right (by omega)])
  have n2 := (past_line hn he b1 (b2 1 le_rfl) (by decide)).1
  obtain ⟨c1, c2⟩ := walk_flat hn he n2 g2 w3 (by decide)
  obtain ⟨n3, g3⟩ := past_line hn he c1 (c2 22 le_rfl) (by decide)
  rw [show 831 + 22 = 853 by rfl, f1] at g3
  simp only [List.mem_cons, List.not_mem_nil, or_false] at g3
  rcases g3 with g3 | g3
  · obtain ⟨d1, d2⟩ := walk_flat hn he n3 g3 w4 (by decide)
    obtain ⟨n4, g4⟩ := past_line hn he d1 (d2 10 le_rfl) (by decide)
    rw [show 860 + 10 = 870 by rfl, f2] at g4
    simp only [List.mem_cons, List.not_mem_nil, or_false] at g4
    rcases g4 with g4 | g4
    · obtain ⟨e1, e2⟩ := walk_flat hn he n4 g4 w6 (by decide)
      exact ⟨_, e1, e2 1 le_rfl⟩
    · obtain ⟨e1, e2⟩ := walk_flat hn he n4 g4 w5 (by decide)
      obtain ⟨e3, e4⟩ := walk_flat hn he e1 (e2 3 le_rfl) w6 (by decide)
      exact ⟨_, e3, e4 1 le_rfl⟩
  · obtain ⟨d1, d2⟩ := walk_flat hn he n3 g3 w7 (by decide)
    obtain ⟨n4, g4⟩ := past_line hn he d1 (d2 1 le_rfl) (by decide)
    rw [show 854 + 1 = 855 by rfl, f3] at g4
    simp only [List.mem_cons, List.not_mem_nil, or_false] at g4
    rcases g4 with g4 | g4
    · exact ⟨_, n4, g4⟩
    · obtain ⟨e1, e2⟩ := walk_flat hn he n4 g4 w8 (by decide)
      obtain ⟨n5, g5⟩ := past_line hn he e1 (e2 3 le_rfl) (by decide)
      rw [show 856 + 3 = 859 by rfl, f4] at g5
      exact ⟨_, n5, List.mem_singleton.1 g5⟩
end World
end Lachesis.MegaMoeEightGpus
