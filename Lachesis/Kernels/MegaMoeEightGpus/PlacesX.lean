import Kernels.MegaMoeEightGpus.PlacesY

/-! # A kernel that has ended has cleared every tile of the experts' -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

local notation "Nr" => rowsFor k C

/-- The tiles that lie behind a thread's first, less one. -/
def tilesRem : Term := .binary (.add 32) (tilesT 6804) (.unary (.not 32) (.unary .mov (.var 1)))
theorem line876 : line 876 = (some (659, true), .bra 971) ∧ look (bankAt 876) 659 = some (.binary (.setp .ge 32 false) (.unary .mov (.var 1)) (tilesT 6804)) := by decide +kernel
theorem line882 : line 882 = (some (663, true), .bra 905) ∧ look (bankAt 882) 663 = some (.binary (.setp .eq 32 false) (.binary (.and 32) tilesRem (.lit 384)) (.lit 384)) := by decide +kernel
theorem line904 : line 904 = (some (677, true), .bra 889) ∧ look (bankAt 904) 677 = some (.binary (.setp .ne 32 false) (.binary (.add 32) (.var 111010) (.lit 1)) (.lit 0)) := by decide +kernel
theorem line906 : line 906 = (some (678, true), .bra 971) ∧ look (bankAt 906) 678 = some (.binary (.setp .lt 32 false) tilesRem (.lit 384)) := by decide +kernel
theorem ways875 : flatOk 875 1 = true ∧ flatOk 877 5 = true ∧ flatOk 883 5 = true ∧ flatOk 888 1 = true ∧ flatOk 889 15 = true ∧ flatOk 905 1 = true ∧ flatOk 907 7 = true ∧ flatOk 914 1 = true ∧ flatOk 915 46 = true := by decide +kernel
theorem heads875 : (∀ j ≤ 14, headOf (889 + (j + 1)) = 889) ∧ ∀ j ≤ 45, headOf (915 + (j + 1)) = 915 := by decide +kernel
theorem and384 : ∀ D < 512, (D &&& 384) % 2 ^ 32 = 128 * (D / 128) := by decide +kernel
theorem tiles_num : ∀ D < 384, AluOp.apply (.neg 32) [AluOp.apply (.and 32) [AluOp.apply (.add 32) [AluOp.apply (.shr 32 false) [D, 7], 1], 3]] = 2 ^ 32 - (D / 128 + 1) := by decide +kernel
theorem rest_eval {ρ : Valuation} {n l : Nat} (h : ρ 6804 = n) (hn : n ≤ 98304) (h1 : ρ 1 = l) (hl : l < Arith.blk n) : tilesRem.eval ρ = Arith.blk n - 1 - l := by
  have hb : Arith.blk n ≤ 512 := by unfold Arith.blk; omega
  simp only [tilesRem, Term.eval, tiles_eval h hn, h1, op_mov]
  rw [show AluOp.apply (.not 32) [l] = 2 ^ 32 - 1 - l % 2 ^ 32 from rfl, op_add]; omega

namespace World
/-- **Thread `l` of block `e + 1` clears each tile of expert `e`'s whose number leaves `l` by 128**, in all four tables. -/
theorem cleared_at (S : Sums W) {t : Thread k} {n : Nat} (hn : n < (W.runs t).length) (hp : W.Past t n) (hend : W.pc t n = 6486) (hw : wp t < 4) {e x : Nat} (he : e < 48) (hc : t.1.val = e + 1) (hx : x < Arith.blk (Nr e)) (hl : x % 128 = t.2.val)
    {d o : Nat} {two : Bool} (hd : (d, o, two) ∈ [(0, 37632, false), (1, 4231936, false), (3, 8426240, true), (4, 16814848, false)]) : ∃ i ≤ n, ∃ v c, (W.pc t i, v, c, o, two) ∈ clears ∧ W.ρ t i v % 2 ^ 32 % 640 = Arith.off Nr e + x := by
  have T := W.way t
  obtain ⟨w1, w2, w3, w4, w5, w6, w7, w8, w9⟩ := ways875
  have hNe := W.rows_le he
  have hR : Arith.blk (Nr e) ≤ 512 := by unfold Arith.blk; omega
  have hoff : Arith.off Nr e + x < 559 + 1 := by
    have h1 : Arith.off Nr (e + 1) = _ := Arith.off_succ _
    have := W.off_low (show e + 1 ≤ 48 from he); omega
  have hlR : t.2.val < Arith.blk (Nr e) := by omega
  have tid : ∀ {j}, j ≤ n → W.ρ t j 1 = t.2.val := fun hj => (tid_num (by omega)).1
  have nums : ∀ {j p}, j ≤ n → W.pc t j = p → 849 ≤ p → p < 972 → W.ρ t j 6804 = Nr e ∧ W.ρ t j 6884 = Arith.off Nr e := fun hj h1 h2 h3 => clear_nums S (by omega) (hp.mono hj) (by omega) he hc
  have rest : ∀ {j p}, j ≤ n → W.pc t j = p → 849 ≤ p → p < 972 → tilesRem.eval (W.ρ t j) = Arith.blk (Nr e) - 1 - t.2.val := fun hj h1 h2 h3 => rest_eval (nums hj h1 h2 h3).1 hNe (tid hj) hlR
  have dset : d ≤ 4 := by simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hd; omega
  -- to line 882
  obtain ⟨i0, h0, g0⟩ := reach875 hn hp hend hw (by omega)
  obtain ⟨a1, a2⟩ := walk_flat hn hend h0 g0 w1 (by decide)
  have g1 := (fork_at (by omega) (a2 1 le_rfl) line876).2 (by
    simp only [Term.eval, op_ge, op_mov, tid a1, tiles_eval (nums a1 (a2 1 le_rfl) (by decide) (by decide)).1 hNe]; rw [ite_eq_right (by omega)])
  have n1 := (past_line hn hend a1 (a2 1 le_rfl) (by decide)).1
  obtain ⟨b1, b2⟩ := walk_flat hn hend n1 g1 w2 (by decide)
  have n2 := (past_line hn hend b1 (b2 5 le_rfl) (by decide)).1
  have c882 := fork_at (by omega) (b2 5 le_rfl) line882
  simp only [Term.eval, rest b1 (b2 5 le_rfl) (by decide) (by decide), op_eq, op_and] at c882
  obtain ⟨D, hD⟩ : ∃ D, Arith.blk (Nr e) - 1 - t.2.val = D := ⟨_, rfl⟩
  rw [hD, and384 D (by omega)] at c882
  by_cases h3 : D / 128 = 3
  · -- four tiles at once
    have g2 := c882.1 (by rw [h3]; decide)
    have e1 := edge_far W (by omega) (b2 5 le_rfl) g2 (edge_eq% 882 905) (v := 111264) (by find) (by decide)
    simp only [Term.eval, op_mov, tid b1] at e1
    obtain ⟨c1, c2⟩ := walk_flat hn hend n2 g2 w6 (by decide)
    have g3 := (fork_at (by omega) (c2 1 le_rfl) line906).2 (by
      simp only [Term.eval, rest c1 (c2 1 le_rfl) (by decide) (by decide), hD, op_lt]; rw [ite_eq_right (by omega)])
    have n3 := (past_line hn hend c1 (c2 1 le_rfl) (by decide)).1
    obtain ⟨d1, d2⟩ := walk_flat hn hend n3 g3 w7 (by decide)
    obtain ⟨d3, d4⟩ := walk_flat hn hend d1 (d2 7 le_rfl) w8 (by decide)
    have h111 : W.ρ t (i0 + 1 + 1 + 5 + 1 + 1 + 1 + 7) 111264 = t.2.val := by
      rw [← e1]
      exact T.same (H := 905) rfl (by decide) (by omega) (by omega) fun q q1 q2 q3 => by
        have q3 : W.pc t q = 905 := q3
        rcases Nat.lt_or_ge q (i0 + 1 + 1 + 5 + 1 + 1 + 1) with h | h
        · have := c2 (q - (i0 + 1 + 1 + 5 + 1)) (by omega)
          rw [show i0 + 1 + 1 + 5 + 1 + (q - (i0 + 1 + 1 + 5 + 1)) = q by omega, q3] at this; omega
        · have := d2 (q - (i0 + 1 + 1 + 5 + 1 + 1 + 1)) (by omega)
          rw [show i0 + 1 + 1 + 5 + 1 + 1 + 1 + (q - (i0 + 1 + 1 + 5 + 1 + 1 + 1)) = q by omega, q3] at this; omega
    have h915 := d4 1 le_rfl
    have pc914 := d2 7 le_rfl
    have nn := (nums d1 pc914 (by decide) (by decide)).2
    have f1 := edge_far W (by omega) pc914 h915 (edge_eq% 914 915) (v := 111521) (by find) (by decide)
    have f2 := edge_far W (by omega) pc914 h915 (edge_eq% 914 915) (v := 111522) (by find) (by decide)
    have f3 := edge_far W (by omega) pc914 h915 (edge_eq% 914 915) (v := 111523) (by find) (by decide)
    have f4 := edge_far W (by omega) pc914 h915 (edge_eq% 914 915) (v := 111524) (by find) (by decide)
    simp only [Term.eval, op_add, h111, nn] at f1 f2 f3 f4
    obtain ⟨j1, j2⟩ := walk_flat hn hend d3 h915 w9 (by decide)
    have fin : ∀ {b v c : Nat}, b + d ≤ 46 → 1 ≤ b → (915 + (b + d), v, c, o, two) ∈ clears → 100000 ≤ v → W.ρ t (i0 + 1 + 1 + 5 + 1 + 1 + 1 + 7 + 1) v % 2 ^ 32 % 640 = Arith.off Nr e + x → ∃ i ≤ n, ∃ v c, (W.pc t i, v, c, o, two) ∈ clears ∧ W.ρ t i v % 2 ^ 32 % 640 = Arith.off Nr e + x := fun {b v c} hb hb1 hcl hv hval => by
      have hpc : W.pc t (i0 + 1 + 1 + 5 + 1 + 1 + 1 + 7 + 1 + (b + d)) = 915 + (b + d) := j2 (b + d) hb
      have := (at_head W (q := 915) (by omega) hpc (by unfold len; omega) (by have := heads875.2 (b + d - 1) (by omega); rwa [show b + d - 1 + 1 = b + d by omega] at this) (by omega)).2 v (.inl hv)
      refine ⟨i0 + 1 + 1 + 5 + 1 + 1 + 1 + 7 + 1 + (b + d), by omega, v, c, by rw [hpc]; exact hcl, ?_⟩
      rw [this, show i0 + 1 + 1 + 5 + 1 + 1 + 1 + 7 + 1 + (b + d) - (915 + (b + d) - 915) = i0 + 1 + 1 + 5 + 1 + 1 + 1 + 7 + 1 by omega]
      exact hval
    have key : x = t.2.val ∨ x = t.2.val + 128 ∨ x = t.2.val + 256 ∨ x = t.2.val + 384 := by omega
    rcases key with h | h | h | h
    · refine fin (b := 12) (v := 111521) (c := 0) (by omega) (by decide) ?_ (by decide) (by rw [f1]; omega)
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hd
      rcases hd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
    · refine fin (b := 22) (v := 111522) (c := 128) (by omega) (by decide) ?_ (by decide) (by rw [f2]; omega)
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hd
      rcases hd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
    · refine fin (b := 32) (v := 111523) (c := 256) (by omega) (by decide) ?_ (by decide) (by rw [f3]; omega)
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hd
      rcases hd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
    · refine fin (b := 42) (v := 111524) (c := 384) (by omega) (by decide) ?_ (by decide) (by rw [f4]; omega)
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hd
      rcases hd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
  · -- one tile a round
    have hD3 : D / 128 < 3 := by omega
    have g2 := c882.2 (by rw [ite_eq_right (by omega)])
    obtain ⟨c1, c2⟩ := walk_flat hn hend n2 g2 w3 (by decide)
    obtain ⟨d1, d2⟩ := walk_flat hn hend c1 (c2 5 le_rfl) w4 (by decide)
    have pc888 := c2 5 le_rfl
    have pc889 := d2 1 le_rfl
    have e1 := edge_far W (by omega) pc888 pc889 (edge_eq% 888 889) (v := 111009) (by find) (by decide)
    have e2 : W.ρ t _ 111010 = (Term.unary (.neg 32) (.binary (.and 32) (.binary (.add 32) (.binary (.shr 32 false) tilesRem (.lit 7)) (.lit 1)) (.lit 3))).eval _ := edge_far W (by omega) pc888 pc889 (edge_eq% 888 889) (v := 111010) (by find) (by decide)
    simp only [Term.eval, op_mov, op_add, tid c1, (nums c1 pc888 (by decide) (by decide)).2] at e1
    simp only [Term.eval, rest c1 pc888 (by decide) (by decide), hD] at e2
    rw [tiles_num D (by omega)] at e2
    have loop : ∀ r ≤ D / 128, ∃ j ≤ n, W.pc t j = 889 ∧ W.ρ t j 111009 = Arith.off Nr e + t.2.val + 128 * r ∧ W.ρ t j 111010 = 2 ^ 32 - (D / 128 + 1) + r := fun r => by
      induction r with
      | zero => intro _; exact ⟨_, d1, pc889, by rw [e1]; omega, e2⟩
      | succ r ih =>
        intro hr
        obtain ⟨j, l1, l2, l3, l4⟩ := ih (by omega)
        obtain ⟨m1, m2⟩ := walk_flat hn hend l1 l2 w5 (by decide)
        have hs := (at_head W (q := 889) (by omega) (m2 15 le_rfl) (by decide) (heads875.1 14 le_rfl) (by decide)).2
        rw [show j + 15 - (889 + 15 - 889) = j by omega] at hs
        have hb := (fork_at (by omega) (m2 15 le_rfl) line904).1 (by
          simp only [Term.eval, op_ne, op_add, hs 111010 (.inl (by decide)), l4]; rw [ite_eq_left (by omega)]; decide)
        have n3 := (past_line hn hend m1 (m2 15 le_rfl) (by decide)).1
        have q1 := edge_far W (by omega) (m2 15 le_rfl) hb (edge_eq% 904 889) (v := 111009) (by find) (by decide)
        have q2 := edge_far W (by omega) (m2 15 le_rfl) hb (edge_eq% 904 889) (v := 111010) (by find) (by decide)
        simp only [Term.eval, op_add, hs 111009 (.inl (by decide)), hs 111010 (.inl (by decide)), l3, l4] at q1 q2
        exact ⟨_, n3, hb, by rw [q1]; omega, by rw [q2]; omega⟩
    obtain ⟨j, l1, l2, l3, -⟩ := loop (x / 128) (by omega)
    obtain ⟨m1, m2⟩ := walk_flat hn hend l1 l2 w5 (by decide)
    have hpc : W.pc t (j + (6 + d)) = 889 + (6 + d) := m2 (6 + d) (by omega)
    have hs := (at_head W (q := 889) (by omega) hpc (by unfold len; omega) (by have := heads875.1 (5 + d) (by omega); rwa [show 5 + d + 1 = 6 + d by omega] at this) (by omega)).2 111009 (.inl (by decide))
    refine ⟨j + (6 + d), by omega, 111009, 0, ?_, ?_⟩
    · rw [hpc]
      simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hd
      rcases hd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> decide
    · rw [hs, show j + (6 + d) - (889 + (6 + d) - 889) = j by omega, l3]; omega
end World
end Lachesis.MegaMoeEightGpus
