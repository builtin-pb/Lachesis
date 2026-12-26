import Kernels.MegaMoeEightGpus.ReadB
import Kernels.MegaMoeEightGpus.Task5
import Kernels.MegaMoeEightGpus.CellsV
import Kernels.MegaMoeEightGpus.Give

/-! # The tasks' numbers where the text needs them

A tile and a slice as loaders and the last unit are told them (`World.loads_in`), the map of the tokens' tile (`World.named_ok`), the matrix unit's rows (`World.height_ok`). They rest on the sums alone. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C}

theorem mma_lines : ((List.range len).all fun p => match (line p).2 with | .mma .. => within [(1974, 2094), (2110, 2377)] p && Nat.beq (roleAt p) (2 ^ 12) | _ => true) = true := by decide +kernel
theorem map_lines : roleAt 1413 = 2 ^ 8 + 2 ^ 9 := by decide +kernel
theorem maps_named : (mapsL.all fun x => !(Nat.beq x.2.1 1 && Nat.beq x.2.2.1 0 && Nat.ble x.2.2.2 12288) || tokL.any (Nat.beq x.1)) = true := by decide +kernel
theorem task_regs : (Instr.dsts (line 1224).2)[0]? = some 920 ∧ (Instr.dsts (line 3439).2)[0]? = some 2743 ∧ (Instr.dsts (line 3447).2)[0]? = some 2748 := by decide +kernel

namespace World
/-- **A task's tile is one of the 559 or fewer that there are.** -/
theorem tile_word (S : Sums W) {c n y : Nat} {u : Thread k} {iu : Nat} (h : W.Told8 c n 4 y u iu) : y ≤ 559 := by
  obtain ⟨h1, h2, -, -, -, -, T, tm, a1, a2, rfl⟩ := h
  obtain ⟨kd, b, s, h5, h6, h7, -⟩ := words_at h1 h2 a1
  by_cases hk : 1 ≤ kd ∧ kd ≤ 2
  swap
  · rw [h7 _ a2]; unfold Kinds at h5; omega
  simp only [taskT8, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at a1
  rcases a1 with ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩ | ⟨hp, rfl⟩
  · have := h6 _ rfl; change 3 = kd at this; omega
  · have := h6 _ rfl; change 4 = kd at this; omega
  · have h8 := h6 _ rfl
    simp only [Term.eval] at h8
    cases a2
    have := expert_few (C := C) W.set
    rcases kind_rows S iu h1.le h2 with h9 | ⟨-, -, h9⟩
    · rw [h9] at h8; omega
    · refine (Nat.mod_le _ _).trans ?_
      change W.ρ u iu 140710 ≤ 559
      unfold expertBlks at this; omega
  · have := h6 _ rfl; change 4 = kd at this; omega
  · have := h6 _ rfl; change 0 = kd at this; omega

/-- **The numbers that a thread reads of its task are in their ranges.** -/
theorem loads_in (S : Sums W) {t : Thread k} {j : Nat} (hj : j < (W.runs t).length) (hp : W.Past t (j + 1)) : ∀ x ∈ loads, W.ρ t (j + 1) x.1 ≠ W.ρ t j x.1 → InIv (starts k C t) (W.ρ t (j + 1) x.1) x.2 := by
  obtain ⟨d1, d2, d3⟩ := task_regs
  have O := starts_ok W t
  intro x hx hne
  simp only [loads, List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl <;> obtain ⟨c1, c2, -⟩ := ans_change W hj (by decide) hne <;> simp only [ans] at c1 c2
  · obtain ⟨n, u, iu, -, g⟩ := word_got (p := 1224) (x := 4) (m := 4) (a := 117152) (by decide) hj hp (by omega) (by decide) (by decide) d1
    exact upto_ok O (tile_word S g)
  · obtain ⟨n, u, iu, -, g⟩ := word_got (p := 3439) (x := 4) (m := 1) (a := 144544) (by decide) hj hp (by omega) (by decide) (by decide) d2
    exact upto_ok O (tile_word S g)
  · obtain ⟨n, u, iu, -, g⟩ := word_got (p := 3447) (x := 3) (m := 1) (a := 144544) (by decide) hj hp (by omega) (by decide) (by decide) d3
    exact upto_ok O ((told_low g).2 rfl)

/-- **The tokens' loader's tile has its map.** -/
theorem named_ok (S : Sums W) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) : Named W t i := fun h => by
  have hw : wp t = 4 := by
    have hr := role hi hp (by omega)
    rw [h, map_lines] at hr
    have key : ∀ w < 16, ∀ r < 2, (2 ^ 8 + 2 ^ 9).testBit (2 * w + r) = true → w = 4 := by decide
    exact key _ (W.wp_lt t) _ (rk_lt t) hr
  have hm := List.all_eq_true.1 maps_named _ (la_map S hw hi.le hp (by omega))
  obtain ⟨-, -, -, -, h3⟩ := la_rows S hw hi.le hp (by omega)
  rw [show Nat.ble _ 12288 = true from Nat.ble_eq_true_of_le (by change 64 * ((W.ρ t i (ans 1288 0) + 15) / 16 * 16) ≤ 12288; omega)] at hm
  have hm : tokL.any (Nat.beq (W.ρ t i 118432)) = true := hm
  obtain ⟨a, h1, h2⟩ := List.any_eq_true.1 hm
  have h2 : W.ρ t i 118432 = a := Nat.eq_of_beq_eq_true h2
  rw [h2]; exact h1

/-- **The matrix unit's task has 1 to 192 rows.** -/
theorem height_ok (S : Sums W) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) : Height W t i := by
  rintro ⟨kd, a, o, x, aT, b, i', ms, sc, en, hl⟩
  have h := List.all_eq_true.1 mma_lines _ (List.mem_range.2 ((W.way t).pc_lt hi))
  rw [show (line (W.st t i).pc).2 = _ from hl] at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  have h1 : 1974 ≤ W.pc t i ∧ W.pc t i < 2094 ∨ 2110 ≤ W.pc t i ∧ W.pc t i < 2377 := win2.1 h1
  have h2 : roleAt (W.pc t i) = 2 ^ 12 := Nat.eq_of_beq_eq_true h2
  have hr := role hi hp (by omega)
  rw [h2] at hr
  have key : ∀ w < 16, ∀ r < 2, (2 ^ 12).testBit (2 * w + r) = true → w = 6 ∧ r = 0 := by decide
  obtain ⟨hw, hr⟩ := key _ (W.wp_lt t) _ (rk_lt t) hr
  obtain ⟨j, hj, h3, h4⟩ : ∃ j ≤ i, 2110 = W.pc t j ∧ W.ρ t i 16972 = W.ρ t j 16972 := by
    have T := W.way t
    obtain ⟨J, hJ, hJp, hin⟩ := T.since_dom task_doms.2.2.1 hi.le (win2.2 h1) (by change W.pc t i < tlen; unfold tlen; omega)
    have hJp : W.pc t J = 2109 := hJp
    have hJl : J < (W.runs t).length := by omega
    have hs : W.pc t (J + 1) = 2110 := by
      have h1 := (T.nx hJl).straight (g := (line 2109).1) (i := (line 2109).2) (by rw [show (W.st t J).pc = 2109 from hJp]) (by decide +kernel) (.inl (by decide +kernel))
      change W.pc t (J + 1) = W.pc t J + 1 at h1
      rw [h1, hJp]
    refine ⟨J + 1, hJ, hs.symm, T.hold_ans (K := 2109) (k := 0) (by decide) (by decide) hJ hi.le fun m a b c => ?_⟩
    have := hin m (by omega) b.le; rw [show (W.st t m).pc = 2109 from c] at this; revert this; decide
  obtain ⟨n, -, -, h5, h6, -⟩ := mat_rows S hw hr (i := j) (by omega) (hp.mono hj) (by omega)
  rw [h4]; exact ⟨h5, h6⟩
end World
end Lachesis.MegaMoeEightGpus
