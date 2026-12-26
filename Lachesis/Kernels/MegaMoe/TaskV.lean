import Kernels.MegaMoe.Read

/-! # The tasks' numbers where the text needs them

The matrix unit's rows, the second layer's slice, the map of an expert's last tile. -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

theorem doms : domOk 2076 [(1941, 2027), (2077, 2331)] = true ∧ domOk 1383 [(1384, 1534)] = true ∧ domOk 4924 [(4925, 5395)] = true ∧ domOk 1411 [(1412, 1555)] = true ∧ domOk 1402 [(1403, 1411)] = true := by decide +kernel
theorem stops : (line 2070 = (some (1592, true), .bra 2331) ∧ look (bankAt 2070) 1592 = some (.binary (.setp .eq 32 false) (.var 16644) (.lit 0)) ∧ headOf 2076 ≤ 2070) ∧
    (line 1382 = (some (1060, true), .bra 5873) ∧ look (bankAt 1382) 1060 = some (.binary (.setp .eq 32 false) (.var 11132) (.lit 0)) ∧ headOf 1383 ≤ 1382) ∧
    (line 2923 = (some (2288, true), .bra 5395) ∧ look (bankAt 2923) 2288 = some (.binary (.setp .eq 32 false) (.var 23460) (.lit 0)) ∧ headOf 2959 ≤ 2923) ∧
    (line 2959 = (some (2319, true), .bra 4924) ∧ look (bankAt 2959) 2319 = some (.binary (.setp .ne 32 false) (.binary (.and 32) (.var 23460) (.lit 4294967293)) (.lit 1)) ∧ predT 4924 = [2959]) := by decide +kernel
theorem second_in : ∀ p ∈ second, within [(4925, 5395)] p = true := by decide
theorem mma_in : ((List.range len).all fun p => match (line p).2 with | .mma .. => within [(1941, 2027), (2077, 2331)] p | _ => true) = true := by decide +kernel
theorem c1402 : constOk 122016 1402 [1310720, 3670016, 4980736, 2621440] = true := by decide +kernel
def lastT : Term := .binary (.add 64) (.binary (.add 64) (.lit 6029312) (.binary (.mulWide 32 false) (.binary (.add 32) (.var 11132) (.lit 4294967295)) (.lit 1792))) (.binary (.mulWide 32 false) (.binary (.add 32) (.binary (.shr 32 false) (.binary (.add 32) (.var 11164) (.lit 15)) (.lit 4)) (.lit 4294967295)) (.lit 128))
theorem edges1411 : predT 1411 = [1403, 1410] ∧ (122272, some (Term.var 122016)) ∈ edge 1403 1411 ∧ (122272, some lastT) ∈ edge 1410 1411 ∧ line 1403 = (some (1071, true), .bra 1411) ∧ look (bankAt 1403) 1071 = some (.binary (.setp .gt 32 false) (.binary (.add 32) (.var 11164) (.lit 15)) (.lit 239)) ∧ headOf 1410 ≤ 1403 := by decide +kernel
theorem lastT_num {x r : Nat} (h1 : 1 ≤ x) (h2 : x ≤ 2) (h3 : 1 ≤ r) (h4 : r + 15 ≤ 239) {ρ : Valuation} (hx : ρ 11132 = x) (hr : ρ 11164 = r) : lastT.eval ρ ∈ tokL := by
  have : lastT.eval ρ = 6029312 + 128 * (14 * (x - 1) + ((r + 15) / 16 - 1)) := by
    simp only [lastT, Term.eval, hx, hr, op_add, op_wide32, op_shr _ _ _ (show 4 ≤ 32 by decide) (show 4 < 2 ^ 32 by decide)]
    rw [show (x + 4294967295) % 2 ^ 32 = x - 1 by omega, show (r + 15) % 2 ^ 32 % 2 ^ 32 / 2 ^ 4 = (r + 15) / 16 by omega, show ((r + 15) / 16 + 4294967295) % 2 ^ 32 = (r + 15) / 16 - 1 by omega,
      show (x - 1) % 2 ^ 32 = x - 1 by omega, show ((r + 15) / 16 - 1) % 2 ^ 32 = (r + 15) / 16 - 1 by omega]
    omega
  rw [this]
  exact List.mem_append_right _ (List.mem_map.2 ⟨_, List.mem_range.2 (by omega), rfl⟩)

namespace World
/-- A line's number is kept while the thread stays behind it. -/
theorem kept (W : World k d C) {t : Thread k} {j i H p : Nat} {D : List (Nat × Nat)} (hj : j < i) (hi : i ≤ (W.runs t).length) (hs : ∀ m, j < m → m ≤ i → within D (W.pc t m) = true) (hp : p < len) (hD : within D p = false) : W.ρ t i (ans p 0) = W.ρ t (j + 1) (ans p 0) :=
  (W.way t).hold_ans (i := j + 1) (by decide) hp hj hi fun m h1 h2 h3 => by
    have := hs m (by omega) h2.le; rw [show W.pc t m = p from h3, hD] at this; cases this

theorem eq0_no {x : Nat} (h : (if x % 2 ^ 32 = 0 % 2 ^ 32 then 1 else 0) = 0) : x ≠ 0 := by
  rintro rfl; simp at h

/-- **The matrix unit's task has 1 to 240 rows.** -/
theorem height_ok (TN : Lanes W N) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) : Height W t i := by
  rintro ⟨kd, a, o, x, aT, b, i', ms, sc, en, hl⟩
  have T := W.way t
  have hin := List.all_eq_true.1 mma_in _ (List.mem_range.2 (T.pc_lt hi))
  rw [show (line (W.st t i).pc).2 = _ from hl] at hin
  obtain ⟨j, hj, hK, hs⟩ := T.since_dom doms.1 hi.le hin (T.pc_lt hi)
  have hK : W.pc t j = 2076 := hK
  have hjl : j < (W.runs t).length := by omega
  have hpj : W.Past t (j + 1) := hp.mono hj
  obtain ⟨n, u, iu, h0, h5⟩ := two_words (.head _) hjl hpj hK
  obtain ⟨a1, a2, a3⟩ := stops.1
  have hc := T.passed1 (i := j) (p := 2076) (q := 2070) (r := 1592) (u := 2331) hjl.le hK (by decide) a3 (by decide) a1 a2 (by decide)
  simp only [Term.eval, op_eq] at hc
  have hk0 : W.ρ t (j + 1) (ans 2068 0) = W.ρ t j 16644 := keep_ans W hjl (by decide) (.inl (by rw [hK]; decide))
  have := word_rows TN h0 h5 (by rw [hk0]; exact eq0_no hc)
  rw [show (16708 : Nat) = ans 2076 0 from rfl, kept W (H := 0) hj hi.le hs (by decide) (by decide)]
  exact this

/-- **In the second layer a task's slice is below 8.** -/
theorem slice_ok {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) (hs2 : W.pc t i ∈ second) : W.ρ t i 23532 ≤ 7 := by
  have T := W.way t
  obtain ⟨j, hj, hK, hs⟩ := T.since_dom doms.2.2.1 hi.le (second_in _ hs2) (T.pc_lt hi)
  have hK : W.pc t j = 4924 := hK
  obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := by
    cases j with
    | zero => exact absurd (T.pc0.symm.trans hK) (by decide)
    | succ m => exact ⟨m, rfl⟩
  have hm : m < (W.runs t).length := by omega
  obtain ⟨-, -, ⟨a1, a2, a3⟩, b1, b2, b3⟩ := stops
  have h := came_from W hm hK (by decide) (by decide +kernel)
  rw [b3, List.mem_singleton] at h
  have hb := (took_br hm h b1 b2).1 (by rw [hK]; decide)
  have hc := T.passed1 (i := m) (p := 2959) (q := 2923) (r := 2288) (u := 5395) hm.le h (by decide) a3 (by decide) a1 a2 (by decide)
  simp only [Term.eval, op_eq, op_ne, op_and] at hc hb
  obtain ⟨c1, c2, c3, c4⟩ := T.at_ (q := 2929) hm.le h (by decide) (a3.trans (by decide)) (by decide)
  have hpm : W.Past t (m - (2959 - 2929) + 1) := hp.mono (by omega)
  obtain ⟨n, u, iu, h0, h3⟩ := two_words (.tail _ (.tail _ (.head _))) c3 hpm c2
  have k0 : ∀ v, v < ans 2930 0 → W.ρ t m v = W.ρ t (m - (2959 - 2929) + 1) v := fun v hv => by
    have := T.still' (q := 2930) hm.le h (by decide) (a3.trans (by decide)) (by decide) (t := .var v) (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; exact .inl hv)
    rw [show m - (2959 - 2929) + 1 = m - (2959 - 2930) by omega]; exact this
  rw [show (23460 : Nat) = ans 2920 0 from rfl, k0 _ (by decide)] at hb hc
  have := word_slice h0 h3 ⟨eq0_no hc, fun h1 => by rw [h1] at hb; exact hb (by decide)⟩
  have e1 : W.ρ t i 23532 = W.ρ t (m + 1) 23532 := T.hold_ans (K := 2929) (k := 0) (i := m + 1) (by decide) (by decide) (by omega) hi.le fun q h1 h2 h3 => by
    rcases Nat.lt_or_eq_of_le h1 with h1 | rfl
    · have := hs q h1 h2.le; rw [h3] at this; revert this; decide
    · rw [show (W.st t (m + 1)).pc = 4924 from hK] at h3; cases h3
  have e2 : W.ρ t (m + 1) 23532 = W.ρ t m 23532 := keep_ans W hm (by decide) (.inl (by rw [h]; decide))
  rw [e1, e2, k0 _ (by decide)]; exact this

/-- **The tokens loader's tile has its map.** -/
theorem named_ok (TN : Lanes W N) (B : ∀ (t : Thread k) (i : Nat), i ≤ (W.runs t).length → W.Past t i → Given W sumB t i) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t i) : Named W t i := by
  intro h18
  have T := W.way t
  obtain ⟨j, hj, hK, hs⟩ := T.since_dom doms.2.1 hi.le (by rw [show (W.st t i).pc = 1518 from h18]; decide) (T.pc_lt hi)
  have hK : W.pc t j = 1383 := hK
  have hjl : j < (W.runs t).length := by omega
  have hpj : W.Past t (j + 1) := hp.mono hj
  obtain ⟨n, u, iu, h0, h5⟩ := two_words (.tail _ (.head _)) hjl hpj hK
  obtain ⟨-, ⟨a1, a2, a3⟩, -⟩ := stops
  have hc := T.passed1 (i := j) (p := 1383) (q := 1382) (r := 1060) (u := 5873) hjl.le hK (by decide) a3 (by decide) a1 a2 (by decide)
  simp only [Term.eval, op_eq] at hc
  have hk0 : W.ρ t (j + 1) (ans 1379 0) = W.ρ t j 11132 := keep_ans W hjl (by decide) (.inl (by rw [hK]; decide))
  have hne : W.ρ t (j + 1) (ans 1379 0) ≠ 0 := by rw [hk0]; exact eq0_no hc
  have hr := word_rows TN h0 h5 hne
  have hx2 : W.ρ t (j + 1) (ans 1379 0) ≤ 2 := by
    obtain ⟨b1, b2, -, -, -, -, b3⟩ := h0
    rcases b3 with ⟨-, tm, b5, b6⟩ | ⟨-, b5⟩
    · obtain rfl : tm = .var 138404 := (Option.some.inj b5).symm
      obtain ⟨y, e, -, g, -⟩ := (wide (F := []) rfl schedT_ok schedG_ok b1.le b2 (sched_given B iu b1.le b2)).1 (138404, ⟨0, 0, 2, 1, 0⟩) (List.mem_append_left _ (by simp [schedT]))
      have e : W.ρ u iu 138404 = 0 + y := e
      have g : y ≤ 2 := g
      simp only [Term.eval] at b6; omega
    · rw [b5]; decide
  -- the last coming to the choice
  obtain ⟨j2, hj2, hK2, hs2⟩ := T.since_dom doms.2.2.2.1 hi.le (by rw [show (W.st t i).pc = 1518 from h18]; decide) (T.pc_lt hi)
  have hK2 : W.pc t j2 = 1411 := hK2
  obtain ⟨m, rfl⟩ : ∃ m, j2 = m + 1 := by
    cases j2 with
    | zero => exact absurd (T.pc0.symm.trans hK2) (by decide)
    | succ m => exact ⟨m, rfl⟩
  have hm : m < (W.runs t).length := by omega
  have hjm : j < m := by
    by_contra hc
    have h1 : j ≠ m + 1 := fun h => by rw [h, hK2] at hK; cases hK
    have h2 : j ≠ m := fun h => by
      subst h
      have := came_from W hm hK2 (by decide) (by decide +kernel)
      rw [edges1411.1, hK] at this; revert this; decide
    have := hs2 j (by omega) hj.le
    rw [show (W.st t j).pc = 1383 from hK] at this; revert this; decide
  have hv : ∀ q ∈ [1379, 1383], ∀ m', j < m' → m' ≤ i → W.ρ t m' (ans q 0) = W.ρ t (j + 1) (ans q 0) := fun q hq m' h1 h2 =>
    kept W (H := 0) h1 (by omega) (fun q' h3 h4 => hs q' h3 (by omega)) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; unfold len; omega) (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl <;> decide)
  have hmp : W.pc t m ∈ predT 1411 := came_from W hm hK2 (by decide) (by decide +kernel)
  obtain ⟨e0, e1, e2, e3, e4, e5⟩ := edges1411
  rw [e0] at hmp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hmp
  have hold : W.ρ t i 122272 = W.ρ t (m + 1) 122272 := by
    refine T.hold (H := 1411) (fun q hq ho => ?_) (by decide) hj2.le hi.le fun q h1 h2 h3 => ?_
    · have := List.all_eq_true.1 (by decide +kernel : ((List.range len).all fun p => !ownBy p 122272 || Nat.beq p 1411) = true) q (List.mem_range.2 hq)
      rw [ho] at this; simpa using this
    · have := hs2 q h1 h2; rw [h3] at this; revert this; decide
  rw [hold]
  rcases hmp with h | h
  · have f1 : W.ρ t (m + 1) 122272 = W.ρ t m 122016 := edge_far W hm h hK2 rfl e1 (by decide)
    rw [f1]
    have := T.consts c1402 hm.le (.inl (T.dom doms.2.2.2.2 hm.le (by rw [show (W.st t m).pc = 1403 from h]; decide) (T.pc_lt hm)))
    refine List.mem_append_left _ ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    tauto
  · have f1 := edge_far W hm h hK2 rfl e2 (by decide)
    rw [f1]
    have hb := T.passed1 (i := m) (p := 1410) (q := 1403) (r := 1071) (u := 1411) hm.le h (by decide) e5 (by decide) e3 e4 (by decide)
    have v0 := hv 1379 (by simp) m hjm (by omega)
    have v5 := hv 1383 (by simp) m hjm (by omega)
    have v5' : W.ρ t m 11164 = W.ρ t (j + 1) (ans 1383 0) := v5
    simp only [Term.eval, op_gt, op_add, v5'] at hb
    refine lastT_num (Nat.pos_of_ne_zero hne) hx2 hr.1 ?_ v0 v5
    by_contra hc
    rw [ite_eq_left (by have := hr.2; omega)] at hb; cases hb
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.height_ok
#print axioms Lachesis.MegaMoe.World.slice_ok
#print axioms Lachesis.MegaMoe.World.named_ok
