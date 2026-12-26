import Kernels.MegaMoe.FillB
import Kernels.MegaMoe.FillC
import Kernels.MegaMoe.FillT

/-! # Which byte of the device's memory a byte of a stage comes from -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World

set_option maxRecDepth 100000

/-! ## The exchange within a row -/

theorem xor_row {K v t : Nat} (hv : v < 128) (ht : t < 128) : (128 * K + v) ^^^ t = 128 * K + (v ^^^ t) := by
  have h2 : v ^^^ t < 128 := Nat.xor_lt_two_pow (n := 7) hv ht
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, show 128 = 2 ^ 7 from rfl, Nat.testBit_two_pow_mul_add _ hv, Nat.testBit_two_pow_mul_add _ h2]
  by_cases hi : i < 7
  · simp [hi]
  · have : t.testBit i = false := Nat.testBit_lt_two_pow (lt_of_lt_of_le ht (Nat.pow_le_pow_right (show 0 < 2 by decide) (show 7 ≤ i by omega)))
    simp [hi, this]
/-- Byte `z` of a tile's row `R` stands at `swung R z`. -/
theorem swz_swung {m : Tmap} (hs : m.span = 128 ∧ m.atom = 16) {sh R z : Nat} (h : sh % 1024 = 0) (hz : z < 128) : swz m (sh + (128 * R + z)) = sh + swung R z := by
  unfold swz swung
  rw [hs.1, hs.2]
  obtain ⟨K, rfl⟩ := Nat.dvd_of_mod_eq_zero h
  have h1 : (1024 * K + (128 * R + z)) / 128 % (128 / 16) = R % 8 := by omega
  have h3 : R % 8 * 16 < 128 := by omega
  rw [h1, show 1024 * K + (128 * R + z) = 128 * (8 * K + R) + z by omega, xor_row hz h3, Nat.mul_comm 16]
  omega
theorem swung_lt {R z : Nat} (hz : z < 128) : swung R z < 128 * R + 128 := by
  unfold swung
  have : z ^^^ (16 * (R % 8)) < 128 := Nat.xor_lt_two_pow (n := 7) hz (by omega)
  omega
theorem swz_flat {m : Tmap} (hs : m.span = 16 ∧ m.atom = 16) (l : Nat) : swz m l = l := by unfold swz; rw [hs.1, hs.2]; simp [Nat.mod_one]

theorem turn_low {R : Nat} (h : R < 128) : turn R < 128 := by unfold turn; omega
theorem turn_low' {R : Nat} (h : R < 240) : turn R < 256 := by unfold turn; omega
theorem turn_add {X R : Nat} (hX : X % 128 = 0) (h : R < 128) : turn (X + R) = X + turn R := by unfold turn; omega

/-! ## The maps by their numbers -/

section
variable {H : Bool} {a : Arr → Nat} {n : Nat} {m : Tmap}
theorem map_is (hm : (n, m) ∈ placed H a) : (n = 2 ^ 42 + 1310720 → m = poolMap 128 (a .buffer + 192314112) 120) ∧ (n = 2 ^ 42 + 2621440 → m = poolMap 128 (a .buffer + 246465792) 120) ∧ (n = 2 ^ 42 + 1572864 → m = scaleMap (a .buffer + 235567872) 168960 16 256) ∧ (n = 2 ^ 42 + 2883584 → m = scaleMap (a .buffer + 289719552) 168960 16 256) ∧
    (n = 2 ^ 42 + 1835008 → m = matrixMap H (a .first) 4096) ∧ (n = 2 ^ 42 + 3145728 → m = matrixMap H (a .second) 2048) ∧ (n = 2 ^ 42 + 2097152 → m = scaleMap (a .firstScale) 4096 256 128) ∧ (n = 2 ^ 42 + 3407872 → m = scaleMap (a .secondScale) 2048 256 128) ∧
    ∀ q < 14, (n = 2 ^ 42 + (6029312 + 128 * q) → m = poolMap 128 (a .buffer + 192314112) (8 * (q + 1))) ∧ (n = 2 ^ 42 + (6029312 + 128 * (14 + q)) → m = poolMap 128 (a .buffer + 246465792) (8 * (q + 1))) := by
  unfold placed at hm
  rcases List.mem_append.1 hm with hm | hm
  · obtain ⟨⟨m', i⟩, h3, h4⟩ := List.mem_map.1 hm
    injection h4 with h4 h5
    subst h5
    simp only [nine, List.cons_append, List.nil_append, List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h3
    have hpl : place i = 2 ^ 42 + 2 ^ 18 * (i + 1) := rfl
    rw [hpl] at h4
    rcases h3 with h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 | h3 <;> obtain ⟨rfl, rfl⟩ := h3 <;> subst h4 <;>
      refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun q hq => ⟨fun h => ?_, fun h => ?_⟩⟩ <;> first | rfl | (exfalso; omega)
  · obtain ⟨⟨o, m'⟩, h3, h4⟩ := List.mem_map.1 hm
    injection h4 with h4 h5
    subst h5
    obtain ⟨⟨off, s⟩, h5, h6⟩ := List.mem_flatMap.1 h3
    obtain ⟨q', h7, h8⟩ := List.mem_map.1 h6
    rw [List.mem_range] at h7
    injection h8 with h8 h9
    subst h9
    have hpl : place 22 = 2 ^ 42 + 6029312 := rfl
    rw [hpl] at h4
    simp only [List.zipIdx_cons, List.zipIdx_nil, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h5
    rcases h5 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_, fun q hq => ⟨fun h => ?_, fun h => ?_⟩⟩ <;>
      first | (exfalso; omega) | (obtain rfl : q = q' := by omega
                                  rfl)
end

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C} {N : Nat → Nat}

/-- Where number `j` of row `X + R` of expert `e`'s matrix is. -/
theorem entry_at (k : KLaunch) (d : KDecoded) (C : Call) {a n e X R j : Nat} (hn : n = 4096 ∨ n = 2048) (hX : X % 128 = 0) (hR : R < 128) :
    entry k d C a n e (X + R) j = byte k d (a + (j + ((X % (n / 2) + R) * 2048 + (X / (n / 2) * (strides C.halves n).1 + e * (strides C.halves n).2)))) := by
  unfold entry
  have h1 : (X + R) / (n / 2) = X / (n / 2) ∧ (X + R) % (n / 2) = X % (n / 2) + R := by rcases hn with rfl | rfl <;> omega
  rw [h1.1, h1.2]
  congr 1
  rw [Nat.mul_comm _ e, Nat.mul_comm _ (X / (n / 2))]
  omega

namespace World
/-- The step of a copy, by its round and its place in it. -/
theorem fill_turn {c j g δ : Nat} {w i0 : W.E} {t : Thread k} {i : Nat} {b : Access Loc W.E .unit} (F : Fills W c j g w t i i0 b) (hx : (W.pc t i, δ) ∈ wL ++ wscL) : ∃ q ∈ [0, 4, 8, 12], δ < 4 ∧ W.ρ t i 128417 = q ∧ g % 16 = q + δ ∧ rnd W t i = g / 16 + 1 ∧ wp t = 5 ∧ within [(1555, 1681), (1722, 1917)] (W.pc t i) = true := by
  have hi := ev_lt F.issue
  have hp := past_of F.issue
  have h1 : ∃ y ∈ inL, y.1 ≤ W.pc t i ∧ W.pc t i < y.2.1 ∧ y.2.2.1 = 128418 ∧ y.2.2.2 = δ + 1 := (by decide : ∀ x ∈ wL ++ wscL, ∃ y ∈ inL, y.1 ≤ x.1 ∧ x.1 < y.2.1 ∧ y.2.2.1 = 128418 ∧ y.2.2.2 = x.2 + 1) _ hx
  obtain ⟨⟨a, b', v, x⟩, h2, h3, h4, h5, h6⟩ := h1
  simp only at h3 h4 h5 h6
  subst h5 h6
  obtain ⟨n, n1, n2, n3, n4, -⟩ := step_in hi hp h2 h3 h4
  obtain ⟨n4, n5⟩ := n4 rfl
  have hδ : δ < 4 := (by decide : ∀ x ∈ wL ++ wscL, x.2 < 4) _ hx
  have hg := F.step
  have hw : wp t = 5 := by
    have hf := (full_role (puts_full _ F.line).1 hi hp rfl).2.2.1
    have hj : j = 5 ∨ j = 6 := (by decide : ∀ x ∈ wL ++ wscL, ∀ y ∈ putCp, y.1 = x.1 → y.2 = 5 ∨ y.2 = 6) _ hx _ F.line rfl
    rcases hj with rfl | rfl <;> exact hf
  refine ⟨W.ρ t i 128418, ?_, hδ, n5, by omega, by omega, hw, (by decide : ∀ x ∈ wL ++ wscL, within [(1555, 1681), (1722, 1917)] x.1 = true) _ hx⟩
  obtain ⟨m, hm⟩ := n4
  simp only [List.mem_cons, List.not_mem_nil, or_false]; omega

/-- **What the weights' loader holds of its task**, and its maps. -/
theorem lb_task (TN : Totals W N) {t : Thread k} {i n : Nat} (hw : wp t = 5) (hi : i < (W.runs t).length) (hp : W.Past t i) (hr : within [(1555, 1681), (1722, 1917)] (W.pc t i) = true) (hn : rnd W t i = n + 1) {kd : Nat} (hk : Posted W t.1 n 0 kd) (h0 : kd ≠ 0) :
    ∃ e s, Posted W t.1 n 1 e ∧ Posted W t.1 n 3 s ∧ W.ρ t i (ans 1688 1) = e ∧ W.ρ t i (ans 1688 3) = s ∧ W.ρ t i (ans 1689 1) = 2048 ∧ e < 16 ∧
      (kd = 1 ∧ W.ρ t i (ans 1689 0) = 4096 ∧ s < 16 ∧ W.ρ t i 127392 = 1835008 ∧ W.ρ t i 128160 = 2097152 ∨ kd = 2 ∧ W.ρ t i (ans 1689 0) = 2048 ∧ s < 8 ∧ W.ρ t i 127392 = 3145728 ∧ W.ρ t i 128160 = 3407872) := by
  have T := W.way t
  have rg : ∀ {l : List (Nat × Nat)} {q}, within l q = true ↔ ∃ y ∈ l, y.1 ≤ q ∧ q < y.2 := fun {l q} => by simp [within, ble_dec, blt_dec]
  have wide : ∀ {q}, within [(1555, 1681), (1710, 1917)] q = true → within [(1555, 1681), (1690, 1917)] q = true := fun {q} h => by
    simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h ⊢; omega
  have wide' : ∀ {q}, within [(1555, 1681), (1722, 1917)] q = true → within [(1555, 1681), (1710, 1917)] q = true := fun {q} h => by
    simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at h ⊢; omega
  have word : ∀ {p x m a j : Nat}, (p, x, m, a) ∈ [(1688, 0, 4, 126624), (1689, 6, 2, 126624)] → j < m → Posted W t.1 n (x + j) (W.ρ t i (ans p j)) := fun hx hj => by
    obtain ⟨n', u, iu, h1, h2⟩ := lb_word hx hj hw hi hp (wide (wide' hr))
    obtain rfl : n' = n := by omega
    exact ⟨u, iu, h2⟩
  have w0 := word (p := 1688) (j := 0) (.head _) (by decide)
  have w1 := word (p := 1688) (j := 1) (.head _) (by decide)
  have w3 := word (p := 1688) (j := 3) (.head _) (by decide)
  have w6 := word (p := 1689) (j := 0) (.tail _ (.head _)) (by decide)
  have w7 := word (p := 1689) (j := 1) (.tail _ (.head _)) (by decide)
  obtain ⟨u, iu, J, s, G, Z, -, -, -, -, -, -, hW, hkd, val⟩ := job_won TN.toLanes hk h0
  have v1 := val w1 rfl
  have v3 := val w3 rfl
  have v6 := val w6 rfl
  have v7 := val w7 rfl
  have hlow := (won_low TN.toLanes hW).2
  obtain ⟨-, -, -, k4, -, k5, k6, k7, k8, k9⟩ := hW
  have he := k7.1
  simp only [Term.eval, k6, k8, k9] at v1 v3 v6 v7
  have hk1 : W.ρ t i (ans 1688 0) = kd := posted_one w0 hk
  -- the maps, where they were chosen
  have maps : ∀ {H v v1 v2 : Nat} {D : List (Nat × Nat)}, domOk H D = true → within D (W.pc t i) = true → (∀ q, within D q = true → q ≠ H ∧ q ≠ 1688) → ((List.range len).all fun p => !ownBy p v || Nat.beq p H) = true → 100000 ≤ v → 1689 < H → H < len → (cutOf H).isSome → (∀ p ∈ predT H, 1688 < p) →
      (∀ {j : Nat}, j < (W.runs t).length → W.pc t (j + 1) = H → W.ρ t j (ans 1688 0) = 1 ∨ W.ρ t j (ans 1688 0) = 2 → W.ρ t (j + 1) v = if W.ρ t j (ans 1688 0) = 1 then v1 else v2) → kd = 1 ∨ kd = 2 → W.ρ t i v = if kd = 1 then v1 else v2 := fun {H v v1 v2 D} hD hin hout hown hv hH hHl hcut hpred ch hkk => by
    obtain ⟨j, h1, h2, h3⟩ := T.since_dom hD hi.le hin (T.pc_lt hi)
    have h2 : W.pc t j = H := h2
    obtain ⟨m, rfl⟩ : ∃ m, j = m + 1 := by
      cases j with
      | zero => exact absurd (T.pc0.symm.trans h2) (by omega)
      | succ m => exact ⟨m, rfl⟩
    have hml : m < (W.runs t).length := by omega
    have hge := hpred _ (came_from W hml h2 hHl hcut)
    have e1 : W.ρ t i v = W.ρ t (m + 1) v := T.hold (H := H) (fun q hq ho => by have := List.all_eq_true.1 hown q (List.mem_range.2 hq); rw [ho] at this; simpa using this) hv h1.le hi.le fun q g1 g2 g3 => (hout _ (h3 q g1 g2)).1 g3
    have e2 : W.ρ t i (ans 1688 0) = W.ρ t m (ans 1688 0) := T.hold_ans (K := 1688) (k := 0) (by decide) (by decide) (by omega) hi.le fun q g1 g2 g3 => by
      change W.pc t q = 1688 at g3
      rcases (show q = m ∨ q = m + 1 ∨ m + 1 < q by omega) with rfl | rfl | g4
      · omega
      · omega
      · exact (hout _ (h3 q g4 g2.le)).2 g3
    rw [e1, ch hml h2 (by rw [← e2, hk1]; exact hkk), ← e2, hk1]
  have out : ∀ {x : Nat}, 1709 < x → ∀ q, within [(1555, 1681), (x, 1917)] q = true → q ≠ 1688 ∧ (q < 1681 ∨ x ≤ q) := fun {x} hx q hq => by
    simp only [within, List.any_cons, List.any_nil, Bool.or_false, Bool.or_eq_true, Bool.and_eq_true, ble_dec, blt_dec, decide_eq_true_eq] at hq; omega
  obtain ⟨-, -, d1, d2, o1, o2⟩ := lb_doms
  have m1 := maps d1 (wide' hr) (fun q hq => ⟨by have := (out (x := 1710) (by decide) q hq).2; omega, (out (by decide) q hq).1⟩) o1 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (fun hj hq hx => choice_5 choices5.1 hj hq hx)
  have m2 := maps d2 hr (fun q hq => ⟨by have := (out (x := 1722) (by decide) q hq).2; omega, (out (by decide) q hq).1⟩) o2 (by decide) (by decide) (by decide) (by decide +kernel) (by decide +kernel) (fun hj hq hx => choice_5 choices5.2 hj hq hx)
  refine ⟨_, _, w1, w3, rfl, rfl, by rw [v7]; decide, by rw [v1]; omega, ?_⟩
  rcases kd_cases s with ⟨a1, a2⟩ | ⟨a1, a2⟩
  · have hkd : kd = 1 := hkd.trans a1
    refine .inl ⟨hkd, by rw [v6, a1]; decide, by rw [v3]; omega, ?_, ?_⟩
    · rw [m1 (.inl hkd), ite_eq_left hkd]
    · rw [m2 (.inl hkd), ite_eq_left hkd]
  · have hkd : kd = 2 := hkd.trans a1
    refine .inr ⟨hkd, by rw [v6, a1]; decide, ?_, ?_, ?_⟩
    · rw [v3]; unfold slice; rw [a2]; omega
    · rw [m1 (.inr hkd), ite_eq_right (by omega)]
    · rw [m2 (.inr hkd), ite_eq_right (by omega)]
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.lb_task
