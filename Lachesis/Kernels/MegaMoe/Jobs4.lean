import Kernels.MegaMoe.Jobs3

/-! # The words of a task -/

namespace Lachesis.MegaMoe
open Front Flow Warp Exec World Iv

set_option maxRecDepth 100000

variable {k : KLaunch} {d : KDecoded} {C : Call} {W : World k d C}

/-- The two shuffles from the lane that found the block: its number, and the block counted from its first. -/
def pickOk2 (s b : Nat) : Bool := (match line (s + 33) with | (none, .shfl .idx x p a q (.imm 31) _) => !(Nat.beq x p) && (rd (bankAt (s + 33)) a).any (fun t => sameT (strip t) (.var 2)) && (rd (bankAt (s + 33)) q).any fun t => sameT (strip t) (laneT s) | _ => false) &&
  (match line (s + 34) with | (none, .shfl .idx x p a q (.imm 31) _) => !(Nat.beq x p) && (rd (bankAt (s + 34)) a).any (fun t => sameT (strip t) (offT s b)) && (rd (bankAt (s + 34)) q).any fun t => sameT (strip t) (laneT s) | _ => false)
theorem pick_two : ∀ x ∈ picks, pickOk2 x.1 x.2 = true := by decide +kernel
theorem pick_one : ∀ x ∈ picks, pickOk x.1 x.2 = true := by decide +kernel
theorem picks_in : ∀ x ∈ picks, x.1 ∈ [1324, 2635] ∧ 100000 ≤ x.2 ∧ x.1 + 36 < len ∧ sharedVar x.2 = true := by decide +kernel

namespace World
variable {N : Nat → Nat}
theorem sums_at (hN : ∀ e < 16, N e ≤ 17280) (hB : sumTo N 32 ≤ 88) {s b : Nat} (hs : (s, b) ∈ picks) (hK : Knows2 W N s) (u : Thread k) (j : Nat) (hj : j < (W.runs u).length) (hpj : W.Past u j) (h6 : s + 15 ≤ W.pc u j) (h7 : W.pc u j < s + 36) : W.ρ u j (ans (s + 14) 0) = sumTo N (ln u + 1) := by
  obtain ⟨hs', hbig, hsl, -⟩ := picks_in _ hs
  have hok := pick_one _ hs
  have hh : ∀ q < 36, headOf (s + q) ≤ s := fun q hq => by
    have := List.all_eq_true.1 (ups_ok s hs').2 q (List.mem_range.2 hq)
    rwa [ble_dec, decide_eq_true_eq] at this
  unfold pickOk at hok
  simp only [Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨h1, -⟩, -⟩, -⟩, -⟩ := hok
  obtain ⟨tm, g1, g2⟩ := (Option.any_eq_true _ _).1 h1
  rw [Bool.and_eq_true] at g2
  have g3 := (W.way u).gave_raw (q := s + 14) hj.le rfl ((W.way u).pc_lt hj) (by have := hh (W.pc u j - s) (by omega); rw [show s + (W.pc u j - s) = W.pc u j by omega] at this; change headOf (W.pc u j) ≤ _; omega) (by change s + 14 < W.pc u j; omega) g1
    (avoid_less g2.2 (by change ans (W.pc u j) 8 ≤ _; unfold ans; omega))
  rw [show W.ρ u j (ans (s + 14) 0) = _ from g3, ← strip_eval, sameT_eq g2.1, level hN hB hs' (fun u j a b c d => (hK u j a b c d).1) 5 le_rfl u j hj hpj (by omega) (by omega) h7, lev_five N (ln_lt u)]

/-- What all lanes hear of the lane that found the block. -/
theorem picked2 {N : Nat → Nat} (hN : ∀ e < 16, N e ≤ 17280) (hB : sumTo N 32 ≤ 88) {s b : Nat} (hs : (s, b) ∈ picks) (hK : Knows2 W N s) {t : Thread k} {i : Nat} (hi : i < (W.runs t).length) (hp : W.Past t (i + 1)) (hb : W.ρ t i b < sumTo N 32) {e : Nat} (he : e < 16) (h6 : sumTo N e ≤ W.ρ t i b) (h7 : W.ρ t i b < sumTo N (e + 1)) :
    (W.pc t i = s + 33 → W.ρ t (i + 1) (ans (s + 33) 0) = e) ∧ (W.pc t i = s + 34 → W.ρ t (i + 1) (ans (s + 34) 0) = W.ρ t i b - sumTo N e) := by
  obtain ⟨hs', hbig, hsl, h5⟩ := picks_in _ hs
  have hok := pick_two _ hs
  unfold pickOk2 at hok
  rw [Bool.and_eq_true] at hok
  obtain ⟨h3, h4⟩ := hok
  have hpi := hp.mono (Nat.le_succ i)
  have hstep : sumTo N (e + 1) = sumTo N e + blk (N e) := by simp [sumTo, nOf, he]
  have two : 2 ^ e < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) (by omega)
  have hq : ∀ {p tq}, W.pc t i = p → s + 21 < p → p < s + 36 → sameT (strip tq) (laneT s) = true → tq.eval (W.ρ t i) = e := fun {p tq} hpc g1 g2 g3 => by
    obtain ⟨e', he', a1, a2, a3⟩ := voted hN hB hs hK hi hpi hpc g1 g2 hb
    obtain rfl := sum_one h6 h7 a1 a2
    rw [← strip_eval, sameT_eq g3, laneT]; simp only [Term.eval, a3]; exact lowest e (by omega)
  constructor
  · intro hpc
    split at h3
    swap
    · cases h3
    rename_i x pp a q mm hl
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_dec, decide_eq_false_iff_not] at h3
    obtain ⟨⟨hxp, h3⟩, h4'⟩ := h3
    obtain ⟨ta, g1, g2⟩ := (Option.any_eq_true _ _).1 h3
    obtain ⟨tq, g3, g4⟩ := (Option.any_eq_true _ _).1 h4'
    have hq := hq hpc (by omega) (by omega) g4
    obtain ⟨n, ⟨u, i', c1, c2, c3, c4, c5, c6, c7, c8⟩, g5⟩ := shfl_idx hi hpi (hp i (Nat.lt_succ_self i)) (by rw [hpc]; exact hl) hxp (by rw [hpc]; exact g1) (by rw [hpc]; exact g3) (by rw [hq]; omega)
    rw [hq] at c3
    have g := (W.way t).gave hi (k := 0) (r := x) (by rw [show line (W.st t i).pc = _ from (congrArg line hpc).trans hl]; rfl) (by decide)
    rw [show (W.st t i).pc = s + 33 from hpc, g5, Option.getD_some, c8, ← strip_eval, sameT_eq g2] at g
    rw [g]; simp only [Term.eval, ln_num c4.le, c3]; omega
  · intro hpc
    split at h4
    swap
    · cases h4
    rename_i x pp a q mm hl
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_dec, decide_eq_false_iff_not] at h4
    obtain ⟨⟨hxp, h3⟩, h4'⟩ := h4
    obtain ⟨ta, g1, g2⟩ := (Option.any_eq_true _ _).1 h3
    obtain ⟨tq, g3, g4⟩ := (Option.any_eq_true _ _).1 h4'
    have hq := hq hpc (by omega) (by omega) g4
    obtain ⟨n, ⟨u, i', c1, c2, c3, c4, c5, c6, c7, c8⟩, g5⟩ := shfl_idx hi hpi (hp i (Nat.lt_succ_self i)) (by rw [hpc]; exact hl) hxp (by rw [hpc]; exact g1) (by rw [hpc]; exact g3) (by rw [hq]; omega)
    rw [hq] at c3
    have d1 : W.ρ t i b = W.ρ u i' b := same_at c1 c2 hi c4 hpi c5 c7 (by rw [hpc, hl]; rfl) c6 h5
    obtain ⟨k1, k2⟩ := hK u i' c4 c5 (by rw [c7, hpc]; omega) (by rw [c7, hpc]; omega)
    have hn : nOf N (ln u) = N e := by rw [c3]; simp [nOf, he]
    rw [hn] at k1
    have g := (W.way t).gave hi (k := 0) (r := x) (by rw [show line (W.st t i).pc = _ from (congrArg line hpc).trans hl]; rfl) (by decide)
    rw [show (W.st t i).pc = s + 34 from hpc, g5, Option.getD_some, c8, ← strip_eval, sameT_eq g2, offT] at g
    simp only [Term.eval] at g
    rw [blk_eval, k1, ← d1, sums_at hN hB hs hK u i' c4 c5 (by rw [c7, hpc]; omega) (by rw [c7, hpc]; omega), c3, op_sub _ _ _ (show blk (N e) ≤ sumTo N (e + 1) by omega),
      show sumTo N (e + 1) - blk (N e) = sumTo N e by omega, Nat.mod_eq_of_lt (show sumTo N e < 2 ^ 32 by omega), op_sub _ _ _ h6, Nat.mod_mod, Nat.mod_eq_of_lt (show W.ρ t i b - sumTo N e < 2 ^ 32 by omega)] at g
    exact g

/-- What the words say of block `b`: its expert, its place among the expert's, its rows. -/
def Cut (N : Nat → Nat) (b e q r : Nat) : Prop := e < 16 ∧ sumTo N e ≤ b ∧ b < sumTo N (e + 1) ∧ q = b - sumTo N e ∧ r = min (N e - q * per (N e)) (per (N e))

/-- Where the ways into a task's telling meet: the shuffles were done. -/
structure PickT (s b v z c r0 : Nat) : Prop where
  pr : predT (s + 36) = [s + 26, s + 35] ∧ (cutOf (s + 36)).isSome ∧ s + 36 < len
  ed : (v, some (.var (ans (s + 33) 0))) ∈ edge (s + 35) (s + 36) ∧ (v + 1, some (.var (ans (s + 34) 0))) ∈ edge (s + 35) (s + 36) ∧ (v + 2, some (.var (ans (s + 35) 0))) ∈ edge (s + 35) (s + 36)
  br : line (s + 26) = (some (r0, true), .bra (s + 36)) ∧ look (bankAt (s + 26)) r0 = some (.binary (.setp .eq 32 false) (.var (ans (s + 21) 0)) (.lit 0))
  hd : headOf (s + 26) = z ∧ headOf (s + 35) = z ∧ z < s + 20 ∧ (s, b) ∈ picks ∧ z ≤ s
theorem pickT1 : PickT 1324 120481 120736 1317 0 1024 := by refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel
theorem pickT2 : PickT 2635 137890 138144 2620 0 2047 := by refine ⟨?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem cut_at (TN : Lanes W N) {s b v z c r0 : Nat} (X : PickT s b v z c r0) {t : Thread k} {j : Nat} (hj : j < (W.runs t).length) (hp : W.Past t (j + 1)) (hq : W.pc t (j + 1) = s + 36)
    (hb : W.ρ t (j + 1) b < sumTo N 32) : Cut N (W.ρ t (j + 1) b) (W.ρ t (j + 1) v) (W.ρ t (j + 1) (v + 1)) (W.ρ t (j + 1) (v + 2)) := by
  obtain ⟨⟨p1, p2, p3⟩, ⟨a1, a2, a3⟩, ⟨b1, b2⟩, ⟨d1, d2, d3, hs, d4⟩⟩ := X
  obtain ⟨hs', hbig, hsl, -⟩ := picks_in _ hs
  have hpr := came_from W hj hq p3 p2
  have hB := sum_blk TN.small
  have hpj := hp.mono (Nat.le_succ j)
  have T := W.way t
  have hbj : W.ρ t (j + 1) b = W.ρ t j b := by
    by_contra h
    have : W.pc t (j + 1) = z := by
      simp only [picks, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hs
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · obtain rfl : z = 1317 := by rw [← d1]; decide +kernel
        exact head_change W hj (by decide) (by decide +kernel) h
      · obtain rfl : z = 2620 := by rw [← d1]; decide +kernel
        exact head_change W hj (by decide) (by decide +kernel) h
    omega
  rw [hbj] at hb ⊢
  rw [p1] at hpr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with h | h
  · exfalso
    obtain ⟨e, he, -, -, h4⟩ := voted TN.each hB hs (knows2 TN hs) hj hpj h (by omega) (by omega) hb
    have hc := (took_br hj h b1 b2).1 (by rw [hq]; omega)
    simp only [Term.eval, op_eq] at hc
    rw [h4, ite_eq_right] at hc
    · exact hc rfl
    · have : 2 ^ e < 2 ^ 32 := Nat.pow_lt_pow_right (by decide) (by omega)
      rw [Nat.mod_eq_of_lt this]; exact Nat.pos_iff_ne_zero.1 (Nat.two_pow_pos e)
  · obtain ⟨e, he, h2, h3, -, h5⟩ := picked TN.each hB hs (knows2 TN hs) hj hp h hb
    have at_ : ∀ q, z ≤ q → q < s + 35 → j - (s + 35 - q) < (W.runs t).length ∧ j - (s + 35 - q) + 1 ≤ j ∧ W.pc t (j - (s + 35 - q)) = q ∧ W.ρ t (j - (s + 35 - q)) b = W.ρ t j b ∧ W.ρ t j (ans q 0) = W.ρ t (j - (s + 35 - q) + 1) (ans q 0) := fun q g1 g2 => by
      obtain ⟨m1, m2, m3, m4⟩ := T.at_ (q := q) hj.le h (by omega) (by omega) g2
      have m5 := T.still' (q := q) hj.le h (by omega) (by omega) g2.le (t := .var b) (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; unfold len at hsl; omega)
      have m6 := T.still' (q := q + 1) hj.le h (by omega) (by omega) (by omega) (t := .var (ans q 0)) (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; omega)
      rw [show j - (s + 35 - (q + 1)) = j - (s + 35 - q) + 1 by omega] at m6
      exact ⟨m3, by omega, m2, m5.symm, m6⟩
    obtain ⟨m1, m2, m3, m4, m5⟩ := at_ (s + 33) (by omega) (by omega)
    obtain ⟨n1, n2, n3, n4, n5⟩ := at_ (s + 34) (by omega) (by omega)
    have r1 := (picked2 TN.each hB hs (knows2 TN hs) m1 (hp.mono (by omega)) (by rw [m4]; exact hb) he (by rw [m4]; exact h2) (by rw [m4]; exact h3)).1 m3
    have r2 := (picked2 TN.each hB hs (knows2 TN hs) n1 (hp.mono (by omega)) (by rw [n4]; exact hb) he (by rw [n4]; exact h2) (by rw [n4]; exact h3)).2 n3
    rw [n4] at r2
    have c1 : W.ρ t (j + 1) v = e := by
      rw [edge_far W hj h hq rfl a1 (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; omega)]; exact m5.trans r1
    have c2 : W.ρ t (j + 1) (v + 1) = W.ρ t j b - sumTo N e := by
      rw [edge_far W hj h hq rfl a2 (by simp only [Term.avoids, Bool.or_eq_true, blt_dec, ble_dec, decide_eq_true_eq]; unfold ans; omega)]; exact n5.trans r2
    have c3 : W.ρ t (j + 1) (v + 2) = W.ρ t (j + 1) (ans (s + 35) 0) := by
      rw [T.enters' hj h hq rfl a3, ans_is W hj (by unfold ans; unfold len at hsl; omega) (by rw [h]; exact ⟨le_rfl, by unfold ans; omega⟩), h, Nat.sub_self]
      simp only [Term.eval, bump]
      rw [ite_eq_left (by unfold ans; omega), Nat.sub_self]
    rw [c1, c2, c3, h5]
    exact ⟨he, h2, h3, rfl, rfl⟩
end World
end Lachesis.MegaMoe
#print axioms Lachesis.MegaMoe.World.cut_at
