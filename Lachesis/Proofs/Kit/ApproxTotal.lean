import Tools.ApproxMono
import Proofs.Kit.Step

/-! # A valid result for an approximate instruction on arbitrary source words -/

namespace Lachesis.Float

open FloatLib.Floats.Formats.BinaryInterchange

private theorem inf_f32 (neg : Bool) : f32.inf neg = some (f32.sign neg + 0x7f800000) := by
  cases neg <;> decide

/-- Rounding a finite value to nearest in half or single precision gives a word. -/
theorem Fmt.round_fin {f : Fmt} (hf : f = f16 ∨ f = f32) {e : Ex} (he : e.fin = true) :
    ∃ v, f.round .rn false false e = some v := by
  cases e with
  | num s n d q =>
    obtain ⟨v, hv⟩ : ∃ v, f.inf s = some v := by
      rcases hf with rfl | rfl <;> cases s <;> exact ⟨_, rfl⟩
    simp only [Fmt.round, hv]
    split_ifs <;> exact ⟨_, rfl⟩
  | _ => simp [Ex.fin] at he

private theorem roundRat_notNaN (a : ℚ) {c : Nat} (hc : f32.round .rn false false (ofRat a) = some c) :
    (f32.model c).isNaN = false := by
  simp only [ofRat, Fmt.round, show f32.low = 0 from rfl, pow_zero, mul_one, Option.map_id'] at hc
  generalize decide (a < 0) = neg at hc
  generalize (if a.num.natAbs = 0 then 0 else f32.mag .rn neg false a.num.natAbs a.den 0) = b at hc
  split at hc
  · rename_i hb
    obtain rfl := Option.some.inj hc
    have hmax : f32.maxFin = 0x7f7fffff := by decide
    rw [hmax] at hb
    have he : (f32.model (f32.sign neg + b)).expField < 255 := by
      simp only [Fmt.model, show f32.low = 0 from rfl, pow_zero, Nat.div_one]
      change ((BitVec.ofNat 32 (f32.sign neg + b) >>> (23 : Nat)) &&& BitVec.ofNat 32 255).toNat < 255
      simp only [BitVec.toNat_and, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
      rw [show (255 : Nat) % 2 ^ 32 = 2 ^ 8 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
      rw [show f32.sign neg = if neg then 2 ^ 31 else 0 from rfl]
      split <;> omega
    change (((f32.model (f32.sign neg + b)).expField == 255) &&
      ((f32.model (f32.sign neg + b)).fracField != 0)) = false
    simp [he.ne]
  · cases neg <;> simp [inf_f32] at hc <;> subst c <;> decide

private theorem flush_lt (ftz : Bool) {c : Nat} (hc : c < 2 ^ 32) : f32.flush ftz c < 2 ^ 32 := by
  cases ftz
  · exact hc
  · change (f32.round .rn true false (f32.ex false c)).getD c < 2 ^ 32
    cases h : f32.round .rn true false (f32.ex false c) with
    | none => simpa only [h, Option.getD_none] using hc
    | some r => simpa only [h, Option.getD_some] using f32_round_lt h

private theorem rne_eq_of_between {u : ℚ} {k : ℤ} (hlo : (k : ℚ) - 1 / 2 < u)
    (hhi : u < (k : ℚ) + 1 / 2) : rne u = k := by
  rcases le_or_gt (k : ℚ) u with hu | hu
  · have hf : ⌊u⌋ = k := Int.floor_eq_iff.mpr ⟨hu, by linarith⟩
    have hfr : Int.fract u < 1 / 2 := by unfold Int.fract; rw [hf]; linarith
    simp only [rne, hf, hfr.not_gt, hfr.ne, false_and, or_false, ite_false, add_zero]
  · have hf : ⌊u⌋ = k - 1 := Int.floor_eq_iff.mpr ⟨by push_cast; linarith, by push_cast; linarith⟩
    have hfr : 1 / 2 < Int.fract u := by unfold Int.fract; rw [hf]; push_cast; linarith
    simp only [rne, hf, hfr, true_or, ite_true, sub_add_cancel]

private theorem num_pos_of_pos {q : ℚ} (hq : 0 < q) : 0 < q.num.natAbs :=
  Int.natAbs_pos.mpr (Rat.num_ne_zero.mpr hq.ne')

private theorem mag_eq_rne_of_place (neg : Bool) {q : ℚ} (hq : 0 < q) {L : ℤ}
    (hL : -126 ≤ L) (hhi : q < (2 : ℚ) ^ (L + 1)) (hlo : -126 < L → (2 : ℚ) ^ L ≤ q) :
    (f32.mag .rn neg false q.num.natAbs q.den 0 : ℤ) =
      rne ((((L + 126) * 2 ^ 23 : ℤ) : ℚ) + q * 2 ^ (23 - L)) := by
  obtain ⟨M, hM, hqhi, hqlo, hmag⟩ := mag_spec neg q.num.natAbs q.den (num_pos_of_pos hq) q.den_pos
  rw [natAbs_div_den, abs_of_pos hq] at hqhi hqlo hmag
  have hplace {i j : ℤ} (hij : i < j) : (2 : ℚ) ^ (i + 1) ≤ 2 ^ j :=
    zpow_le_zpow_right₀ (by norm_num) (by omega)
  rcases lt_trichotomy M L with h | rfl | h
  · exact False.elim ((hqhi.trans_le ((hplace h).trans (hlo (by omega)))).false)
  · exact hmag
  · exact False.elim ((hhi.trans_le ((hplace h).trans (hqlo (by omega)))).false)

private theorem ofRat_signed {q : ℚ} (hq : 0 < q) (neg : Bool) :
    ofRat (if neg then -q else q) = .num neg q.num.natAbs q.den 0 := by
  cases neg <;> simp [ofRat, hq, hq.not_gt]

/-- The open interval for a positive irrational magnitude, intersected with its nearest integer's open cell. -/
private theorem round_brackets (x : ℝ) (hx : 0 < x) (hirr : ∀ q : ℚ, (q : ℝ) ≠ x) :
    ∃ a b : ℚ, (a : ℝ) < x ∧ x < (b : ℝ) ∧ ∀ neg : Bool,
      f32.round .rn false false (ofRat (if neg then -a else a)) =
        f32.round .rn false false (ofRat (if neg then -b else b)) := by
  obtain ⟨p, hp, hp'⟩ := exists_mem_Ico_zpow hx (show (1 : ℝ) < 2 by norm_num)
  let L : ℤ := max p (-126)
  have hL : -126 ≤ L := le_max_right ..
  let low : ℚ := if -126 < L then (2 : ℚ) ^ L else 0
  let high : ℚ := (2 : ℚ) ^ (L + 1)
  have hlow0 : 0 ≤ low := by dsimp only [low]; split <;> positivity
  have hlow : (low : ℝ) < x := by
    dsimp only [low]
    split
    · rename_i h
      have hLp : L = p := by dsimp only [L] at *; omega
      refine lt_of_le_of_ne ?_ (hirr _)
      simpa [hLp, Rat.cast_zpow] using hp
    · simpa using hx
  have hhigh : x < (high : ℝ) := by
    have hpow : (2 : ℝ) ^ (p + 1) ≤ 2 ^ (L + 1) :=
      zpow_le_zpow_right₀ (by norm_num) (add_le_add_left (le_max_left p (-126)) 1)
    simpa [high, Rat.cast_zpow] using hp'.trans_le hpow
  let offset : ℚ := (((L + 126) * 2 ^ 23 : ℤ) : ℚ)
  let scale : ℚ := (2 : ℚ) ^ (23 - L)
  have hs : 0 < scale := by dsimp [scale]; positivity
  have hsR : (0 : ℝ) < scale := by exact_mod_cast hs
  let u : ℝ := (offset : ℝ) + x * (scale : ℝ)
  let k : ℤ := ⌊u + 1 / 2⌋
  let cut (q : ℚ) : ℚ := (q - offset) / scale
  have hcut (q : ℚ) : (cut q : ℝ) = ((q : ℝ) - offset) / scale := by
    simp [cut, Rat.cast_div]
  have hcutlo : (cut ((k : ℚ) - 1 / 2) : ℝ) < x := by
    refine lt_of_le_of_ne ?_ (hirr _)
    rw [hcut, div_le_iff₀ hsR]
    push_cast
    have hf : (k : ℝ) ≤ u + 1 / 2 := Int.floor_le _
    dsimp only [u] at hf
    linarith
  have hcuthi : x < (cut ((k : ℚ) + 1 / 2) : ℝ) := by
    rw [hcut, lt_div_iff₀ hsR]
    push_cast
    have hf : u + 1 / 2 < (k : ℝ) + 1 := Int.lt_floor_add_one _
    dsimp only [u] at hf
    linarith
  let lo := max (low : ℝ) (cut ((k : ℚ) - 1 / 2) : ℝ)
  let hi := min (high : ℝ) (cut ((k : ℚ) + 1 / 2) : ℝ)
  obtain ⟨a, ha, hax⟩ := exists_rat_btwn (show lo < x from max_lt hlow hcutlo)
  obtain ⟨b, hxb, hb⟩ := exists_rat_btwn (show x < hi from lt_min hhigh hcuthi)
  have hmag (q : ℚ) (hqlo : lo < (q : ℝ)) (hqhi : (q : ℝ) < hi) (neg : Bool) :
      0 < q ∧ (f32.mag .rn neg false q.num.natAbs q.den 0 : ℤ) = k := by
    obtain ⟨hqlo, hqcutlo⟩ := max_lt_iff.mp hqlo
    obtain ⟨hqhi, hqcuthi⟩ := lt_min_iff.mp hqhi
    have hqlo' : low < q := by exact_mod_cast hqlo
    have hqhi' : q < high := by exact_mod_cast hqhi
    have hq : 0 < q := hlow0.trans_lt hqlo'
    refine ⟨hq, (mag_eq_rne_of_place neg hq hL hqhi' (fun h => ?_)).trans ?_⟩
    · simpa [low, h] using hqlo'.le
    have hqcutlo' : cut ((k : ℚ) - 1 / 2) < q := by exact_mod_cast hqcutlo
    have hqcuthi' : q < cut ((k : ℚ) + 1 / 2) := by exact_mod_cast hqcuthi
    change rne (offset + q * scale) = k
    apply rne_eq_of_between
    · exact sub_lt_iff_lt_add.mp ((div_lt_iff₀ hs).mp hqcutlo') |>.trans_eq (add_comm ..)
    · exact lt_sub_iff_add_lt.mp ((lt_div_iff₀ hs).mp hqcuthi') |>.trans_eq' (add_comm ..)
  refine ⟨a, b, hax, hxb, fun neg => ?_⟩
  obtain ⟨ha0, ham⟩ := hmag a ha (hax.trans (hxb.trans hb)) neg
  obtain ⟨hb0, hbm⟩ := hmag b (ha.trans (hax.trans hxb)) hb neg
  have hm : f32.mag .rn neg false a.num.natAbs a.den 0 = f32.mag .rn neg false b.num.natAbs b.den 0 := by
    exact_mod_cast ham.trans hbm.symm
  simp only [ofRat_signed ha0, ofRat_signed hb0, Fmt.round, (num_pos_of_pos ha0).ne',
    (num_pos_of_pos hb0).ne', ite_false, hm]

private theorem rounds_f32 (y : ℝ) : ∃ c, Rounds f32 y c := by
  by_cases hy : ∃ a : ℚ, (a : ℝ) = y
  · obtain ⟨a, rfl⟩ := hy
    obtain ⟨c, hc⟩ := Fmt.round_fin (.inr rfl) (e := ofRat a) rfl
    exact ⟨c, a, a, le_rfl, le_rfl, hc, hc⟩
  push Not at hy
  have hy0 : y ≠ 0 := fun h => hy 0 (by simpa using h.symm)
  have hirr (q : ℚ) : (q : ℝ) ≠ |y| := by
    intro hq
    rcases abs_choice y with h | h
    · exact hy q (hq.trans h)
    · apply hy (-q)
      rw [Rat.cast_neg, hq, h, neg_neg]
  obtain ⟨a, b, ha, hb, hr⟩ := round_brackets |y| (abs_pos.mpr hy0) hirr
  by_cases hs : y < 0
  · rw [abs_of_neg hs] at ha hb
    have hr' := hr true
    simp only [ite_true] at hr'
    obtain ⟨c, hc⟩ := Fmt.round_fin (.inr rfl) (e := ofRat (-a)) rfl
    refine ⟨c, -b, -a, ?_, ?_, hr'.symm.trans hc, hc⟩ <;> push_cast <;> linarith
  · rw [abs_of_nonneg (le_of_not_gt hs)] at ha hb
    have hr' := hr false
    simp only [Bool.false_eq_true, ite_false] at hr'
    obtain ⟨c, hc⟩ := Fmt.round_fin (.inr rfl) (e := ofRat a) rfl
    exact ⟨c, a, b, ha.le, hb.le, hc, hr'.symm.trans hc⟩

private theorem bound_nonneg {g : Fn} {xs : List Ex} {e : Err} (h : g.bound xs = some e) :
    0 ≤ e.abs ∧ 0 ≤ e.rel := by
  unfold Fn.bound at h
  split at h <;> (try split_ifs at h) <;> simp only [Option.some.injEq, reduceCtorEq] at h
  all_goals subst e; constructor <;> (try unfold tp) <;> positivity

/-- For step existence only. Valid steps may use any result satisfying the PTX bound. -/
theorem holds_total (g : Fn) (ftz : Bool) (xs : List Nat) : ∃ r, Holds g ftz xs r := by
  unfold Holds
  dsimp only
  split
  · rename_i v hv
    cases h : f32.round .rn ftz false v with
    | none => exact ⟨f32.canon, by decide, by decide⟩
    | some r => exact ⟨r, f32_round_lt h, rfl⟩
  · rename_i hv
    cases h : g.bound (xs.map (f32.ex ftz)) with
    | none => exact ⟨f32.flush ftz 0, flush_lt ftz (by decide), 0, rfl, by simp⟩
    | some e =>
      let y := g.real ((xs.map (f32.ex ftz)).map fun x => (x.toRat : ℝ))
      obtain ⟨c, hc⟩ := rounds_f32 y
      have ⟨a, _, _, _, ha, _⟩ := hc
      obtain ⟨ha0, hr0⟩ := bound_nonneg h
      refine ⟨f32.flush ftz c, flush_lt ftz (f32_round_lt ha), c, rfl, fun e' he' => ?_⟩
      have he : e = e' := Option.some.inj he'
      subst e'
      refine ⟨roundRat_notNaN a ha, y, c, ?_, hc, ?_⟩
      · change |y - y| ≤ e.abs + e.rel * |y|
        simpa only [sub_self, abs_zero] using add_nonneg ha0 (mul_nonneg hr0 (abs_nonneg y))
      · simp

end Lachesis.Float
