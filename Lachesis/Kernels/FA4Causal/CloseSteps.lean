import Kernels.FA4Causal.CloseSum

/-! # The blocks of a row, one after the other -/

namespace Lachesis.FA4Causal
open Near
open Lachesis.Float (bf16 f32)
open Finset (range)
set_option maxRecDepth 4096

local notation "v[" x "]" => value f32 x

/-- The row's constants: `n` keys kept, `t` their exact exponents, `Y` the words of the column; `κ` bounds the exponents and `M` the values. -/
structure Setting (s n B : Nat) (t : Nat → ℝ) (Y : Nat → Nat) (κ M : ℝ) : Prop where
  pos : (f32.ex false s).pos = true
  size : 0 ≤ κ ∧ κ ≤ 2 ^ 10
  cover : n ≤ 128 * B ∧ B ≤ 8192
  column : 1 / 2 ^ 104 ≤ M ∧ M ≤ 2 ^ 15
  operand : ∀ i < 128 * B, Numerics.Operand bf16 (Y i)
  bound : ∀ i < n, |value bf16 (Y i)| ≤ M

variable {s n B : Nat} {t : Nat → ℝ} {Y : Nat → Nat} {κ M : ℝ}
theorem Setting.nonneg (S : Setting s n B t Y κ M) : 0 ≤ M := le_trans (by positivity) S.column.1

/-- What a row keeps after `z` blocks, the keys from `b` on. -/
structure After (s n : Nat) (t : Nat → ℝ) (Y : Nat → Nat) (κ M : ℝ) (z b top sum out : Nat) : Prop where
  finSum : (f32.ex false sum).fin = true
  finOut : (f32.ex false out).fin = true
  kept : b < n → Score s κ top ∧ (∃ i < n, |v[s] * v[top] - t i| ≤ 80 / 2 ^ 24 * κ) ∧ Steps n t (fun i => value bf16 (Y i)) κ M z b (v[s] * v[top]) v[sum] v[out]
  bare : n ≤ b → top = negInf ∧ v[sum] = 0 ∧ v[out] = 0

/-- The scores of a block, near the exact exponents. -/
def Block (s n : Nat) (t : Nat → ℝ) (κ : ℝ) (b : Nat) (x : Nat → Nat) : Prop := Scores s κ x (b + · < n) ∧ ∀ m < 128, b + m < n → |v[s] * v[x m] - t (b + m)| ≤ 80 / 2 ^ 24 * κ

/-- What is known of a block's maximum and shift. -/
structure Peak (s n : Nat) (t : Nat → ℝ) (κ : ℝ) (b : Nat) (x : Nat → Nat) (top c : Nat) : Prop where
  kept : b < n → Score s κ top ∧ (∃ i < n, |v[s] * v[top] - t i| ≤ 80 / 2 ^ 24 * κ) ∧ (∀ m < 128, b + m < n → v[s] * v[x m] - v[s] * v[top] ≤ 8.0001) ∧ Shifted s top c
  bare : n ≤ b → top = negInf ∧ Shifted s 0 c

variable {z b top c w o' C : Nat} {x p h : Nat → Nat} {r l o a : ℝ}

theorem weights (S : Setting s n B t Y κ M) (hx : Block s n t κ b x) (hp : Peak s n t κ b x top c) (hw : ∀ m < 128, Weighs s c (x m) (p m) (h m)) :
    (∀ m < 128, (f32.ex false (p m)).fin = true ∧ 0 ≤ v[p m] ∧ v[p m] ≤ 257) ∧
      (∀ m < 128, Numerics.Operand bf16 (h m) ∧ 0 ≤ value bf16 (h m) ∧ (value bf16 (h m) ≠ 0 → b + m < n)) ∧
      (b < n → Probabilities n b t (v[s] * v[top]) κ (fun m => v[p m]) fun m => value bf16 (h m)) ∧ (n ≤ b → ∀ m < 128, v[p m] = 0 ∧ value bf16 (h m) = 0) := by
  have hc : (f32.ex false c).fin = true := by
    rcases lt_or_ge b n with hb | hb
    · obtain ⟨h1, -, -, h2⟩ := hp.kept hb
      exact (h2.error S.pos h1.fin h1.scaled S.size.2).1
    · exact ((hp.bare hb).2.error (κ := κ) S.pos rfl (by rw [value_zero, mul_zero, abs_zero]; exact S.size.1) S.size.2).1
  -- a kept key
  have on (m : Nat) (hm : m < 128) (hj : b + m < n) := by
    obtain ⟨h1, -, h2, h3⟩ := hp.kept (by omega)
    exact (hw m hm).error S.pos S.size.1 S.size.2 h1.scaled (h3.error S.pos h1.fin h1.scaled S.size.2) ((hx.1 m hm).1 hj) (hx.2 m hm hj) (h2 m hm hj)
  have off (m : Nat) (hm : m < 128) (hj : ¬b + m < n) : p m = 0 := by
    have := hw m hm
    rw [(hx.1 m hm).2 hj] at this
    exact this.hidden S.pos hc
  have h₁ (m : Nat) (hm : m < 128) : (f32.ex false (p m)).fin = true ∧ 0 ≤ v[p m] ∧ v[p m] ≤ 257 := by
    by_cases hj : b + m < n
    · obtain ⟨g1, g2, g3, -⟩ := on m hm hj; exact ⟨g1, g2, g3⟩
    · rw [off m hm hj, value_zero]; exact ⟨rfl, le_rfl, by norm_num⟩
  have h₂ (m : Nat) (hm : m < 128) :=
    (hw m hm).choose_spec.2.2.error (h₁ m hm).1 (by rw [abs_of_nonneg (h₁ m hm).2.1]; exact (h₁ m hm).2.2.trans (by norm_num))
  have h₃ (m : Nat) (hm : m < 128) (hj : ¬b + m < n) : v[p m] = 0 ∧ value bf16 (h m) = 0 := by
    have : v[p m] = 0 := by rw [off m hm hj]; exact value_zero
    exact ⟨this, (h₂ m hm).2.2.2 this⟩
  refine ⟨h₁, fun m hm => ?_, fun hb => ⟨fun m hm => (h₁ m hm).2.1, fun m hm => ?_, fun m hm => ?_⟩, fun hb m hm => h₃ m hm (by omega)⟩
  · obtain ⟨-, g2, g3⟩ := h₁ m hm
    obtain ⟨e1, e2, e3, -⟩ := h₂ m hm
    refine ⟨⟨e1, ?_⟩, e3 g2, fun hv => by_contra fun hj => hv (h₃ m hm hj).2⟩
    have := e2.trans (max_le_add_of_nonneg (by positivity) (by positivity))
    rw [abs_of_nonneg g2] at this
    change |value bf16 (h m)| ≤ 2 ^ 16
    linarith [abs_sub_abs_le_abs_sub (value bf16 (h m)) v[p m], abs_of_nonneg g2]
  · split
    · rename_i hj; exact (on m hm hj).2.2.2
    · rename_i hj; exact h₃ m hm hj
  · obtain ⟨-, e2, -, -⟩ := h₂ m hm
    have := e2.trans (max_le_add_of_nonneg (by positivity) (by positivity))
    rw [abs_of_nonneg (h₁ m hm).2.1] at this
    linarith

/-- **One block**, on what the row held, `l` and `o`, scaled by `a`. -/
theorem After.block {Z : Prop} (S : Setting s n B t Y κ M) (hz : z + 1 ≤ 8192) (hb : b + 128 ≤ 128 * B) (hx : Block s n t κ b x) (hp : Peak s n t κ b x top c) (hw : ∀ m < 128, Weighs s c (x m) (p m) (h m))
    (hprev : Steps n t (fun i => value bf16 (Y i)) κ M z (b + 128) r l o) (hmove : b < n → Move (v[s] * v[top] - r) a) (hal : 0 ≤ a * l) (hzero : n ≤ b → (a * l = 0 ∧ v[C] = 0) ∧ Z)
    {q : Option Nat} (hs : Summed q p w) (hq : (q = none → a * l = 0) ∧ ∀ y, q = some y → SumEstimate Z 1 1 (a * l) y) (hZ : Z ∨ ∃ m < 128, b + m < n ∧ top = x m)
    (hC : (f32.ex false C).fin = true ∧ |v[C]| ≤ 2 ^ 125 ∧ |v[C] - a * o| ≤ |a * o| / 2 ^ 24 + 1 / 2 ^ 150 + 1 / 2 ^ 90 * M)
    (ho : Eight h (fun m => Y (b + m)) C o') : After s n t Y κ M (z + 1) b top w o' := by
  obtain ⟨h1, h2, h3, h4⟩ := weights S hx hp hw
  obtain ⟨e1, e2, e4⟩ := hs.error hq fun m hm => ⟨(h1 m hm).1, (h1 m hm).2.1, (h1 m hm).2.2.trans (by norm_num)⟩
  obtain ⟨g1, g2, g3⟩ := weights_error ho S.column.1 (fun i hi => (h2 i hi).1) (fun i hi => S.operand _ (by omega)) ⟨hC.1, hC.2.1⟩ (fun i hi => (h2 i hi).2.1)
    fun i hi hv => S.bound _ ((h2 i hi).2.2 hv)
  refine ⟨e1, g1, fun hb' => ?_, fun hb' => ?_⟩
  · obtain ⟨f1, f2, -, -⟩ := hp.kept hb'
    refine ⟨f1, f2, .step hprev (hmove hb') (h3 hb') ?_ e4 hC.2.2 g2 g3⟩
    rcases hZ with hZ | ⟨m, hm, hj, rfl⟩
    · exact (e2 hZ).1
    -- the block holds its maximum, whose weight is near 1
    · have hP := (h3 hb').columns m hm
      rw [ite_eq_left hj] at hP
      obtain ⟨y, -, y2, y3⟩ := hP
      have y4 := hx.2 m hm hj
      have hκ := S.size
      have y5 : (1 : ℝ) / 2 ≤ 2 ^ y := by
        rw [show (1 : ℝ) / 2 = 2 ^ (-1 : ℝ) by rw [Real.rpow_neg_one]; norm_num]
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        rw [abs_le] at y2 y4; linarith [y2.1, y4.2]
      have y6 := Finset.single_le_sum (f := fun m => v[p m]) (fun m hm => (h1 m (Finset.mem_range.1 hm)).2.1) (Finset.mem_range.2 hm)
      have al : 0 ≤ a * l := hal
      linarith [(abs_le.1 y3).1, (abs_le.1 e4).1]
  · have z1 : (∑ m ∈ range 128, v[p m]) = 0 := Finset.sum_eq_zero fun m hm => (h4 hb' m (Finset.mem_range.1 hm)).1
    have z2 : (∑ m ∈ range 128, value bf16 (h m) * |value bf16 (Y (b + m))|) = 0 := Finset.sum_eq_zero fun m hm => by rw [(h4 hb' m (Finset.mem_range.1 hm)).2, zero_mul]
    refine ⟨(hp.bare hb').1, (e2 (hzero hb').2).2 (by rw [z1, (hzero hb').1.1, zero_add]), abs_nonpos_iff.1 (g2.trans ?_)⟩
    rw [(hzero hb').1.2, abs_zero, zero_add]; exact z2.le

/-- **The first block.** -/
theorem After.first (S : Setting s n B t Y κ M) (hB : 0 < B) (hx : Block s n t κ (128 * (B - 1)) x) (h1 : Opens s x top c) (hw : ∀ m < 128, Weighs s c (x m) (p m) (h m))
    (hs : Summed none p w) (ho : Eight h (fun m => Y (128 * (B - 1) + m)) 0 o') : After s n t Y κ M 1 (128 * (B - 1)) top w o' := by
  obtain ⟨g1, g2⟩ := h1.first S.pos hx.1
  have hc := S.cover
  refine .block (z := 0) (r := v[s] * v[top]) (l := 0) (o := 0) (a := 1) (C := 0) S (by omega) (by omega) hx ⟨fun hb => ?_, fun hb => g2 fun m _ => by omega⟩ hw (.empty (by omega) _) (fun _ => .inl ⟨sub_self _, rfl⟩)
    (mul_zero _).ge (fun _ => ⟨⟨mul_zero _, value_zero⟩, trivial⟩) hs ⟨fun _ => mul_zero _, nofun⟩ (.inl trivial) ⟨rfl, by rw [value_zero, abs_zero]; positivity, by have := S.nonneg; rw [value_zero, mul_zero, sub_self, abs_zero]; positivity⟩ ho
  obtain ⟨e1, ⟨m, hm, hj, rfl⟩, e3, e4⟩ := g1 ⟨0, by decide, hb⟩
  exact ⟨e1, ⟨_, hj, hx.2 m hm hj⟩, e3, e4⟩

/-- **A later block.** -/
theorem After.next {old sum out d y : Nat} (S : Setting s n B t Y κ M) (hz : z + 1 ≤ 8192) (hz' : 0 < z) (hb : b + 128 ≤ 128 * B) (prev : After s n t Y κ M z (b + 128) old sum out) (hx : Block s n t κ b x)
    (h1 : Moves s x old top d c) (hw : ∀ m < 128, Weighs s c (x m) (p m) (h m)) (hy : G .mul [sum, d] y) (hs : Summed (some y) p w) (hC : Rescaled d out C)
    (ho : Eight h (fun m => Y (b + m)) C o') : After s n t Y κ M (z + 1) b top w o' := by
  rcases lt_or_ge (b + 128) n with hn | hn
  · obtain ⟨f1, ⟨i, hi, f2⟩, f3⟩ := prev.kept hn
    obtain ⟨g1, g2, g3, g4, g7, g5, g6⟩ := h1.next S.pos S.size.2 hx.1 f1
    have b4 := f3.out_le (by omega) S.size.1 S.size.2 S.column.1 S.bound
    have hM := S.nonneg
    obtain ⟨b1, b2, b3⟩ := f3.bounds (by omega) S.size.1 S.size.2 (by linarith [S.column.1, show (0 : ℝ) < 1 / 2 ^ 104 by positivity]) S.column.2 S.bound
    have a0 := g4.nonneg
    have a1 := g4.le
    have a2 : |v[d]| ≤ 1 := by
      rcases g7 with g | ⟨g, -⟩
      · rw [abs_of_nonneg g]; exact (le_max_left ..).trans a1
      · rw [abs_le]; exact ⟨le_trans (by norm_num) g, (le_max_left ..).trans a1⟩
    have ho1 : |v[out] * v[d]| ≤ 2 ^ 45 := by rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) a2).trans b3
    have hs1 : |v[sum] * v[d]| ≤ 2 ^ 29 := by rw [abs_mul, abs_of_nonneg b1]; exact (mul_le_of_le_one_right b1 a2).trans b2
    refine .block (Z := 0 ≤ v[d]) (l := v[sum]) (o := v[out]) (a := max v[d] 0) S hz hb hx ⟨fun _ => ⟨g1, ?_, g5, g6⟩, fun h => by omega⟩ hw f3 (fun _ => g4) (mul_nonneg a0 b1) (fun h => by omega) hs ⟨nofun, fun _ e => ?_⟩ (g7.imp_right And.right) ?_ ho
    · rcases g2 with rfl | ⟨m, hm, hj, rfl⟩
      · exact ⟨i, hi, f2⟩
      · exact ⟨_, hj, hx.2 m hm hj⟩
    · cases e
      obtain ⟨k1, k2, k3⟩ := Float.f32_mul hy prev.finSum g3 (hs1.trans (by norm_num))
      change |v[y] - v[sum] * v[d]| ≤ max (|v[sum] * v[d]| / 2 ^ 24) (1 / 2 ^ 150) at k2
      have k4 := k2.trans (max_le_add_of_nonneg (by positivity) (by positivity))
      rcases le_or_gt 0 v[d] with g | g
      · have g' := mul_nonneg b1 g
        rw [max_eq_left g, mul_comm]
        rw [abs_of_nonneg g'] at k4 hs1
        exact ⟨g', by push_cast; linarith, k1, fun _ => ⟨k3 g', fun e => Float.f32_nearest_zero k1 k2 e⟩, k4.trans (by push_cast; linarith)⟩
      · rw [max_eq_right g.le, zero_mul]
        refine ⟨le_rfl, by positivity, k1, fun h => absurd h (not_le.2 g), ?_⟩
        obtain ⟨g8, -⟩ := g7.resolve_left (not_le.2 g)
        have : |v[sum] * v[d]| ≤ 2 ^ 29 * (1 / 2 ^ 125) := by rw [abs_mul, abs_of_nonneg b1, abs_of_neg g]; exact mul_le_mul b2 (by linarith) (by linarith) (by positivity)
        rw [sub_zero]; push_cast; linarith [abs_sub_abs_le_abs_sub v[y] (v[sum] * v[d])]
    · rcases hC with hC | ⟨rfl, hC⟩
      · obtain ⟨k1, k2, -⟩ := Float.f32_mul hC prev.finOut g3 (ho1.trans (by norm_num))
        change |v[C] - v[out] * v[d]| ≤ max (|v[out] * v[d]| / 2 ^ 24) (1 / 2 ^ 150) at k2
        have k3 := k2.trans (max_le_add_of_nonneg (by positivity) (by positivity))
        have k4 := abs_sub_abs_le_abs_sub v[C] (v[out] * v[d])
        rcases le_or_gt 0 v[d] with g | g
        · rw [max_eq_left g, mul_comm]
          exact ⟨k1, by linarith, by linarith⟩
        · rw [max_eq_right g.le, zero_mul, sub_zero, abs_zero]
          obtain ⟨g8, -⟩ := g7.resolve_left (not_le.2 g)
          have : |v[out] * v[d]| ≤ 2 ^ 30 * M * (1 / 2 ^ 125) := by rw [abs_mul, abs_of_neg g]; exact mul_le_mul b4 (by linarith) (by linarith) (by positivity)
          exact ⟨k1, by linarith, by linarith⟩
      · have : v[d] = 1 := le_antisymm ((le_max_left ..).trans a1) (not_lt.1 fun e => by rw [(below1_iff g3).2 e] at hC; cases hC)
        rw [this, max_eq_left zero_le_one, one_mul, sub_self, abs_zero]
        exact ⟨prev.finOut, b3.trans (by norm_num), by positivity⟩
  · obtain ⟨rfl, f1, f2⟩ := prev.bare hn
    obtain ⟨rfl, g1, g2⟩ := h1.first S.pos hx.1
    have hC0 : (f32.ex false C).fin = true ∧ v[C] = 0 := by
      rcases hC with hC | ⟨rfl, -⟩
      · obtain ⟨k1, k2, -⟩ := Float.f32_mul hC prev.finOut rfl (by change |v[out] * v[0]| ≤ _; rw [value_zero, mul_zero, abs_zero]; positivity)
        exact ⟨k1, Float.f32_nearest_zero k1 k2 (by change v[out] * v[0] = 0; rw [value_zero, mul_zero])⟩
      · exact ⟨prev.finOut, f2⟩
    refine .block (r := v[s] * v[top]) (l := 0) (o := 0) (a := 1) S hz hb hx ⟨fun hb => ?_, fun hb => g2 fun m _ => by omega⟩ hw (.empty hn _) (fun _ => .inl ⟨sub_self _, rfl⟩) (mul_zero _).ge (fun _ => ⟨⟨mul_zero _, hC0.2⟩, trivial⟩) hs ?_ (.inl trivial)
      ⟨hC0.1, by rw [hC0.2, abs_zero]; positivity, by have := S.nonneg; rw [hC0.2, mul_zero, sub_self, abs_zero]; positivity⟩ ho
    · obtain ⟨e1, ⟨m, hm, hj, rfl⟩, e3, e4⟩ := g1 ⟨0, by decide, hb⟩
      exact ⟨e1, ⟨_, hj, hx.2 m hm hj⟩, e3, e4⟩
    · refine ⟨nofun, fun _ e => ?_⟩
      cases e
      have hz0 : v[sum] * v[0] = 0 := by rw [value_zero, mul_zero]
      obtain ⟨k1, k2, -⟩ := Float.f32_mul hy prev.finSum rfl (show |v[sum] * v[0]| ≤ 2 ^ 120 by rw [hz0, abs_zero]; positivity)
      have k3 : v[y] = 0 := Float.f32_nearest_zero k1 k2 hz0
      rw [mul_zero, ← k3]
      exact .input k1 k3.ge (k3.le.trans (by positivity)) le_rfl

/-- **All blocks of a row.** -/
theorem RowTale.Row.after {T : RowTale} {X y : Nat → Nat → Nat} (h : T.Row s B X y) (S : Setting s n B t Y κ M) (hB : 0 < B) (hX : ∀ j < B, Block s n t κ (128 * (B - 1 - j)) (X j))
    (hy : ∀ j < B, ∀ m < 128, y j m = Y (128 * (B - 1 - j) + m)) : ∀ j < B, After s n t Y κ M (j + 1) (128 * (B - 1 - j)) (T.top j) (T.sum j) (T.out j) := by
  have col (j : Nat) (hj : j < B) {C w : Nat} (h : Eight (T.half j) (y j) C w) : Eight (T.half j) (fun m => Y (128 * (B - 1 - j) + m)) C w := by
    obtain ⟨r, h1, h2, h3⟩ := h
    refine ⟨r, h1, h2, fun i hi => ?_⟩
    have := h3 i hi
    unfold Dots at this ⊢
    have e : ((List.range 16).map fun e => y j (16 * i + e)) = (List.range 16).map fun e => Y (128 * (B - 1 - j) + (16 * i + e)) := List.map_congr_left fun e he => hy j hj _ (by have := List.mem_range.1 he; omega)
    simpa only [e] using this
  have := S.cover
  intro j
  induction j with
  | zero => exact fun hj => .first S hB (hX 0 hj) h.first (h.weigh 0 hj) h.sum0 (col 0 hj h.out0)
  | succ j ih =>
    intro hj
    obtain ⟨y1, h1, h2⟩ := h.sums j hj
    obtain ⟨C, h3, h4⟩ := h.outs j hj
    have e : 128 * (B - 1 - (j + 1)) + 128 = 128 * (B - 1 - j) := by omega
    exact .next S (by omega) (by omega) (by omega) (by rw [e]; exact ih (by omega)) (hX _ hj) (h.next j hj) (h.weigh _ hj) h1 h2 h3 (col _ hj h4)
end Lachesis.FA4Causal
