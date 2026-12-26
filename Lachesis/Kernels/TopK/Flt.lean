import Kernels.TopK.Keys
import Kernels.TopK.M3

/-! # The order of scores, and a ballot's count -/

namespace Lachesis.TopK
open Front Lachesis.Float FloatLib.Floats.Formats.BinaryInterchange

/-- An exact value on the line. -/
noncomputable def line_ : Ex → WithBot (WithTop ℚ)
  | .num s n _ q => (((if s then -1 else 1 : ℚ) * n * 2 ^ q : ℚ) : WithTop ℚ)
  | .inf s => if s then ⊥ else (⊤ : WithTop ℚ)
  | .nan _ => ⊥

/-- A binary number whose denominator is 1, or an infinity. -/
def Plain1 : Ex → Prop | .num _ _ d _ => d = 1 | .inf _ => True | .nan _ => False

theorem over_val (s : Bool) (n : Nat) (q e : Int) (h : e ≤ q) : ((if s then -1 else 1 : ℚ) * n * 2 ^ q : ℚ) = (Ex.over s n 1 (q - e) : ℚ) * 2 ^ e := by
  have h1 : (2 : ℚ) ^ q = 2 ^ (q - e).toNat * 2 ^ e := by
    rw [← zpow_natCast, ← zpow_add₀ (by norm_num), Int.toNat_of_nonneg (by omega)]; congr 1; omega
  unfold Ex.over
  rw [h1]
  cases s <;> push_cast <;> ring

theorem cmp_line {x y : Ex} (hx : Plain1 x) (hy : Plain1 y) : x.cmp y = some (compare (line_ x) (line_ y)) := by
  have lt {a b : WithBot (WithTop ℚ)} (h : a < b) : some Ordering.lt = some (compare a b) := by rw [compare_lt_iff_lt.2 h]
  have gt {a b : WithBot (WithTop ℚ)} (h : b < a) : some Ordering.gt = some (compare a b) := by rw [compare_gt_iff_gt.2 h]
  have eq {a b : WithBot (WithTop ℚ)} (h : a = b) : some Ordering.eq = some (compare a b) := by rw [compare_eq_iff_eq.2 h]
  have bt : (⊥ : WithBot (WithTop ℚ)) < ((⊤ : WithTop ℚ) : WithBot (WithTop ℚ)) := WithBot.bot_lt_coe _
  have bn (r : ℚ) : (⊥ : WithBot (WithTop ℚ)) < ((r : WithTop ℚ) : WithBot (WithTop ℚ)) := WithBot.bot_lt_coe _
  have nt (r : ℚ) : ((r : WithTop ℚ) : WithBot (WithTop ℚ)) < ((⊤ : WithTop ℚ) : WithBot (WithTop ℚ)) := WithBot.coe_lt_coe.2 (WithTop.coe_lt_top _)
  cases x with
  | nan => exact hx.elim
  | inf s =>
    cases y with
    | nan => exact hy.elim
    | inf t =>
      cases s <;> cases t
      · exact eq rfl
      · exact gt bt
      · exact lt bt
      · exact eq rfl
    | num t n d q =>
      cases s
      · exact gt (nt _)
      · exact lt (bn _)
  | num s n d q =>
    cases y with
    | nan => exact hy.elim
    | inf t =>
      cases t
      · exact lt (nt _)
      · exact gt (bn _)
    | num t n' d' q' =>
      obtain rfl : d = 1 := hx
      obtain rfl : d' = 1 := hy
      have hp : (0 : ℚ) < 2 ^ min q q' := zpow_pos (by norm_num) _
      change some (compare (Ex.over s n 1 (q - min q q')) (Ex.over t n' 1 (q' - min q q'))) = some (compare (((_ : ℚ) : WithTop ℚ) : WithBot (WithTop ℚ)) ((_ : ℚ) : WithTop ℚ))
      rw [over_val s n q (min q q') (by omega), over_val t n' q' (min q q') (by omega)]
      generalize Ex.over s n 1 (q - min q q') = A
      generalize Ex.over t n' 1 (q' - min q q') = B
      rcases lt_trichotomy A B with h | h | h
      · rw [compare_lt_iff_lt.2 h]
        exact lt (WithBot.coe_lt_coe.2 (WithTop.coe_lt_coe.2 (mul_lt_mul_of_pos_right (by exact_mod_cast h) hp)))
      · subst h; rw [compare_eq_iff_eq.2 rfl]; exact eq rfl
      · rw [compare_gt_iff_gt.2 h]
        exact gt (WithBot.coe_lt_coe.2 (WithTop.coe_lt_coe.2 (mul_lt_mul_of_pos_right (by exact_mod_cast h) hp)))

/-- The place of a score's bits on the line. -/
noncomputable def pl (n : Nat) : WithBot (WithTop ℚ) := line_ (f32.ex false n)
/-- Bits that are no NaN. -/
def Num (n : Nat) : Prop := n < 2 ^ 32 ∧ n % 2 ^ 31 ≤ 255 * 2 ^ 23

theorem ex_plain {n : Nat} (h : Num n) : Plain1 (f32.ex false n) := by
  unfold Fmt.ex
  simp only [not_nan h.1 h.2, Bool.false_eq_true, ↓reduceIte]
  cases f32.decode n <;> trivial

abbrev gtF (x y : Nat) : Nat := AluOp.apply (.fsetp { lt := false, eq := false, gt := true, un := false } Float.f32 false 1) [x, y]
abbrev neF (x y : Nat) : Nat := AluOp.apply (.fsetp { lt := true, eq := false, gt := true, un := true } Float.f32 false 1) [x, y]

theorem fset (r : Rel) (x y : Nat) : AluOp.apply (.fsetp r Float.f32 false 1) [x, y] = if r.holds ((f32.ex false x).cmp (f32.ex false y)) then 1 else 0 := rfl

noncomputable instance : DecidableLT (WithBot (WithTop ℚ)) := inferInstance
theorem gtF_eq {x y : Nat} (hx : Num x) (hy : Num y) : gtF x y = ind (pl y < pl x) := by
  unfold gtF; rw [fset, cmp_line (ex_plain hx) (ex_plain hy)]
  unfold ind
  change (if Rel.holds _ (some (compare (pl x) (pl y))) = true then 1 else 0) = _
  rcases lt_trichotomy (pl x) (pl y) with h | h | h
  · rw [compare_lt_iff_lt.2 h, ite_eq_right (by simp [Rel.holds]), ite_eq_right (not_lt.2 h.le)]
  · rw [compare_eq_iff_eq.2 h, ite_eq_right (by simp [Rel.holds]), ite_eq_right (by rw [h]; exact lt_irrefl _)]
  · rw [compare_gt_iff_gt.2 h, ite_eq_left (by rfl), ite_eq_left h]
theorem neF_eq {x y : Nat} (hx : Num x) (hy : Num y) : neF x y = ind (¬pl x = pl y) := by
  unfold neF; rw [fset, cmp_line (ex_plain hx) (ex_plain hy)]
  unfold ind
  change (if Rel.holds _ (some (compare (pl x) (pl y))) = true then 1 else 0) = _
  rcases lt_trichotomy (pl x) (pl y) with h | h | h
  · rw [compare_lt_iff_lt.2 h, ite_eq_left (by rfl), ite_eq_left h.ne]
  · rw [compare_eq_iff_eq.2 h, ite_eq_right (by simp [Rel.holds]), ite_eq_right (not_not.2 h)]
  · rw [compare_gt_iff_gt.2 h, ite_eq_left (by rfl), ite_eq_left h.ne']

/-- Tie `(x, i)` comes before tie `(y, j)`: a larger score, or the same score earlier in the row. -/
def Bef (x i y j : Nat) : Prop := pl y < pl x ∨ pl x = pl y ∧ i < j
theorem Bef.trans {x i y j z l : Nat} (h1 : Bef x i y j) (h2 : Bef y j z l) : Bef x i z l := by
  rcases h1 with h1 | ⟨h1, h1'⟩ <;> rcases h2 with h2 | ⟨h2, h2'⟩
  · exact .inl (h2.trans h1)
  · exact .inl (h2 ▸ h1)
  · exact .inl (h1 ▸ h2)
  · exact .inr ⟨h1.trans h2, h1'.trans h2'⟩
theorem Bef.irrefl {x i : Nat} : ¬Bef x i x i := fun h => h.elim (lt_irrefl _) fun h => lt_irrefl _ h.2
theorem Bef.total {x i y j : Nat} (h : i ≠ j) : Bef x i y j ∨ Bef y j x i := by
  rcases lt_trichotomy (pl x) (pl y) with h1 | h1 | h1
  · exact .inr (.inl h1)
  · rcases Nat.lt_or_gt_of_ne h with h2 | h2
    · exact .inl (.inr ⟨h1, h2⟩)
    · exact .inr (.inr ⟨h1.symm, h2⟩)
  · exact .inl (.inl h1)

/-! ## Below the last bin there is no NaN -/

/-! ## A ballot -/

/-- The word whose bits are those `k < n` of which `p` holds. -/
def bset (p : Nat → Bool) (n : Nat) : Nat := ((List.range n).filter p).foldl (fun a k => a + 2 ^ k) 0
theorem bset_succ (p : Nat → Bool) (n : Nat) : bset p (n + 1) = bset p n + if p n then 2 ^ n else 0 := by
  unfold bset
  rw [List.range_succ, List.filter_append, List.foldl_append]
  by_cases h : p n <;> simp [h]
theorem bset_spec (p : Nat → Bool) : ∀ n, bset p n < 2 ^ n ∧ ∀ i, (bset p n).testBit i = (decide (i < n) && p i)
  | 0 => ⟨by simp [bset], fun i => by simp [bset]⟩
  | n + 1 => by
    obtain ⟨h1, h2⟩ := bset_spec p n
    rw [bset_succ]
    by_cases h : p n
    · rw [ite_eq_left h]
      refine ⟨by rw [Nat.pow_succ]; omega, fun i => ?_⟩
      rw [Nat.add_comm]
      by_cases hi : i = n
      · subst hi; rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow h1]; simp [h]
      · rcases Nat.lt_or_gt_of_ne hi with h3 | h3
        · rw [Nat.testBit_two_pow_add_gt h3, h2]; simp [h3, show i < n + 1 by omega]
        · rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le (show 2 ^ n + bset p n < 2 ^ (n + 1) by rw [Nat.pow_succ]; omega) (Nat.pow_le_pow_right (by decide) h3))]
          simp [show ¬i < n + 1 by omega]
    · rw [ite_eq_right h, Nat.add_zero]
      refine ⟨h1.trans (Nat.pow_lt_pow_right (by decide) (by omega)), fun i => ?_⟩
      rw [h2]
      by_cases hi : i = n
      · subst hi; simp [h]
      · congr 1; simp; omega

theorem ballot_count {s w : Nat} {arg : Nat → Nat} : ∃ x, voteF .ballot (offers s w arg) = some x ∧ x < 2 ^ 32 ∧ AluOp.apply (.popc 32) [x] = ((List.range 32).filter fun q => arg (32 * w + q) ≠ 0).length := by
  refine ⟨bset (fun q => arg (32 * w + q) != 0) 32, ?_, (bset_spec _ 32).1, ?_⟩
  · unfold voteF voteOf bset offers
    simp only [Option.any_some, Option.some.injEq]
    rw [← List.map_coe_finRange_eq_range, List.filter_map, List.foldl_map]; rfl
  · change ((List.range 32).filter fun i => (bset _ 32).testBit i).length = _
    congr 1
    refine List.filter_congr fun i hi => ?_
    rw [(bset_spec _ 32).2]
    simp only [List.mem_range.1 hi, decide_true, Bool.true_and]
    by_cases h : arg (32 * w + i) = 0 <;> simp [h]
end Lachesis.TopK
