import Proofs.FourBitCache.Grid
import FloatLib.Floats.Formats.BinaryInterchange.Model.Fields.Proof

namespace Dither
open Lachesis.Float
open FloatLib.Floats.Formats.BinaryInterchange

/-- A deliberately loose range suffices. Even 2^129 divided by 7.5 fits BF16. -/
private lemma magnitude (w : BF16) : |number w| ≤ 2 ^ 129 := by
  let v := bf16.model w.val.val
  have he : v.expField < 256 := by
    rw [Model.expField_eq_internal_apply, Model.Internal.expField]
    change (_ &&& (2^8-1)) < 2^8
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  have hf : v.fracField < 128 := by
    rw [Model.fracField_eq_internal_apply, Model.Internal.fracField]
    change (_ &&& (2^7-1)) < 2^7
    rw [Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  let a : ℤ := (if v.expField = 0 then 0 else 128) + v.fracField
  let e : ℤ := ↑(max v.expField 1) - 127 - 7
  have ha : a.natAbs ≤ 256 := by unfold a; split <;> omega
  have hx : (2:ℝ)^e ≤ 2^(121:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by unfold e; omega)
  have h : |number w| = (a.natAbs : ℝ) * 2 ^ e := by
    have hn : (v.isNaN || v.isInfinite) = false := by
      by_contra! hh
      have hm := w.property
      simp [Fmt.ex, Fmt.decode, ← show v = bf16.model w.val.val from rfl, hh, Ex.fin] at hm
      cases hh₁ : v.isNaN <;> simp [hh₁] at hm
    unfold number
    rw [Fmt.ex, Fmt.decode]
    simp only [← show v = bf16.model w.val.val from rfl, hn, beq_iff_eq, Bool.false_and, Bool.false_eq_true, ↓reduceIte]
    change |((Ex.num v.signBit (if v.signBit then -a else a).natAbs 1 e).toRat : ℝ)| = _
    cases v.signBit <;> simp [Ex.toRat, abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 2^e by positivity)]
  rw [h]
  calc
    _ ≤ (256:ℝ) * 2^(121:ℤ) := by gcongr; exact_mod_cast ha
    _ = _ := by norm_num

set_option maxRecDepth 2048 in
lemma step_least (x : Input) : IsLeast (possibleSteps x) (step x) := by
  classical
  have fin : (possibleSteps x).Finite :=
    (Set.finite_range number).subset fun _ h => h.1
  have ne : (possibleSteps x).Nonempty := by
    refine ⟨2^127, ⟨⟨0x7f00, by decide⟩, ?_⟩, ?_⟩
    · unfold number
      change ((bf16.ex false 0x7f00).toRat : ℝ) = _
      rw [show bf16.ex false 0x7f00 = .num false 128 1 120 by rfl]
      norm_num [Ex.toRat]
    · have h := Finset.sup'_le (s := Finset.univ) Finset.univ_nonempty
        (fun j => |number (x j)|) (a := (2:ℝ)^129) (fun j _ => magnitude (x j))
      split
      · positivity
      · exact max_le (by norm_num) (by linarith)
  have hn : fin.toFinset.Nonempty := by simpa using ne
  have hl : IsLeast (possibleSteps x) (fin.toFinset.min' hn) :=
    ⟨by simpa using fin.toFinset.min'_mem hn, fun _ h => Finset.min'_le _ _ (by simpa using h)⟩
  rwa [step, hl.csInf_eq]

private lemma near (z : ℝ) : |(nearestEven z : ℝ) - z| ≤ 1/2 := by
  have := Int.floor_le z
  have := Int.lt_floor_add_one z
  simp only [nearestEven]
  split <;> push_cast <;> rw [abs_le] <;> constructor <;> grind

lemma phase_bounds (x : Input) (j : Coord) :
    (-1920 ≤ phase x j ∧ phase x j ≤ 1920) ∧
    |snap x j - number (x j)| ≤ step x / 512 := by
  let P := Finset.univ.sup' Finset.univ_nonempty fun i => |number (x i)|
  have h : |number (x j)| ≤ P := Finset.le_sup' (fun i => |number (x i)|) (Finset.mem_univ _)
  have h1 : (if P = 0 then 0 else max (1 / 2 ^ 116) (2 * P / 15)) ≤ step x :=
    (step_least x).1.2
  have h2 : 2 * |number (x j)| ≤ 15 * step x := by
    split at h1
    · linarith
    · linarith [(le_max_right _ _).trans h1]
  change _ ∧ |step x * (phase x j : ℝ) / 256 - number (x j)| ≤ _
  by_cases hs : step x = 0
  · have hz : number (x j) = 0 := abs_nonpos_iff.mp (by linarith)
    simp [phase, hs, hz]
  have hp : 0 < step x := lt_of_le_of_ne (by linarith [abs_nonneg (number (x j))]) (Ne.symm hs)
  have hn : |(phase x j : ℝ) - 256 * number (x j) / step x| ≤ 1/2 := by
    rw [phase, ite_eq_right hs]; apply near
  have hh := (abs_le.mp hn)
  have hl := le_abs_self (number (x j))
  have hr := neg_le_abs (number (x j))
  field_simp at hh
  constructor
  · have l : (-1921:ℝ) < (phase x j : ℝ) := by
      apply lt_of_mul_lt_mul_right _ hp.le; linarith
    have u : (phase x j : ℝ) < 1921 := by
      apply lt_of_mul_lt_mul_right _ hp.le; linarith
    norm_cast at l u
    omega
  · rw [abs_le]
    constructor <;> linarith

end Dither
