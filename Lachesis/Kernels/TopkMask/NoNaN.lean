import Kernels.TopkMask.Spec
import FloatLib.Floats.Formats.BinaryInterchange.KernelPath.Round

/-! # The numerical reading of a row without NaNs

The keys refine the order of the actual comparisons. In particular the key
of minus zero precedes that of plus zero, while the comparison ties them.
This also covers the subnormals which the comparison flushes to zero. -/

namespace Lachesis.TopkMask
open Front Lachesis.Float FloatLib.Floats.Formats.BinaryInterchange

/-- K800–807 and K963–981. The predicate selects minus infinity on a strict
loss or an unordered comparison. The other selection preserves all bits. -/
theorem mask_ltu (x p : Nat) :
    AluOp.selp.apply [0xff800000, x,
      (AluOp.fsetp ⟨true, false, false, true⟩ f32 true 1).apply [x, p]] = mask x p := by
  suffices ∀ o : Option Ordering,
      (if (if (Float.Rel.mk true false false true).holds o then (1 : Nat) else 0) = 0
        then x else 0xff800000) =
      (match o with | some .gt | some .eq => x | _ => 0xff800000) from
    this ((f32.ex true x).cmp (f32.ex true p))
  intro o
  cases o with
  | none => rfl
  | some o => cases o <;> rfl

private theorem bytes_lt (a : Alloc) (p n : Nat) :
    ((List.range n).map fun j =>
      ((a.init (p - a.base + j)).map Fin.val).getD 0 * 256 ^ j).sum < 256 ^ n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    have h : ((a.init (p - a.base + n)).map Fin.val).getD 0 < 256 := by
      cases a.init (p - a.base + n) with
      | none => decide
      | some b => exact b.isLt
    rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton,
      List.sum_singleton, Nat.pow_succ', Nat.add_comm]
    exact (Nat.add_lt_add_left ih _).trans_le (by
      rw [← Nat.succ_mul]
      exact Nat.mul_le_mul_right _ h)

private theorem word_lt (ℓ : KLaunch) (p : Nat) : ℓ.word p < 2 ^ 32 := by
  have h (q : Option Alloc) :
      (q.map fun a => ((List.range 4).map fun j =>
        ((a.init (p - a.base + j)).map Fin.val).getD 0 * 256 ^ j).sum).getD 0 < 2 ^ 32 := by
    cases q with
    | none => exact Nat.two_pow_pos _
    | some a =>
      rw [Option.map_some, Option.getD_some, show (2 : Nat)^32 = 256^4 by decide +kernel]
      exact bytes_lt a p 4
  exact h (ℓ.allocs.find? fun a => a.base ≤ p ∧ p + 4 ≤ a.base + a.size)

theorem logit_lt (ℓ : KLaunch) (r i : Nat) : logit ℓ r i < 2 ^ 32 :=
  word_lt ℓ (ℓ.arg 0 + offset ℓ r i)

/-! We compare the exact integers in units of 2⁻¹⁵⁰, placing the infinities
at the next exponent after the largest finite one. -/

private def mant (e f : Nat) := if e = 0 then 0 else 2 ^ 23 + f

private def magnitude (e f : Nat) := mant e f * 2 ^ e

private def signed (s : Bool) (m : Nat) : Int := if s then -(m : Int) else m

private def place (x : Nat) : Int :=
  let v := f32.model x
  signed v.signBit (magnitude v.expField v.fracField)

private theorem mag_lt {e f d g : Nat} (hf : f < 2^23) (h : e < d) :
    magnitude e f < magnitude d g := by
  have hd : d ≠ 0 := by omega
  unfold magnitude
  calc
    _ < 2 ^ 24 * 2 ^ e := Nat.mul_lt_mul_of_pos_right (by unfold mant; split <;> omega) (Nat.two_pow_pos _)
    _ = 2 ^ 23 * 2 ^ (e+1) := by rw [Nat.pow_succ 2 23, Nat.pow_succ 2 e, Nat.mul_assoc, Nat.mul_comm 2]
    _ ≤ _ := Nat.mul_le_mul (by simp [mant, hd]) (Nat.pow_le_pow_right (by decide) h)

private theorem mag_le {e f d g : Nat} (hf : f < 2^23) (hg : g < 2^23)
    (h : e * 2^23 + f ≤ d * 2^23 + g) : magnitude e f ≤ magnitude d g := by
  rcases lt_or_ge e d with he | he
  · exact (mag_lt hf he).le
  obtain rfl : e = d := by omega
  exact Nat.mul_le_mul_right _ (by unfold mant; split <;> omega)

/-- Recover the word from FloatLib's three fields. -/
private theorem fields {x : Nat} (hx : x < 2^32) :
    let v := f32.model x
    (if v.signBit then 2^31 else 0) + (v.expField * 2^23 + v.fracField) = x := by
  intro v
  have hv : v.toNatBits = x := by
    change x / 2^0 % 2^32 = x
    simpa only [pow_zero, Nat.div_one] using Nat.mod_eq_of_lt hx
  have h := KernelPath.toNatBits_ofFields f32.toFloatFormat v.signBit _ _
    v.expField_lt_pow2 v.fracField_lt_pow2
  rw [Model.ofFields_signBit_expField_fracField, hv] at h
  exact h.symm

/-- Numerical order can collapse distinct keys, but cannot reverse them. -/
private theorem place_le {x y : Nat} (hx : x < 2^32) (hy : y < 2^32)
    (h : key x ≤ key y) : place x ≤ place y := by
  have hx' := fields hx
  have hy' := fields hy
  have hx₁ : (f32.model x).expField < 2^8 := Model.expField_lt_pow2 _
  have hy₁ : (f32.model y).expField < 2^8 := Model.expField_lt_pow2 _
  have hx₂ : (f32.model x).fracField < 2^23 := Model.fracField_lt_pow2 _
  have hy₂ : (f32.model y).fracField < 2^23 := Model.fracField_lt_pow2 _
  unfold key at h
  dsimp only [place, signed] at hx' hy' ⊢
  split_ifs at hx' hy' ⊢
  · apply neg_le_neg
    exact Int.ofNat_le.mpr (mag_le hy₂ hx₂ (by split_ifs at h <;> omega))
  · omega
  · split_ifs at h <;> omega
  · exact Int.ofNat_le.mpr (mag_le hx₂ hy₂ (by split_ifs at h <;> omega))

private theorem unpack {x : Nat} (hx : (f32.model x).isNaN = false) :
    let v := f32.model x
    if v.expField = 255 then v.fracField = 0 ∧ f32.ex true x = .inf v.signBit
    else f32.ex true x = .num v.signBit (mant v.expField v.fracField) 1
      ((max v.expField 1 : Nat) - (150 : Int)) := by
  intro v
  have hf : v.fracField < 2^23 := Model.fracField_lt_pow2 _
  have hi : v.isInfinite = (v.expField == 255 && v.fracField == 0) := rfl
  split
  next he =>
    have h0 : v.fracField = 0 := by
      change (v.expField == 255 && v.fracField != 0) = false at hx
      simpa [he] using hx
    refine ⟨h0, ?_⟩
    have : v.isInfinite = true := by simp [hi, he, h0]
    dsimp only [v] at *
    simp only [Fmt.ex, Fmt.decode, hx, this, Bool.false_or, ↓reduceIte, Bool.false_eq_true]
  next he =>
    have : v.isInfinite = false := by simp [hi, he]
    dsimp only [v] at *
    simp only [Fmt.ex, Fmt.decode, hx, this, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
      show f32.fracWidth = 23 from rfl, show f32.exponentBias = 127 from rfl,
      Bool.true_and, decide_eq_true_eq, beq_iff_eq, mant, Ex.num.injEq, true_and]
    split_ifs <;> omega

private theorem scale (s : Bool) (e f : Nat) {k : Int} (lo : -150 ≤ k)
    (hi : k ≤ (max e 1 : Nat) - (150 : Int)) :
    Ex.over s (mant e f) 1 ((max e 1 : Nat) - (150 : Int) - k) * (2 ^ (k + 150).toNat : Int)
      = signed s (magnitude e f) := by
  by_cases h : e = 0
  · simp [h, Ex.over, magnitude, signed, mant]
  have add : ((max e 1 : Nat) - (150 : Int) - k).toNat + (k + 150).toNat = e := by omega
  unfold Ex.over magnitude signed
  simp only [Nat.mul_one, Int.natCast_mul, Int.natCast_pow, Nat.cast_ofNat, mul_assoc,
    ← pow_add, add]
  split <;> simp

private theorem cmp_finite (s t : Bool) (e f d g : Nat) :
    (Ex.num s (mant e f) 1 ((max e 1 : Nat) - (150 : Int))).cmp
      (.num t (mant d g) 1 ((max d 1 : Nat) - (150 : Int))) =
    some (compare (signed s (magnitude e f)) (signed t (magnitude d g))) := by
  let k := min ((max e 1 : Nat) - (150 : Int)) ((max d 1 : Nat) - (150 : Int))
  have lo : -150 ≤ k := by unfold k; omega
  rw [← scale s e f lo (min_le_left ..), ← scale t d g lo (min_le_right ..)]
  simp only [Ex.cmp]
  have hp : (0 : Int) < 2 ^ (k + 150).toNat := Int.pow_pos (by decide)
  suffices ∀ a b : Int, compare a b = compare (a * 2 ^ (k + 150).toNat) (b * 2 ^ (k + 150).toNat) from
    congrArg some (this _ _)
  intro a b
  rcases lt_trichotomy a b with h | h | h
  · rw [compare_lt_iff_lt.2 h, compare_lt_iff_lt.2 (mul_lt_mul_of_pos_right h hp)]
  · simp [h]
  · rw [compare_gt_iff_gt.2 h, compare_gt_iff_gt.2 (mul_lt_mul_of_pos_right h hp)]

/-- Includes the infinities, with the two signs of a flushed zero equal. -/
private theorem cmp_place {x y : Nat} (hx : (f32.model x).isNaN = false)
    (hy : (f32.model y).isNaN = false) :
    (f32.ex true x).cmp (f32.ex true y) = some (compare (place x) (place y)) := by
  have ux := unpack hx
  have uy := unpack hy
  have hx₁ : (f32.model x).expField < 2^8 := Model.expField_lt_pow2 _
  have hy₁ : (f32.model y).expField < 2^8 := Model.expField_lt_pow2 _
  have hx₂ : (f32.model x).fracField < 2^23 := Model.fracField_lt_pow2 _
  have hy₂ : (f32.model y).fracField < 2^23 := Model.fracField_lt_pow2 _
  dsimp only [place] at ux uy ⊢
  split at ux <;> split at uy
  next ex ey =>
    rw [ux.2, uy.2, ex, ey, ux.1, uy.1]
    cases (f32.model x).signBit <;> cases (f32.model y).signBit <;> decide +kernel
  next ex ey =>
    have hm := mag_lt (g := 0) hy₂ (show (f32.model y).expField < 255 by omega)
    rw [ux.2, uy, ex, ux.1]
    cases (f32.model x).signBit <;> simp only [Ex.cmp, signed, Bool.false_eq_true, ↓reduceIte]
    · exact congrArg some (compare_gt_iff_gt.2 (by split <;> omega)).symm
    · exact congrArg some (compare_lt_iff_lt.2 (by split <;> omega)).symm
  next ex ey =>
    have hm := mag_lt (g := 0) hx₂ (show (f32.model x).expField < 255 by omega)
    rw [ux, uy.2, ey, uy.1]
    cases (f32.model y).signBit <;> simp only [Ex.cmp, signed, Bool.false_eq_true, ↓reduceIte]
    · exact congrArg some (compare_lt_iff_lt.2 (by split <;> omega)).symm
    · exact congrArg some (compare_gt_iff_gt.2 (by split <;> omega)).symm
  · rw [ux, uy, cmp_finite]

/-- Below the pivot, all k keys at or above it give strictly greater
numbers. At or above it, a strictly greater number must have a key
strictly above the pivot. Both counts include repeated logits. -/
private theorem threshold {x : Nat → Nat} {n p k i : Nat} (hk : Kth n x k p)
    (hb : ∀ a, x a < 2^32) (hn : ∀ a < n, (f32.model (x a)).isNaN = false) (hi : i < n) :
    mask (x i) p = if ((List.range n).filter fun a =>
      (f32.ex true (x a)).cmp (f32.ex true (x i)) == some .gt).length < k
        then x i else 0xff800000 := by
  obtain ⟨⟨j, hj, rfl⟩, hlt, hle⟩ := hk
  unfold mask
  rw [cmp_place (hn i hi) (hn j hj)]
  rw [← List.countP_eq_length_filter] at hle hlt ⊢
  let above := fun a => (f32.ex true (x a)).cmp (f32.ex true (x i)) == some .gt
  have gt (a : Nat) (ha : a ∈ List.range n) : above a ↔ place (x i) < place (x a) := by
    unfold above
    rw [cmp_place (hn a (List.mem_range.1 ha)) (hn i hi), beq_iff_eq, Option.some.injEq,
      compare_gt_iff_gt]
  rcases lt_or_ge (place (x i)) (place (x j)) with h | h
  · have hge : k ≤ (List.range n).countP above := by
      refine hle.trans (List.countP_mono_left fun a ha hs => (gt a ha).2 ?_)
      exact h.trans_le (place_le (hb j) (hb a) (of_decide_eq_true hs))
    rw [compare_lt_iff_lt.2 h, ite_eq_right hge.not_gt]
  · have hlo : (List.range n).countP above < k := by
      refine lt_of_le_of_lt (List.countP_mono_left fun a ha hs => decide_eq_true ?_) hlt
      exact lt_of_not_ge fun h' => ((gt a ha).1 hs).not_ge ((place_le (hb a) (hb j) h').trans h)
    rw [ite_eq_left hlo]
    rcases h.eq_or_lt with h | h
    · rw [compare_eq_iff_eq.2 h.symm]
    · rw [compare_gt_iff_gt.2 h]

variable {Th Cta Clu E : Type} [Inhabited Cta] {host : HostProgram Clu (Option Nat × Loc)}
  {X : Exec (ids Th Cta Clu (Option Nat × Loc) host) E}

/-- A row without NaNs keeps precisely the entries with fewer than k
strictly greater entries, in FP32 order with flush to zero. -/
theorem Row.noNaN_of_row {j : Nat} {ℓ : KLaunch} {r : Nat} (h : Row X j ℓ r) :
    Row.noNaN X j ℓ r := by
  simp only [Row] at h
  simp only [Row.noNaN]
  intro hn i hi
  split at h
  next he =>
    rw [he]
    rw [ite_eq_left]
    · exact h i hi
    apply lt_of_le_of_ne ((List.length_filter_le ..).trans_eq List.length_range)
    intro eq
    have eq := eq.trans List.length_range.symm
    have := List.length_filter_eq_length_iff.1 eq i (List.mem_range.2 hi)
    simp [cmp_place (hn i hi) (hn i hi)] at this
  next =>
    obtain ⟨p, hk, out⟩ := h
    rw [← threshold hk (logit_lt ℓ r) hn hi]
    exact out i hi

#print axioms mask_ltu
#print axioms Row.noNaN_of_row

end Lachesis.TopkMask
