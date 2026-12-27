import Kernels.SparseAttention.Spec
import Proofs.Kit.Value.Round.Compare

/-! # The exponent and reduced argument of the compiler logarithm

Subtracting 0x3f2aaaab and clearing 23 bits gives the exponent in units
of 2²³. The remaining float lies between 2/3 and 4/3. A denominator
below the threshold has exponent −1, encoded by modular subtraction. -/

namespace Lachesis.SparseAttention.LogWord
open Lachesis.Float (f32)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

local notation "v[" x "]" => value f32 x

private theorem mask (x : Nat) (hx : x < 2^32) :
    x &&& 0xff800000 = x / 2^23 * 2^23 := by
  have lo : (x &&& 0xff800000) % 2^23 = 0 := by
    rw [Nat.and_mod_two_pow, show 0xff800000 % 2^23 = 0 from rfl, Nat.and_zero]
  have hi : (x &&& 0xff800000) / 2^23 = x / 2^23 := by
    rw [Nat.and_div_two_pow, show 0xff800000 / 2^23 = 2^9-1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (by omega : x / 2^23 < 2^9)]
  omega

private theorem words {u r : Nat} {L a : ℤ}
    (hl : -1 ≤ L) (hh : L ≤ 20) (lr : 2^23 ≤ r) (hr : r < 2^24)
    (hu : u = ((L+126)*2^23 + r).toNat)
    (ha : a = if r < 11184811 then 0 else -1) :
    let e := (AluOp.sub 32).apply [u,1059760811] &&& 0xff800000
    e = ofInt 32 ((L-a)*2^23) ∧
      (AluOp.sub 32).apply [u,e] = f32.sign false + ((a+126)*2^23 + r).toNat := by
  dsimp only
  have hw : (AluOp.sub 32).apply [u,1059760811] < 2^32 := by
    simp only [AluOp.apply, ofInt]
    omega
  rw [mask _ hw]
  simp only [AluOp.apply, ofInt, show f32.sign false = 0 from rfl]
  split at ha <;> rcases lt_or_ge L 0 with h | h <;> omega

private theorem normal {u : Nat} (hw : u < 2^32) (hf : (f32.ex false u).fin = true)
    (hl : 1/2 ≤ v[u]) (hh : v[u] ≤ 2^20) :
    ∃ (L : ℤ) (r : Nat), -1 ≤ L ∧ L ≤ 20 ∧ 2^23 ≤ r ∧ r < 2^24 ∧
      u = ((L+126)*2^23 + r).toNat ∧ v[u] = (r : ℝ) * 2^(L-23) := by
  obtain ⟨s,L,r,_,hr,hn,hu,h⟩ := Float.f32_finite_word hw hf
  change v[u] = _ at h
  have hs : s = false := by
    cases s
    · rfl
    have hp : 0 ≤ (r:ℝ)*2^(L-23) := by positivity
    simp only [↓reduceIte] at h
    linarith only [h, hl, hp]
  subst s
  rw [show f32.sign false = 0 from rfl, zero_add] at hu
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at h
  have lo : -1 ≤ L := by
    by_contra! hL
    have h₁ : (r:ℝ) < 2^24 := by exact_mod_cast hr
    have h₂ : (2:ℝ)^(L-23) ≤ 2^(-25:ℤ) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h₃ := (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg (α := ℝ) r)).trans_lt
      (mul_lt_mul_of_pos_right h₁ (by positivity))
    norm_num at h₃
    linarith only [h, hl, h₃]
  have hr' := hn (by omega)
  have hi : L ≤ 20 := by
    by_contra! hL
    have h₁ : (2:ℝ)^23 ≤ r := by exact_mod_cast hr'
    have h₂ : (2:ℝ)^(-2:ℤ) ≤ 2^(L-23) := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have h₃ := mul_le_mul h₁ h₂ (by positivity) (by positivity)
    norm_num at h₃
    linarith only [h, hh, h₃]
  exact ⟨L,r,lo,hi,hr',hr,hu,h⟩

/-- On this small signed range the integer conversion and the FMA that
rescales it are both exact. Check the model's two instructions together. -/
private theorem conversion : ∀ i : Fin 23,
    let n : ℤ := (i.val : ℤ) - 1
    let e := ofInt 32 (n * 2^23)
    let cv := AluOp.fcvt (.int 32 true) f32 1 1 .rn false false false
    let c := cv.apply [e]
    let xs := [c,0x34000000,0]
    let f := (op .fma).apply xs
    (cv.unspec [e]).isNone ∧ ((op .fma).unspec xs).isNone ∧
      (f32.ex false f).fin = true ∧ (f32.ex false f).toRat = n := by
  decide +kernel

private theorem exponent {n : ℤ} {c f : Nat} (hl : -1 ≤ n) (hh : n ≤ 21)
    (hc : (AluOp.fcvt (.int 32 true) f32 1 1 .rn false false false).gives [ofInt 32 (n*2^23)] c)
    (hf : G .fma [c,0x34000000,0] f) :
    (f32.ex false f).fin = true ∧ v[f] = (n : ℝ) := by
  let i : Fin 23 := ⟨(n+1).toNat, by omega⟩
  have hi : (i.val : ℤ) - 1 = n := by dsimp only [i]; omega
  have h := conversion i
  dsimp only at h
  rw [hi] at h
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  simp only [AluOp.gives, Option.isNone_iff_eq_none.mp h₁, beq_iff_eq] at hc
  subst c
  simp only [G, AluOp.gives, Option.isNone_iff_eq_none.mp h₂, beq_iff_eq] at hf
  subst f
  exact ⟨h₃, by unfold value; rw [h₄]; simp⟩

/-- The range split for the denominator of a nonempty row. -/
theorem reduction {u : Nat} (hw : u < 2^32) (hf : (f32.ex false u).fin = true)
    (hl : 1/2 ≤ v[u]) (hh : v[u] ≤ 2^20) :
    let e := (AluOp.sub 32).apply [u,1059760811] &&& 0xff800000
    let m := (AluOp.sub 32).apply [u,e]
    u ≤ 0x7f7fffff ∧ (f32.ex false m).fin = true ∧ |v[m] - 1| ≤ 0.334 ∧
    ∀ c f, (AluOp.fcvt (.int 32 true) f32 1 1 .rn false false false).gives [e] c →
      G .fma [c,0x34000000,0] f →
      (f32.ex false f).fin = true ∧ |v[f]| ≤ 21 ∧
      Real.log v[u] = v[f] * Real.log 2 + Real.log v[m] := by
  intro e m
  obtain ⟨L,r,lo,hi,lr,hr,hu,hv⟩ := normal hw hf hl hh
  let a : ℤ := if r < 11184811 then 0 else -1
  have ha : -1 ≤ a ∧ a ≤ 0 := by unfold a; split <;> omega
  obtain ⟨he, hm⟩ := words (a := a) lo hi lr hr hu rfl
  change e = _ at he
  change m = _ at hm
  have h := Float.f32_signed_place false (L := a) (by omega) (by omega) hr (fun _ => lr)
  dsimp only at h
  rw [← hm] at h
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul] at h
  change (f32.ex false m).fin = true ∧ v[m] = (r:ℝ)*2^(a-23) at h
  obtain ⟨fm, vm⟩ := h
  have near : |v[m] - 1| ≤ 0.334 := by
    rw [vm]
    have h₁ : (2:ℝ)^23 ≤ r := by exact_mod_cast lr
    have h₂ : (r:ℝ) < 2^24 := by exact_mod_cast hr
    unfold a
    split
    next h =>
      have h₃ : (r:ℝ) ≤ 11184810 := by exact_mod_cast (by omega : r ≤ 11184810)
      norm_num
      exact abs_le.mpr (by constructor <;> linarith only [h₁, h₃])
    next h =>
      have h₃ : (11184811:ℝ) ≤ r := by exact_mod_cast (by omega : 11184811 ≤ r)
      norm_num
      exact abs_le.mpr (by constructor <;> linarith only [h₂, h₃])
  refine ⟨by omega, fm, near, ?_⟩
  intro c f hc hF
  rw [he] at hc
  obtain ⟨ff, vf⟩ := exponent (by omega) (by omega) hc hF
  have hlo : (-1:ℝ) ≤ ((L-a:ℤ):ℝ) := by exact_mod_cast (by omega : -1 ≤ L-a)
  have hhi : ((L-a:ℤ):ℝ) ≤ 21 := by exact_mod_cast (by omega : L-a ≤ 21)
  have eq : v[u] = (2:ℝ)^(L-a) * v[m] := by
    rw [hv, vm, mul_left_comm, ← zpow_add₀ two_ne_zero, show L-a+(a-23)=L-23 by ring]
  have hmpos : 0 < v[m] := by linarith only [(abs_le.mp near).1]
  rw [vf, eq, Real.log_mul (by positivity) hmpos.ne', Real.log_zpow]
  exact ⟨ff, abs_le.mpr ⟨by linarith only [hlo], hhi⟩, rfl⟩

end Lachesis.SparseAttention.LogWord
