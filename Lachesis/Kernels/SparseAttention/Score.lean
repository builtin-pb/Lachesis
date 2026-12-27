import Kernels.SparseAttention.Chain
import Kernels.SparseAttention.Zero
import Proofs.Kit.Value.Round.Compare

/-!
# Rejoining a score

The two halves partition the 576 features. They each accumulate 18
instructions from zero. One f32 addition joins their answers, with the
local half replaced by minus infinity when the slot is masked.
-/

namespace Lachesis.SparseAttention
open Lachesis.Float (bf16 f32)
open Finset (range)
set_option maxRecDepth 2048

theorem feature_lt {b i : Nat} (hb : b < 2) (hi : i < 288) : feature b i < 576 := by
  unfold feature; split <;> omega

private theorem feature_inj {b c i j : Nat} (hb : b < 2) (hc : c < 2)
    (hi : i < 288) (hj : j < 288) (he : feature b i = feature c j) :
    b = c ∧ i = j := by
  unfold feature at he
  split_ifs at he <;> omega

private theorem both_halves {b : Nat} (hb : b < 2) (f : Nat → ℝ) :
    (∑ i ∈ range 288, f (feature b i)) + (∑ i ∈ range 288, f (feature (1-b) i)) =
      ∑ i ∈ range 576, f i := by
  let g := fun i => if i < 288 then feature b i else feature (1-b) (i-288)
  have hm : Set.MapsTo g (↑(range 576) : Set Nat) (↑(range 576) : Set Nat) := by
    intro i hi
    simp only [Finset.mem_coe, Finset.mem_range] at hi ⊢
    unfold g; split <;> exact feature_lt (by omega) (by omega)
  have hj : Set.InjOn g (↑(range 576) : Set Nat) := by
    intro i hi j hj he
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    unfold g at he
    split_ifs at he <;>
      obtain ⟨h₁, h₂⟩ := feature_inj (by omega) (by omega) (by omega) (by omega) he <;> omega
  have hs := Finset.surjOn_of_injOn_of_card_le _ hm hj le_rfl
  have he : (∑ i ∈ range 576, f (g i)) = ∑ i ∈ range 576, f i :=
    Finset.sum_bij (fun i _ => g i) (fun _ h => hm h)
      (fun _ h _ k e => hj h k e)
      (fun _ h => by obtain ⟨i, hi, e⟩ := hs h; exact ⟨i, hi, e⟩) (fun _ _ => rfl)
  rw [← he, show 576 = (288 : Nat) + 288 from rfl, Finset.sum_range_add]
  refine congrArg₂ (· + ·) (Finset.sum_congr rfl ?_) (Finset.sum_congr rfl ?_)
  · intro i hi; simp [g, Finset.mem_range.mp hi]
  · intro i _; simp [g]

variable {q v : Nat → Nat} {b w : Nat}

private theorem part_error (h : Chain 18 (q ∘ feature b) (v ∘ feature b) 0 w)
    (hb : b < 2) (hq : ∀ i < 576, finiteSmall (q i)) (hv : ∀ i < 576, finiteSmall (v i)) :
    let p := fun i => value bf16 (q (feature b i)) * value bf16 (v (feature b i))
    (f32.ex false w).fin = true ∧ |value f32 w| ≤ ∑ i ∈ range 288, |p i| ∧
      |value f32 w - ∑ i ∈ range 288, p i| ≤
        10 * 18 / 2^24 * (∑ i ∈ range 288, |p i|) + 18 / 2^130 := by
  have z : value f32 0 = 0 := Float.f32_zero
  obtain ⟨hf, hm, he⟩ := h.error (by decide) (fun i hi => hq _ (feature_lt hb hi))
    (fun i hi => hv _ (feature_lt hb hi)) ⟨rfl, by rw [z, abs_zero]; positivity⟩
  simp only [z, abs_zero, zero_add, Nat.cast_ofNat] at hm he
  exact ⟨hf, hm, he⟩

/-- Under a mask the exported half must still be finite. -/
theorem Score.masked (h : Score q v false b w) (hb : b < 2)
    (hq : ∀ i < 576, finiteSmall (q i)) (hv : ∀ i < 576, finiteSmall (v i)) :
    w = negInf := by
  obtain ⟨_, y, -, hy, hg⟩ := h
  have hf := (part_error hy (by omega) hq hv).1
  change G .add [negInf, y] w at hg
  apply Float.f32_scalar hg
  simp only [List.map_cons, List.map_nil, show f32.ex false negInf = .inf true from rfl]
  cases he : f32.ex false y <;> rw [he] at hf <;> first | contradiction | rfl

theorem Score.zero (q : Nat → Nat) (b : Nat) : Score q (fun _ => 0) false b negInf :=
  ⟨0, 0, Chain.zero _ _, Chain.zero _ _, rfl⟩

/-- Error in a live score multiplied by the stored base-two scale.
The charge `T` is the scaled sum of absolute products, before cancellation. -/
theorem Score.error {s T : ℝ} (h : Score q v true b w) (hb : b < 2)
    (hq : ∀ i < 576, finiteSmall (q i)) (hv : ∀ i < 576, finiteSmall (v i))
    (hs : 0 ≤ s) (hu : s ≤ 1)
    (hT : s * (∑ i ∈ range 576, |value bf16 (q i) * value bf16 (v i)|) ≤ T) :
    (f32.ex false w).fin = true ∧ |value f32 w| ≤ 2^42 ∧
      |s * value f32 w| ≤ (1 + 1/2^24) * T + 1/2^150 ∧
      |s * value f32 w - s * ∑ i ∈ range 576, value bf16 (q i) * value bf16 (v i)| ≤
        181/2^24 * T + 1/2^124 := by
  obtain ⟨x, y, hx, hy, hg⟩ := h
  obtain ⟨fx, mx, ex⟩ := part_error hx hb hq hv
  obtain ⟨fy, my, ey⟩ := part_error hy (by omega) hq hv
  let p := fun i => value bf16 (q i) * value bf16 (v i)
  let A := ∑ i ∈ range 576, |p i|
  have ha := both_halves hb (fun i => |p i|)
  have hm : |value f32 x + value f32 y| ≤ A :=
    (abs_add_le ..).trans ((add_le_add mx my).trans_eq ha)
  have hA : A ≤ 576 * 2^32 := by
    refine (Finset.sum_le_card_nsmul _ _ (2^32) fun i hi => ?_).trans ?_
    · unfold p; rw [abs_mul]
      exact (mul_le_mul (hq i (Finset.mem_range.mp hi)).2 (hv i (Finset.mem_range.mp hi)).2
        (abs_nonneg _) (by positivity)).trans (by norm_num)
    · rw [Finset.card_range, nsmul_eq_mul, Nat.cast_ofNat]
  change G .add [x, y] w at hg
  obtain ⟨hf, he, -⟩ := Float.f32_add hg fx fy (hm.trans (hA.trans (by norm_num)))
  change |value f32 w - (value f32 x + value f32 y)| ≤
    max (|value f32 x + value f32 y| / 2^24) (1/2^150) at he
  have hr := he.trans (max_le_add_of_nonneg (by positivity) (by positivity))
  have hl : |value f32 w| ≤ (1 + 1/2^24) * A + 1/2^150 := by
    linarith only [hr, hm, abs_sub_abs_le_abs_sub (value f32 w) (value f32 x + value f32 y)]
  have hd : |value f32 w - ∑ i ∈ range 576, p i| ≤ 181/2^24 * A + 1/2^124 := by
    have hp := both_halves hb p
    unfold A at hm ⊢
    rw [abs_le] at ex ey hr ⊢
    constructor <;> linarith only [hr.1, hr.2, ex.1, ex.2, ey.1, ey.2, hp, ha, hm]
  change s * A ≤ T at hT
  refine ⟨hf, by linarith only [hl, hA], ?_, ?_⟩
  · rw [abs_mul, abs_of_nonneg hs]
    linarith only [mul_le_mul_of_nonneg_left hl hs, hT, hu]
  · rw [← mul_sub, abs_mul, abs_of_nonneg hs]
    linarith only [mul_le_mul_of_nonneg_left hd hs, hT, hu]

end Lachesis.SparseAttention
