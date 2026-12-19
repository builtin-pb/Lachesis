import Proofs.FA4.Output.Statement
import Proofs.Kit.Value.ChainError

/-! # The charged score bound

The total charge pays for every prefix of the absolute product sum and
for each active product's raw place. Thus the eight D15 windows cost at
most 80 single-precision units of roundoff times the one score size.
-/

namespace Lachesis.FA4.Out

open Lachesis.Front
open Lachesis.Float (Fmt f16 f32)
open Finset (range)

theorem abs_le_charge (x : ℝ) {floor : ℝ} : |x| ≤ charge x floor := by
  unfold charge
  split
  next h => simp [h]
  exact le_max_left ..

theorem charge_nonneg (x : ℝ) {floor : ℝ} : 0 ≤ charge x floor := (abs_nonneg _).trans (abs_le_charge x)

private theorem charge_le {x q floor : ℝ} (h : |x| ≤ q) : charge x floor ≤ max q floor := by
  unfold charge
  split
  · exact (abs_nonneg _).trans (h.trans (le_max_left ..))
  · exact max_le_max h le_rfl

/-- A common magnitude test for the charge on one QK dot. The format
sets the raw leading place of each nonzero subnormal. -/
theorem charge_sum_le {Q K : Nat → ℝ} {q k : ℝ} (floor : ℝ)
    (hq : ∀ e < 128, |Q e| ≤ q) (hk : ∀ e < 128, |K e| ≤ k) :
    ∑ e ∈ range 128, charge (Q e) floor * charge (K e) floor ≤
      128 * max q floor * max k floor := by
  apply le_trans (b := ∑ _ ∈ range 128, max q floor * max k floor)
  · apply Finset.sum_le_sum
    intro e he
    have hq' := charge_le (floor:=floor) (hq e (Finset.mem_range.mp he))
    exact mul_le_mul hq' (charge_le (hk e (Finset.mem_range.mp he)))
      (charge_nonneg _) ((charge_nonneg _).trans hq')
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_assoc]
  norm_num

variable {w : Nat}

private theorem abs_products (Q K : Nat → ℝ) (floor : ℝ) :
    ∑ k ∈ range 128, |Q k * K k| ≤ ∑ k ∈ range 128, charge (Q k) floor * charge (K k) floor := by
  apply Finset.sum_le_sum
  intro k _
  rw [abs_mul]
  exact mul_le_mul (abs_le_charge _) (abs_le_charge _) (abs_nonneg _) (charge_nonneg _)

/-- One actual eight-instruction QK chain. Every nonzero product
can determine D15's raw window. S also pays for f32 underflow when
the format can reach that range. -/
theorem score_error {f : Fmt} {q k : Nat → Nat} {S floor : ℝ}
    (hf : f.bits = 16 ∧ f.fracWidth ≤ 12)
    (hm : f = f16 ∨ (2:ℝ)^(-126:ℤ) ≤ S)
    (hfloor : (2:ℝ)^(1 - (f.exponentBias : ℤ)) = floor)
    (hq : ∀ i < 128, Numerics.Operand f (q i)) (hk : ∀ i < 128, Numerics.Operand f (k i))
    (hw : Numerics.chain (Numerics.dot ⟨.tc,f,f,f32,f32,16,Env.b300,none,false⟩ Numerics.blackwell [] [])
      q k 0 8 = some w) :
    let Q := fun i => val f (q i)
    let K := fun i => val f (k i)
    (∑ i ∈ range 128, charge (Q i) floor * charge (K i) floor) ≤ S →
    |val f32 w| ≤ S ∧ |val f32 w - ∑ i ∈ range 128, Q i * K i| ≤ 80/2^24 * S := by
  intro Q K hA
  have hzero : val f32 0 = 0 := abs_nonpos_iff.mp (by simpa [val] using Numerics.dot_zero.2)
  have hs : |val f32 0| + ∑ i ∈ range (16*8), |Q i * K i| ≤ S := by
    rw [hzero,abs_zero,zero_add]
    exact (abs_products Q K floor).trans hA
  have hp (i : Nat) (hi : i < 16*8) (hQ : Q i ≠ 0) (hK : K i ≠ 0) :
      Numerics.place f (Q i) * Numerics.place f (K i) ≤ S + 0 + 0 := by
    have hm : charge (Q i) floor * charge (K i) floor ≤ S :=
      (Finset.single_le_sum (f:=fun u => charge (Q u) floor * charge (K u) floor)
        (fun _ _ => mul_nonneg (charge_nonneg _) (charge_nonneg _)) (Finset.mem_range.mpr hi)).trans hA
    simpa [Numerics.place,hfloor,charge,hQ,hK] using hm
  obtain ⟨r,hr,_,_,hsize,he⟩ := Numerics.chain_error (U:=fun _ => 0) (R:=0) (j:=8) (c:=0)
    hf hm hq hk ⟨Numerics.dot_zero.1,by change |val f32 0| ≤ _; rw [hzero,abs_zero]; positivity⟩
    (by decide) hs le_rfl (fun _ _ => le_rfl) hp
  have : r = w := Option.some.inj (hr.symm.trans hw)
  subst r
  refine ⟨hsize.trans hs,?_⟩
  change |val f32 w - (val f32 0 + ∑ i ∈ range 128, Q i * K i)| ≤ _ at he
  simpa only [hzero,zero_add,Finset.sum_const_zero,mul_zero,add_zero,Nat.cast_ofNat,
    show (10:ℝ)*8 = 80 by norm_num] using he

theorem scale_error {c w S s κ : ℝ} (hc : 0 ≤ c) (hκ : c*S ≤ κ)
    (hw : |w| ≤ S ∧ |w-s| ≤ 80/2^24*S) :
    |c*w| ≤ κ ∧ |c*w-c*s| ≤ 80/2^24*κ := by
  rw [abs_mul,abs_of_nonneg hc,← mul_sub,abs_mul,abs_of_nonneg hc]
  exact ⟨(mul_le_mul_of_nonneg_left hw.1 hc).trans hκ,
    (mul_le_mul_of_nonneg_left hw.2 hc).trans (by rw [mul_left_comm]; gcongr)⟩

theorem abs_score (f : Fmt) (floor : ℝ) (ℓ : KLaunch) (d : KDecoded) (i j h a : Nat) :
    |score f ℓ d i j h a| ≤ size f floor ℓ d i j h a :=
  ((Finset.abs_sum_le_sum_abs ..).trans
    (abs_products (fun k => input f ℓ d 5 i k h a) (fun k => input f ℓ d 6 j k h a) _)).trans (le_max_right ..)

/-- FA4's size: floor 0, and `.f16`'s smallest normal 2⁻¹⁴ as the operand floor. -/
theorem size_half (ℓ : KLaunch) (d : KDecoded) (i j h b : Nat) : size f16 0 ℓ d i j h b =
    ∑ k ∈ range 128, charge (input f16 ℓ d 5 i k h b) (1/2^14) * charge (input f16 ℓ d 6 j k h b) (1/2^14) := by
  have least : (2:ℝ) ^ (1 - (f16.exponentBias : ℤ)) = 1/2^14 := by change (2:ℝ)^(-14:ℤ) = _; norm_num
  rw [size,least]
  exact max_eq_right (Finset.sum_nonneg fun _ _ => mul_nonneg (charge_nonneg _) (charge_nonneg _))

#print axioms score_error
#print axioms abs_score
#print axioms size_half

end Lachesis.FA4.Out
