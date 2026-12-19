import Proofs.FA4.Output.ScoreWitness

/-!
# The two placements

Against Q all 0x0001, both keys contain one 1 and fifteen 2⁻¹⁶ entries.
Moving those fifteen entries into the next MMA changes D15's answer.
Neither placement changes the charge of the first product, which alone
takes both examples outside the range of the two error estimates.
-/

namespace Lachesis.FA4.Out

open Lachesis.Float (f16 f32)

def kA (i : Nat) : Nat := if i = 0 then 0x3c00 else if i < 16 then 0x100 else 0
def kB (i : Nat) : Nat := if i = 0 then 0x3c00 else if 16 ≤ i ∧ i < 31 then 0x100 else 0

theorem keyA :
    Numerics.chain (Numerics.dot ⟨.tc,f16,f16,f32,f32,16,Env.b300,none,false⟩ Numerics.blackwell [] [])
      (fun _ => 1) kA 0 8 = some 0x33800000 :=
  subnormal_score.1

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem keyB :
    Numerics.chain (Numerics.dot ⟨.tc,f16,f16,f32,f32,16,Env.b300,none,false⟩ Numerics.blackwell [] [])
      (fun _ => 1) kB 0 8 = some 0x33800780 := by decide

theorem finite_inputs :
    (f32.ex false 0x50000000).pos ∧ (f16.ex false 1).fin ∧
    (∀ i, (f16.ex false (kA i)).fin = true) ∧ (∀ i, (f16.ex false (kB i)).fin = true) := by
  refine ⟨subnormal_score.2.1, subnormal_score.2.2.1, subnormal_score.2.2.2.1, fun i => ?_⟩
  unfold kB
  split_ifs <;> rfl

set_option maxRecDepth 8192 in
/-- For either key even the first term contributes 2³³ · 2⁻¹⁴ · 1 = 2¹⁹,
so no κ ≤ 2¹⁰ qualifies. The remaining products can be arbitrary. -/
theorem size_floor (q k : Nat → Nat) (hq : q 0 = 1) (hk : k 0 = 0x3c00) :
    2 ^ 19 ≤ val f32 0x50000000 *
      ∑ i ∈ Finset.range 128, charge (val f16 (q i)) (1/2^14) * charge (val f16 (k i)) (1/2^14) := by
  have nonneg (x : ℝ) : 0 ≤ charge x (1/2^14) := by
    unfold charge
    split
    · exact le_rfl
    · exact le_trans (abs_nonneg _) (le_max_left ..)
  have hc : val f32 0x50000000 = 2 ^ 33 := by
    norm_num [val, show f32.ex false 0x50000000 = .num false (2^23) 1 10 from rfl, Float.Ex.toRat]
  rw [hc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (f := fun i => charge (val f16 (q i)) (1/2^14) * charge (val f16 (k i)) (1/2^14))
    (fun _ _ => mul_nonneg (nonneg _) (nonneg _)) (Finset.mem_range.mpr (by decide : 0 < 128))) (by positivity))
  rw [hq, hk]
  norm_num [val, charge, show f16.ex false 1 = .num false 1 1 (-24) from rfl,
    show f16.ex false 0x3c00 = .num false 1024 1 (-10) from rfl, Float.Ex.toRat, max_def]

#print axioms keyA
#print axioms keyB
#print axioms finite_inputs
#print axioms size_floor

end Lachesis.FA4.Out
