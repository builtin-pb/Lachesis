import Proofs.Snapshot.Fp4Gemm.Bound
import Proofs.Snapshot.Fp4Gemm.Static.Rounds
import Proofs.Kit.Value.Round.Arithmetic
import Proofs.Kit.Value.Round.Nearest

/-! # The epilogue's rounding

One single-precision product and one conversion to `bf16`, each rounded to nearest, with gradual underflow; and the running
sum's error carried through both. -/
namespace Lachesis.Fp4.Numeric
open Lachesis.Float

/-- **The epilogue's arithmetic is within its rounding of the exact scaled number**, where nothing overflows. -/
theorem scaled {x a v : Nat} (g : Scaled x a v) (fx : (f32.ex false x).fin = true) (fa : (f32.ex false a).fin = true)
    (small : |val f32 a * val f32 x| ≤ 2^120) :
    (bf16.ex false v).fin = true ∧ |val bf16 v - val f32 a * val f32 x| ≤ (1/2^8+1/2^23)*|val f32 a * val f32 x| + 1/2^133 := by
  obtain ⟨p,gp,gv⟩ := g
  obtain ⟨fp,ep,-⟩ := f32_mul gp fa fx small
  have ep : |val f32 p - val f32 a * val f32 x| ≤ |val f32 a * val f32 x|/2^24+1/2^150 :=
    ep.trans (max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity)))
  have hp : |val f32 p| ≤ |val f32 a * val f32 x| + |val f32 p - val f32 a * val f32 x| := by
    simpa using abs_add_le (val f32 a * val f32 x) (val f32 p - val f32 a * val f32 x)
  have hp' : |val f32 p| ≤ 2^127 := by linarith
  obtain ⟨t,ht⟩ := Fmt.decode_fin fp
  have form : f32.ex false p = .num (f32.model p).signBit t.sig.natAbs 1 (t.exp-t.frac) := by
    change f32.decode p = _ at ht
    rw [Fmt.ex,ht]; rfl
  unfold val at hp'
  rw [form] at hp'
  obtain ⟨w,round,fin,ev,-⟩ := bf16_nearest _ (by decide : 0 < 1) hp'
  rw [← form] at round ev
  have gives := Static.gives_lanes (f := bf16) (.inr ⟨_,_,_,_,_,_,_,_,rfl⟩) (o := .fcvt (.flt f32) bf16 1 1 .rn false false false) (xs := [p]) (v := v) (es := [some w])
    (by rw [← round]; simp [AluOp.lanes,CvtSrc.bits,CvtSrc.ex,cvtFtz])
  have le : w < 2^16 := Static.bf16_round_lt round
  rw [gives] at gv
  obtain rfl : v = w := by simpa using gv
  have ev : |val bf16 v - val f32 p| ≤ |val f32 p|/2^8+1/2^134 :=
    ev.trans (max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity)))
  have tri := abs_sub_le (val bf16 v) (val f32 p) (val f32 a * val f32 x)
  exact ⟨fin,by linarith [abs_nonneg (val f32 a * val f32 x)]⟩

/-- **From the sum's error to the output's.** -/
theorem combined {x a s S n v : ℝ} (hS : 0 ≤ S) (hn : 0 ≤ n) (sum : |x-s| ≤ 4*n*(9/2^26*S))
    (last : |v-a*x| ≤ (1/2^8+1/2^23)*|a*x| + 1/2^133) :
    |v-a*s| ≤ (1/2^8+1/2^23)*|a*s| + 5*n/2^23*(|a| * S) + 1/2^133 := by
  have move : |a*x-a*s| ≤ 9/2^24*(n*(|a| * S)) := by
    rw [← mul_sub,abs_mul]
    exact (mul_le_mul_of_nonneg_left sum (abs_nonneg _)).trans_eq (by ring)
  have grow : |a*x| ≤ |a*s| + |a*x-a*s| := by simpa using abs_add_le (a*s) (a*x-a*s)
  have tri := abs_sub_le v (a*x) (a*s)
  have pos : 0 ≤ n*(|a| * S) := by positivity
  rw [show 5*n/2^23*(|a| * S) = 5/2^23*(n*(|a| * S)) by ring]
  linarith

end Lachesis.Fp4.Numeric
