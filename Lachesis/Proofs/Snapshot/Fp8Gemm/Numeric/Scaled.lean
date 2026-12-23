import Proofs.Snapshot.Fp8Gemm.Result.Arithmetic
import Proofs.Snapshot.Fp8Gemm.Result.Target
import Proofs.Kit.Value.Round.Arithmetic
import Proofs.Kit.Value.Round.Convert

/-! # The epilogue's rounding

Two single-precision products and one conversion to `bf16`, each rounded to nearest, with gradual underflow. -/
namespace Lachesis.Gemm.Numeric
open Lachesis.Float

/-- The real number that bits `w` of format `f` stand for (0 for a NaN or an infinity). -/
noncomputable def val (f : Fmt) (w : Nat) : ℝ := ((f.ex false w).toRat : ℝ)

/-- What the two products and the conversion lose, on reals. `X` is the exact scaled product. -/
theorem lost {P p Q q v a X : ℝ} (hX : X = a*P) (hQ : Q = a*p) (hp : |p-P| ≤ |P|/2^24+1/2^150)
    (hq : |q-Q| ≤ |Q|/2^24+1/2^150) (hv : |v-q| ≤ |q|/2^8+1/2^134) :
    |v-X| ≤ (1/2^8+1/2^22)*|X| + |a|/2^149 + 1/2^133 := by
  have h₁ : |Q-X| ≤ |X|/2^24+|a|/2^150 := by
    rw [hQ,hX,← mul_sub,abs_mul,abs_mul]
    exact (mul_le_mul_of_nonneg_left hp (abs_nonneg a)).trans_eq (by ring)
  have h₂ : |Q| ≤ |X|+|Q-X| := by simpa using abs_add_le X (Q-X)
  have h₃ : |q-X| ≤ |q-Q|+|Q-X| := abs_sub_le ..
  have h₄ : |q| ≤ |X|+|q-X| := by simpa using abs_add_le X (q-X)
  have h₅ : |v-X| ≤ |v-q|+|q-X| := abs_sub_le ..
  linarith [abs_nonneg X,abs_nonneg a]

/-- **The epilogue's arithmetic is within its rounding of the exact scaled number**, where nothing overflows. -/
theorem scaled {x a b v : Nat} (g : Result.Scaled x a b v) (fx : (f32.ex false x).fin = true) (fa : (f32.ex false a).fin = true)
    (fb : (f32.ex false b).fin = true) (small : max 1 |val f32 a| * |val f32 b * val f32 x| ≤ 2^119) :
    (bf16.ex false v).fin = true ∧ |val bf16 v - val f32 a * (val f32 b * val f32 x)| ≤
      (1/2^8+1/2^22)*|val f32 a * (val f32 b * val f32 x)| + |val f32 a|/2^149 + 1/2^133 := by
  obtain ⟨p,q,gp,gq,gv⟩ := g
  have bound {z t : ℝ} {n : Nat} (h : z ≤ max (t/2^n) (1/2^150)) (nn : 0 ≤ t) : z ≤ t/2^n+1/2^150 :=
    h.trans (max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity)))
  have big := le_max_left (1:ℝ) |val f32 a|
  have big' := le_max_right (1:ℝ) |val f32 a|
  have low : |val f32 b * val f32 x| ≤ 2^119 := (le_mul_of_one_le_left (abs_nonneg _) big).trans small
  obtain ⟨fp,ep,-⟩ := f32_mul gp fb fx (low.trans (by norm_num))
  have ep := bound ep (abs_nonneg _)
  change |val f32 p - val f32 b * val f32 x| ≤ |val f32 b * val f32 x|/2^24+1/2^150 at ep
  have hp : |val f32 p| ≤ |val f32 b * val f32 x| + |val f32 p - val f32 b * val f32 x| := by
    simpa using abs_add_le (val f32 b * val f32 x) (val f32 p - val f32 b * val f32 x)
  have top : |val f32 a| ≤ 2^128 := f32_bound fa
  have mid : |val f32 a * val f32 p| ≤ 2^119 + 2^97 := by
    rw [abs_mul]
    have h₁ : |val f32 a| * |val f32 b * val f32 x| ≤ 2^119 := (mul_le_mul_of_nonneg_right big' (abs_nonneg _)).trans small
    have h₂ := mul_le_mul_of_nonneg_left (hp.trans (add_le_add_right ep _)) (abs_nonneg (val f32 a))
    have h₃ : |val f32 a| * (|val f32 b * val f32 x| + (|val f32 b * val f32 x|/2^24+1/2^150)) =
      |val f32 a| * |val f32 b * val f32 x| * (1+1/2^24) + |val f32 a|/2^150 := by ring
    rw [h₃] at h₂
    linarith
  obtain ⟨fq,eq,-⟩ := f32_mul gq fa fp (mid.trans (by norm_num))
  have eq := bound eq (abs_nonneg _)
  change |val f32 q - val f32 a * val f32 p| ≤ |val f32 a * val f32 p|/2^24+1/2^150 at eq
  have hq : |val f32 q| ≤ |val f32 a * val f32 p| + |val f32 q - val f32 a * val f32 p| := by
    simpa using abs_add_le (val f32 a * val f32 p) (val f32 q - val f32 a * val f32 p)
  have hq' : |val f32 q| ≤ 2^127 := by linarith
  obtain ⟨t,ht⟩ := Fmt.decode_fin fq
  have form : f32.ex false q = .num (f32.model q).signBit t.sig.natAbs 1 (t.exp-t.frac) := by
    change f32.decode q = _ at ht
    rw [Fmt.ex,ht]; rfl
  unfold val at hq'
  rw [form] at hq'
  obtain ⟨w,round,fin,ev,-⟩ := bf16_nearest _ (by decide : 0 < 1) hq'
  rw [← form] at round ev
  have gives := Result.converts (s := .flt f32) (n := 1) (k := 1) (xs := [q]) (v := v) (es := [some w])
    (by rw [← round]; simp [AluOp.lanes,CvtSrc.bits,CvtSrc.ex,cvtFtz])
  have le : w < 2^16 := Result.bf16_round_lt round
  rw [gives] at gv
  obtain rfl : v = w := by simpa using gv
  have ev : |val bf16 v - val f32 q| ≤ |val f32 q|/2^8+1/2^134 :=
    ev.trans (max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left (by positivity)))
  exact ⟨fin,lost rfl rfl ep eq ev⟩

end Lachesis.Gemm.Numeric
