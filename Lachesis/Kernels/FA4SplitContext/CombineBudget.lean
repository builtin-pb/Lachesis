import Kernels.FA4SplitContext.CombinePiece

/-! # Charging the final combination once, after collecting the forward errors -/

namespace Lachesis.FA4SplitContext.Combine
set_option maxRecDepth 4096
variable {B κ M d A W X O Q Y : ℝ}

theorem budget (b : 1 ≤ B) (hB : B ≤ 1024) (hk : 0 ≤ κ) (hu : κ ≤ 1024)
    (lo : 0 ≤ d) (hi : d ≤ 9) (hw : W ≤ 2) (hm : 0 ≤ M) (ha : 0 ≤ A)
    (fwd : |Y-O| ≤ (65536+3600+46*B+104*κ)/2^24*A + 2.6*B/2^24*M)
    (absBound : Q ≤ A + ((65536+3600+46*B+104*κ)/2^24*A + 2.6*B/2^24*M))
    (err : |X-Y| ≤ (6.6*κ+132+2*d)/2^24*Q + d/2^39*M*W) :
    |X-O| ≤ Error.numerator B κ d*A + 2.8*B/2^24*M := by
  let C := (6.6*κ+132+2*d)/2^24
  let F := (65536+3600+46*B+104*κ)/2^24
  have hC : 0 ≤ C := by unfold C; positivity
  have uC : C ≤ 0.0005 := by unfold C; linarith only [hu,hi]
  have uF : F ≤ 0.014 := by unfold F; linarith only [hB,hu]
  have slope : C*(1+F)+F ≤ Error.numerator B κ d := by
    have fac := mul_le_mul_of_nonneg_left uF hC
    dsimp only [Error.numerator,C,F] at fac ⊢
    linarith only [fac,hk,lo,b]
  have tail : (1+C)*(2.6*B/2^24*M)+d/2^39*M*W ≤ 2.8*B/2^24*M := by
    have b' : 0 ≤ B := zero_le_one.trans b
    linarith only [mul_le_mul_of_nonneg_right uC (mul_nonneg b' hm),
      mul_le_mul_of_nonneg_left hw (mul_nonneg lo hm),
      mul_le_mul_of_nonneg_right hi hm,mul_le_mul_of_nonneg_right b hm,hm]
  refine (abs_sub_le _ Y _).trans ?_
  have coef := mul_le_mul_of_nonneg_right slope ha
  have sub := mul_le_mul_of_nonneg_left absBound hC
  dsimp only [C,F] at coef tail sub
  linarith only [err,fwd,sub,coef,tail]

end Lachesis.FA4SplitContext.Combine
