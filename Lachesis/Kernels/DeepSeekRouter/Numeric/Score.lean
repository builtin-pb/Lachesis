import Kernels.DeepSeekRouter.Numeric.Sigmoid
import Kernels.DeepSeekRouter.Numeric.Bias
import Kernels.AllReduce.BoundRound

/-! # The score and group-sum bounds

Finiteness uses the large bound in Regular. Only the comparison with the
real rule needs the smaller bound in Margin. -/

namespace Lachesis.Router
open Front Lachesis.Float

variable {g : Gate} {k : KLaunch} {t e v b s x y z : Nat}

theorem Plus.group (hp : Plus x y z) (hx : x < 2^32 ∧ (f32.ex false x).fin = true ∧ |value x| ≤ 2^65)
    (hy : y < 2^32 ∧ (f32.ex false y).fin = true ∧ |value y| ≤ 2^65) :
    z < 2^32 ∧ (f32.ex false z).fin = true := by
  have hm : |value x + value y| ≤ 2^119 :=
    (abs_add_le _ _).trans (by linarith only [hx.2.2,hy.2.2])
  exact ⟨AluOp.gives_f32_lt hp,(AllReduce.Bound.add hp hx.2.1 hy.2.1 hm).1⟩

theorem Score.bounds (hs : Score x y v b s) (hx : (f32.ex false x).fin = true)
    (hy : (f32.ex false y).fin = true) (hm : |value y| ≤ 2^64) :
    (s < 2^32 ∧ (f32.ex false s).fin = true ∧ |value s| ≤ 2^65) ∧
      (|value y| ≤ 16 →
        |((bf16.ex false b).toRat : ℝ) - value y| ≤ 1/32 ∧ |value s| ≤ 20 ∧
        |value s - (1 / (1 + Real.exp (-value x)) + value y)| ≤
          |((bf16.ex false b).toRat : ℝ) - value y| + 247/1000000) := by
  obtain ⟨a,z,w,ha,hz,hv,hb,hw,hp⟩ := hs
  obtain ⟨hvf,hvm,hve⟩ := Numeric.sigmoid hx ha hz hv
  obtain ⟨hbf,hbe⟩ := AllReduce.Bound.narrow hb hy (hm.trans (by norm_num))
  let u := ((bf16.ex false b).toRat : ℝ)
  change |u - value y| ≤ |value y|/2^8 + 1/2^134 at hbe
  have hu : |u| ≤ 3/2 * 2^64 := by
    linarith only [hm,hbe,abs_sub_abs_le_abs_sub u (value y)]
  obtain ⟨hwf,hwu,-⟩ := AllReduce.Bound.wide hw hbf (hu.trans (by norm_num))
  change value w = u at hwu
  have hvm' : |value v + value w| ≤ 2 + 3/2 * 2^64 := (abs_add_le _ _).trans (by rw [hwu]; exact add_le_add hvm hu)
  obtain ⟨hsf,hse⟩ := AllReduce.Bound.add hp hvf hwf (hvm'.trans (by norm_num))
  change |value s - (value v + value w)| ≤ |value v + value w| / 2^24 + 6.01 / 2^126 at hse
  have hsm := abs_sub_abs_le_abs_sub (value s) (value v + value w)
  refine ⟨⟨AluOp.gives_f32_lt hp,hsf,by linarith only [hsm,hse,hvm']⟩,?_⟩
  intro hl
  have hbe' : |u - value y| ≤ 1/32 := Numeric.bias_error hy hl hb
  have hu' : |u| ≤ 17 := by linarith only [hl,hbe',abs_sub_abs_le_abs_sub u (value y)]
  have hvm'' : |value v + value w| ≤ 2 + 17 := (abs_add_le _ _).trans (by rw [hwu]; exact add_le_add hvm hu')
  refine ⟨hbe',by linarith only [hsm,hse,hvm''],?_⟩
  refine (abs_sub_le _ (value v + value w) _).trans ?_
  rw [add_sub_add_comm (value v)]
  refine (add_le_add hse (abs_add_le _ _)).trans ?_
  rw [hwu] at hvm'' ⊢
  change _ ≤ |u - value y| + _
  linarith only [hvm'',hve]

theorem Regular.score (hr : Regular g k t) (he : e < 256)
    (hs : Score (logit g k t e) (bias k e) v b s) :
    s < 2^32 ∧ (f32.ex false s).fin = true ∧ |value s| ≤ 2^65 := by
  obtain ⟨hx,hy,hm⟩ := hr e he
  exact (hs.bounds hx hy hm).1

end Lachesis.Router
