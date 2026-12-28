import Kernels.FA4SplitContext.CombineCenter
import Kernels.FA4SplitContext.CombineExp

/-! # Scalar C328–334, with the exact mask and the allowed choices of ex2 -/

namespace Lachesis.FA4SplitContext.Combine
set_option maxRecDepth 4096
open Flow Finset
open FA4Causal (value negInf ex_negInf value_zero G)
open Lachesis.Float (f32 MaxInput)
local notation "v[" x "]" => value f32 x
variable {x y z i j k d a b w : Nat} {R : Replies} {κ A : ℝ}

theorem scale_product (hκ : 0 ≤ κ) (hu : κ ≤ 1024)
    (hx : (f32.ex false x).fin) (mag : |v[x]| ≤ κ + 13) (mul : G .mul [x,0x3fb8aa3b] a) :
    (f32.ex false a).fin ∧ |v[a] - v[x]*v[0x3fb8aa3b]| ≤ 1.44271*(κ+13)/2^24 ∧
    |v[a]| ≤ 2000 := by
  have large : 1 ≤ κ+13 := by linarith
  have bound := mul_le_mul mag conversion.1 (abs_nonneg _) (by linarith only [large])
  rw [←abs_mul] at bound
  obtain ⟨fin,he,_⟩ := Float.f32_mul mul hx rfl
    (show |v[x]*v[0x3fb8aa3b]| ≤ 2^120 by linarith only [bound,hu])
  have dev := mul_charge (a:=v[a]) large mag conversion.1 he
  exact ⟨fin,dev,by linarith only [dev,bound,hu,abs_sub_abs_le_abs_sub v[a] (v[x]*v[0x3fb8aa3b])]⟩

theorem scale_exponent (hκ : 0 ≤ κ) (hu : κ ≤ 1024)
    (hx : (f32.ex false x).fin) (mx : |v[x]| ≤ κ + 13)
    (hy : (f32.ex false y).fin) (my : |v[y]| ≤ κ + 13) (le : v[x] ≤ v[y])
    (left : G .mul [x,0x3fb8aa3b] a) (right : G .mul [y,0x3fb8aa3b] b)
    (sub : G .sub [a,b] z) (ex : Float.Holds .ex2 true [z] w) :
    let T := Real.exp (v[x]-v[y])
    (f32.ex false w).fin ∧ 0 ≤ v[w] ∧
    |v[w]-T| ≤ (2.001*κ+33)/2^24*T + 1.24/2^24 ∧
    |v[w]-T| ≤ (4.47*κ+66)/2^24*T + 1/2^125 := by
  obtain ⟨fa,aa,ba⟩ := scale_product hκ hu hx mx left
  obtain ⟨fb,ab,bb⟩ := scale_product hκ hu hy my right
  obtain ⟨fz,ez⟩ := Float.f32_sub sub fa fb
    (show |v[a]-v[b]| ≤ 2^120 from (abs_sub _ _).trans (by linarith only [ba,bb]))
  have dev := centered (z:=v[z]) (by linarith : 1 ≤ κ+13) le conversion.1 conversion.2 aa ab ez
  have gap := sub_nonneg.mpr le
  have bound : v[y]-v[x] ≤ 2*(κ+13) := by linarith only [(abs_le.mp mx).1,(abs_le.mp my).2]
  have upper : v[z] ≤ 9 := by
    by_contra! bad
    have pos : 0 < v[z] := by linarith only [bad]
    linarith only [(abs_le.mp dev).2,le,bound,hu,bad,
      mul_le_mul_of_nonneg_right log_two_bounds.1 pos.le]
  obtain ⟨fin,non,he⟩ := ex.ex2_error fz upper
  rw [←neg_sub v[y] v[x]] at dev
  have charge := exp_charge hκ hu gap bound dev he
  rw [neg_sub] at charge
  exact ⟨fin,non,charge⟩

noncomputable def fee (R : Replies) (d : Nat) (A κ : ℝ) (j : Nat) :=
  (2.001*κ+33)/2^24 * term R d A j + if j < d then 1.24/2^24 else 0

structure Factor (R : Replies) (d : Nat) (A κ : ℝ) (j w : Nat) : Prop where
  finite : (f32.ex false w).fin
  nonneg : 0 ≤ value f32 w
  sum : |value f32 w - term R d A j| ≤ fee R d A κ j
  relative : |value f32 w - term R d A j| ≤
    (4.47*κ+66)/2^24 * term R d A j + 1/2^125

theorem factor (hκ : 0 ≤ κ) (hu : κ ≤ 1024) (h : Logs R d κ) (g : Center R d A)
    (all : ∀ i < 32, Contributions R d i) (hj : j < 32)
    (top : peak (R.padded d) R.max j [8,4,2,1] y) (scale : Scaled (R.padded d j) y w) :
    (f32.ex false y).fin ∧ v[y] = A ∧ Factor R d A κ j w := by
  obtain ⟨fy,center⟩ := h.center hj (h.maximum all j hj y top)
  obtain rfl : A = v[y] := g.equal center
  obtain ⟨p,a,b,c,z,test,left,right,sel,sub,ex⟩ := scale
  have no : p = 0 := by
    rw [gives_apply rfl] at test
    simp only [AluOp.apply,higher_inf fy] at test
    exact test
  rw [gives_apply rfl,a_sel,if_pos no] at sel
  subst c
  refine ⟨fy,rfl,?_⟩
  rcases lt_or_ge j d with hi|pad
  · obtain ⟨fx,mx⟩ := h.live j hi
    obtain ⟨fw,non,err,rel⟩ :=
      scale_exponent hκ hu fx mx fy (center.bound h) (center.lower _ hi) left right sub ex
    exact ⟨fw,non,by simpa only [fee,term,if_pos hi] using err,
      by simpa only [term,if_pos hi] using rel⟩
  obtain ⟨fb,_⟩ := scale_product hκ hu fy (center.bound h) right
  rw [R.pad d j hj pad] at left
  obtain rfl : a = negInf := Float.f32_scalar left rfl
  have masked : z = negInf := by
    apply Float.f32_scalar sub
    simp only [List.map_cons,List.map_nil,ex_negInf]
    cases he : f32.ex false b <;> rw [he] at fb <;> first | contradiction | rfl
  subst z
  obtain rfl := ex.ex2_masked ex_negInf
  refine ⟨rfl,value_zero.ge,?_,?_⟩ <;>
    simp [value_zero,fee,term,if_neg pad.not_gt]

end Lachesis.FA4SplitContext.Combine
