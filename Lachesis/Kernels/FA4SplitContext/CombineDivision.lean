import Kernels.FA4SplitContext.CombineCompare

/-! # The correctly rounded division by the positive butterfly sum

C348 uses div.rn.f32. The generic nearest-rounding theorem applies
directly to the rational quotient, including non-power-of-two sums.
-/

namespace Lachesis.FA4SplitContext.Combine
set_option maxRecDepth 4096
open Flow
open FA4Causal (value oneW value_zero G)
open Lachesis.Float (f32 Ex)
local notation "v[" x "]" => value f32 x
variable {s a p b : Nat}

theorem exact_inverse (hs : (f32.ex false s).fin) (pos : 0 < v[s]) :
    ∃ n d q, 0 < d ∧
      Ex.div (f32.ex false oneW) (f32.ex false s) = .num false n d q ∧
      (((Ex.num false n d q).toRat : ℝ)) = 1 / v[s] := by
  obtain ⟨sg,n,q,he⟩ : ∃ sg n q, f32.ex false s = .num sg n 1 q := by
    obtain ⟨t,ht⟩ := Float.Fmt.decode_fin hs
    rw [Float.Fmt.ex,ht]
    exact ⟨_,_,_,rfl⟩
  change 0 < ((f32.ex false s).toRat : ℝ) at pos
  rw [he,Float.num_value] at pos
  have hn : n ≠ 0 := by rintro rfl; simp at pos
  have sign : sg = false := by
    cases sg with
    | false => rfl
    | true =>
      simp at pos
      have prod : 0 ≤ (n:ℝ) * 2^q := by positivity
      linarith
  subst sg
  refine ⟨2^23,n,-23-q,Nat.pos_of_ne_zero hn,?_,?_⟩
  · rw [show f32.ex false oneW = .num false (2^23) 1 (-23) from rfl,he,Ex.div,if_neg hn,
      mul_one,one_mul]
    rfl
  change _ = 1 / ((f32.ex false s).toRat : ℝ)
  rw [he,Float.num_value,Float.num_value,zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0)]
  norm_num
  ring

theorem inverse (hs : (f32.ex false s).fin) (lo : 1/2 ≤ v[s]) (hi : v[s] ≤ 10)
    (op : G .div [oneW,s] a) :
    (f32.ex false a).fin ∧ 0 ≤ v[a] ∧ |v[a] * v[s] - 1| ≤ 1/2^24 := by
  have pos : 0 < v[s] := by linarith only [lo]
  have low : 1/10 ≤ 1/v[s] := by rw [le_div_iff₀ pos]; linarith only [hi]
  have high : 1/v[s] ≤ 2 := by rw [div_le_iff₀ pos]; linarith only [lo]
  have inv : 0 ≤ 1/v[s] := by positivity
  obtain ⟨n,d,q,hd,eq,val⟩ := exact_inverse hs pos
  obtain ⟨r,hr,hf,err,non⟩ := Float.f32_nearest false (n:=n) (q:=q) hd
    (by rw [val,abs_of_nonneg inv]; linarith only [high])
  have h : a = r := by
    apply Float.f32_scalar op
    change f32.round .rn false false (Ex.div (f32.ex false oneW) (f32.ex false s)) = some r
    rwa [eq]
  subst a
  rw [val] at err non
  refine ⟨hf,non inv,?_⟩
  rw [abs_of_nonneg inv,max_eq_left (by linarith only [low] : 1/2^150 ≤ 1/v[s]/2^24)] at err
  have rounded := mul_le_mul_of_nonneg_right err pos.le
  rw [←abs_of_pos pos,←abs_mul,abs_of_pos pos,sub_mul,div_mul_cancel₀ _ pos.ne',
    div_right_comm,div_mul_cancel₀ _ pos.ne'] at rounded
  exact rounded

theorem select_inverse (hs : (f32.ex false s).fin) (pos : 0 < v[s])
    (test : (AluOp.fsetp ⟨false,true,false,true⟩ f32 false 1).gives [s,0] p)
    (sel : AluOp.selp.gives [0,a,p] b) : b = a := by
  have gt : v[0] < v[s] := value_zero.trans_lt pos
  have zero : p = 0 := by
    rw [gives_apply rfl] at test
    simp only [AluOp.apply,cast_cmp hs (by rfl : (f32.ex false 0).fin = true),compare_gt_iff_gt.mpr gt] at test
    exact test
  rwa [gives_apply rfl,a_sel,if_pos zero] at sel

end Lachesis.FA4SplitContext.Combine
