import Kernels.AllReduce.BoundFold
import Kernels.AllReduce.BoundSum

/-! # The row's sum of squares -/

namespace Lachesis.AllReduce.Bound
open Lachesis.Float Lachesis.Adam Finset
open Inputs (value)
set_option maxRecDepth 4096

/-- Each square targets the very same widened number as the product by γ. -/
private theorem squared {ys : List ℕ} {v : ℕ}
    (hs : Squared ys v) (hn : ys.length ≤ 8)
    (hy : ∀ w ∈ ys, (bf16.ex false w).fin = true ∧ |value bf16 w| ≤ 2^51)
    (hm : (ys.map (fun w => operand w ^ 2)).sum ≤ 2^115) :
    Near (1 + ys.length*1.25) (ys.length*11) v (ys.map (fun w => operand w ^ 2)).sum := by
  induction hs with
  | nil => exact Near.zero (by simp)
  | @snoc ys y s a b t _ hw ht hp ih =>
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,
      List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,add_zero] at hn hm ⊢
    have h₀ := sq_nonneg (operand y)
    have h₁ := ih (by omega) (fun x hx => hy x (by simp [hx])) (by linarith only [h₀,hm])
    obtain ⟨fy,ey⟩ := hy y (by simp)
    obtain ⟨fa,-,ea⟩ := wide hw fy (by linarith only [ey])
    obtain ⟨fb,eb⟩ := mul_ftz ht fa fa (by rw [ea,← sq,abs_of_nonneg h₀]; linarith only [hm,h₁.pos])
    rw [ea,← sq,abs_of_nonneg h₀] at eb
    have h₂ : Near 1 4 b (operand y ^ 2) := ⟨fb,h₀,by linarith only [eb]⟩
    have hl : (ys.length : ℝ) ≤ 8 := by exact_mod_cast (show ys.length ≤ 8 by omega)
    refine (h₁.plus (h₂.mono (le_add_of_nonneg_right (by positivity)) le_rfl) hp (by linarith only [hl])
      (by linarith only [hl]) hm).mono ?_ ?_ <;> push_cast <;> linarith

private theorem blocks (x : ℕ → ℝ) (n m : ℕ) :
    ∑ i ∈ range m, ∑ k ∈ range n, x (n*i+k) = ∑ k ∈ range (n*m), x k := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ,ih,Nat.mul_succ,sum_range_add]

theorem power {y : ℕ → ℕ} {s : ℕ}
    (h : Power y s)
    (hy : ∀ i < 7168, (bf16.ex false (y i)).fin = true ∧ |value bf16 (y i)| ≤ 2^51)
    (hm : (∑ i ∈ range 7168, operand (y i) ^ 2) ≤ 2^115) :
    Near 24 (2^20) s (∑ i ∈ range 7168, operand (y i) ^ 2) := by
  obtain ⟨thread,warp,ht,hw,hs⟩ := h
  let x := fun i => operand (y i)^2
  let t := fun i => ∑ k ∈ range 8, x (8*i+k)
  let w := fun i => ∑ k ∈ range 32, t (32*i+k)
  let z := fun i => if i < 28 then w i else 0
  have teq : ∑ i ∈ range 896, t i = ∑ i ∈ range 7168, x i := blocks x 8 896
  have weq : ∑ i ∈ range 28, w i = ∑ i ∈ range 7168, x i := (blocks t 32 28).trans teq
  have zeq : ∑ i ∈ range 32, z i = ∑ i ∈ range 7168, x i := by
    rw [← weq,show 32 = 28+4 from rfl,sum_range_add]
    have hz : ∑ i ∈ range 4, z (28+i) = 0 := sum_eq_zero fun i _ => ite_eq_right (by omega)
    rw [hz,add_zero]
    exact sum_congr rfl fun i hi => ite_eq_left (mem_range.mp hi)
  have tpos (i : ℕ) : 0 ≤ t i := sum_nonneg fun k _ => sq_nonneg _
  have wpos (i : ℕ) : 0 ≤ w i := sum_nonneg fun k _ => tpos _
  have th (i) (hi : i < 896) : Near 11 88 (thread i) (t i) := by
    have he : (((List.range 8).map fun k => y (8*i+k)).map fun v => operand v ^ 2).sum = t i := by
      rw [List.map_map,sum_list]
      rfl
    have hth := squared (ht i hi) (by simp)
      (by simp only [List.forall_mem_map,List.mem_range]; exact fun k hk => hy _ (by omega))
      (by rw [he]; exact (single_le_sum (fun i _ => tpos i) (mem_range.mpr hi)).trans (teq.le.trans hm))
    rw [he,List.length_map,List.length_range] at hth
    exact hth.mono (by norm_num) (by norm_num)
  have wh (i) (hi : i < 28) : Near 17.25 3040 (warp i) (w i) := by
    have hwh := folded (x:=fun k => t (32*i+k)) (hw i hi) (fun k hk => th _ (by omega))
      (by norm_num) (by norm_num)
      ((single_le_sum (fun i _ => wpos i) (mem_range.mpr hi)).trans (weq.le.trans hm))
    exact hwh.mono (by norm_num) (by norm_num)
  have hz (i) (_ : i < 32) : Near 17.25 3040 (if i < 28 then warp i else 0) (z i) := by
    unfold z
    split
    · exact wh i ‹_›
    · exact Near.zero (by norm_num)
  have e := folded hs hz (by norm_num) (by norm_num) (zeq.le.trans hm)
  rw [zeq] at e
  exact e.mono (by norm_num) (by norm_num)

end Lachesis.AllReduce.Bound
