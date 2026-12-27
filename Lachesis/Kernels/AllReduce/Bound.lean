import Kernels.AllReduce.BoundPower
import Kernels.AllReduce.BoundWeight

/-! # From the arithmetic of a row to the two claimed error bounds -/

namespace Lachesis.AllReduce

namespace Bound
open Lachesis.Float Finset
open Inputs (value ε)
set_option maxRecDepth 4096

/-- Triangle inequality for RMS with the same ε on both sides. -/
private theorem rms_triangle {x y d : ℕ → ℝ}
    (h : ∀ i < 7168, |y i - x i| ≤ d i) :
    √((∑ i ∈ range 7168, y i ^ 2)/7168 + ε) ≤
      √((∑ i ∈ range 7168, x i ^ 2)/7168 + ε) + √((∑ i ∈ range 7168, d i ^ 2)/7168) := by
  let X := ∑ i ∈ range 7168, x i ^ 2
  let D := ∑ i ∈ range 7168, d i ^ 2
  let C := ∑ i ∈ range 7168, |x i| * d i
  have hx : 0 ≤ X := sum_nonneg fun _ _ => sq_nonneg _
  have hd : 0 ≤ D := sum_nonneg fun _ _ => sq_nonneg _
  have he : 0 < ε := by linarith only [epsilon_bounds.1]
  have hs : ∑ i ∈ range 7168, y i ^ 2 ≤ X + 2*C + D := by
    unfold X C D
    rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
    refine sum_le_sum fun i hi => ?_
    have hu : |y i| ≤ |x i| + d i := by
      linarith only [h i (mem_range.mp hi),abs_sub_abs_le_abs_sub (y i) (x i)]
    have hb := pow_le_pow_left₀ (abs_nonneg (y i)) hu 2
    rw [sq_abs,add_sq,sq_abs] at hb
    linarith only [hb]
  have hc : C^2 ≤ X * D := by
    simpa only [sq_abs] using sum_mul_sq_le_sq_mul_sq (range 7168) (fun i => |x i|) d
  have hm : C/7168 ≤ √(X/7168 + ε) * √(D/7168) := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [div_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    linarith only [hc,mul_nonneg he.le hd]
  apply (Real.sqrt_le_iff).2
  refine ⟨by positivity,?_⟩
  change _ ≤ (√(X/7168 + ε) + √(D/7168))^2
  rw [add_sq,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
  linarith only [hm,hs]

private theorem shifted {G : Inputs} {z : ℕ → ℝ}
    (hz : ∀ i < 7168, |z i - G.y i| ≤ G.offY i) {h : ℕ} (hi : h < 7168) :
    |value bf16 (G.gamma h) * z h / √((∑ i ∈ range 7168, z i ^ 2)/7168 + ε) - G.w h| ≤
      G.offExact h := by
  let R := √((∑ i ∈ range 7168, z i ^ 2)/7168 + ε)
  let a := value bf16 (G.gamma h)
  have hε : 0 < ε := by linarith only [epsilon_bounds.1]
  have floor (y : ℕ → ℝ) : √ε ≤ √((∑ i ∈ range 7168, y i ^ 2)/7168 + ε) :=
    Real.sqrt_le_sqrt (le_add_of_nonneg_left (by positivity))
  have hR : 0 < R := (Real.sqrt_pos.2 hε).trans_le (floor z)
  have hr : 0 < G.root := (Real.sqrt_pos.2 hε).trans_le (floor G.y)
  have hd : |G.root - R| ≤ G.offRoot := by
    have l : R ≤ G.root + G.offRoot := rms_triangle hz
    have u : G.root ≤ R + G.offRoot :=
      rms_triangle (x:=z) fun i hi => by rw [abs_sub_comm]; exact hz i hi
    exact abs_le.mpr ⟨by linarith only [l],by linarith only [u]⟩
  have hl : max √ε (G.root - G.offRoot) ≤ R :=
    max_le (floor z) (by linarith only [(abs_le.mp hd).2])
  have hm : 0 < max √ε (G.root - G.offRoot) := (Real.sqrt_pos.2 hε).trans_le (le_max_left ..)
  have hb : |z h - G.y h + G.y h * (G.root - R) / G.root| ≤
      G.offY h + |G.y h| * G.offRoot / G.root := by
    refine (abs_add_le _ _).trans (add_le_add (hz h hi) ?_)
    rw [abs_div,abs_mul,abs_of_pos hr]
    gcongr
  change |a * z h / R - a * G.y h / G.root| ≤ _
  rw [show a * z h / R - a * G.y h / G.root =
    a/R * (z h - G.y h + G.y h * (G.root - R) / G.root) by field_simp; ring,
    abs_mul,abs_div,abs_of_pos hR]
  exact mul_le_mul (div_le_div_of_nonneg_left (abs_nonneg a) hm hl) hb (abs_nonneg _)
    (div_nonneg (abs_nonneg a) hm.le)

/-- The two arithmetic clauses of Row suffice independently of any execution. -/
theorem arithmetic {G : Inputs} (hm : G.Moderate) {sum y w : ℕ → ℕ}
    (hy : ∀ h < 7168, Summed ((List.range 8).map (G.shard · h)) (sum h) ∧
      PlusHalf (sum h) (G.residual h) (y h))
    (hw : ∀ h < 7168, ∃ s, Power y s ∧ Normed s (y h) (G.gamma h) (w h)) :
    ∀ h < 7168, ((bf16.ex false (y h)).fin = true ∧ |value bf16 (y h) - G.y h| ≤ G.offY h) ∧
      (bf16.ex false (w h)).fin = true ∧ |value bf16 (w h) - G.w h| ≤ G.offW h := by
  have e (i) (hi : i < 7168) := residual hm hi (hy i hi).1 (hy i hi).2
  let z := fun i => operand (y i)
  let X := ∑ i ∈ range 7168, z i ^ 2
  have hu : X ≤ 2^115 := by
    calc
      X ≤ ∑ _i ∈ range 7168, ((2:ℝ)^51)^2 := by
        refine sum_le_sum fun i hi => ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (e i (mem_range.mp hi)).2.2.2.2 _
      _ ≤ _ := by rw [sum_const,card_range,nsmul_eq_mul]; norm_num
  intro h hi
  obtain ⟨fy,ey,-,my,mz⟩ := e h hi
  obtain ⟨s,hs,hn⟩ := hw h hi
  have he := power hs (fun i hi => ⟨(e i hi).1,(e i hi).2.2.2.1⟩) hu
  have h₀ : z h ^ 2 ≤ X := single_le_sum (fun i _ => sq_nonneg (z i)) (mem_range.mpr hi)
  obtain ⟨fw,ew⟩ := weighted he hu fy my (hm.finite h hi).2.2 (hm.room h hi).2 mz h₀ hn
  let u := value bf16 (G.gamma h) * z h / √(X/7168 + ε)
  have ex := shifted (G:=G) (z:=z) (fun i hi => (e i hi).2.2.1) hi
  refine ⟨⟨fy,ey⟩,fw,(abs_sub_le _ u _).trans ?_⟩
  unfold Inputs.offW
  linarith only [ex,ew,abs_sub_abs_le_abs_sub u (G.w h)]

end Bound

open Front
variable {S : Launches} {C : Calls} {Th Cta Clu E : Type} [Inhabited Cta]
  {host : HostProgram Clu (Option ℕ × Loc)}
  {X : Exec (ids Th Cta Clu (Option ℕ × Loc) host) E} {j r t : ℕ}

theorem close_of_row (row : Row S C X j t) (hr : r < 8)
    (unique : ∀ q < 8, ∀ x b v w, Finds S C X j q x b v → Finds S C X j q x b w → v = w) :
    Close S C X j r t := by
  intro G hg hm
  obtain ⟨sum,h⟩ := row
  obtain ⟨F,y,w,hf,ly,lw,sy,nw⟩ := h r hr
  have eq {q : ℕ} (hq : q < 8) {x : Arr} {i u v : ℕ} (hu : Number (Finds S C X j q x) i u)
      (hv : Number (Finds S C X j q x) i v) : u = v := by
    have h₀ := unique q hq x _ _ _ (hu.2 0 (by decide)) (hv.2 0 (by decide))
    have h₁ := unique q hq x _ _ _ (hu.2 1 (by decide)) (hv.2 1 (by decide))
    have := hu.1; have := hv.1
    norm_num at h₀ h₁
    omega
  refine ⟨y,w,ly,lw,Bound.arithmetic (sum:=sum) hm ?_ ?_⟩
  · intro i hi
    have he : (List.range 8).map (F.shard · i) = (List.range 8).map (G.shard · i) :=
      List.map_congr_left fun q hq => eq (List.mem_range.mp hq)
        (hf.shard q (List.mem_range.mp hq) i hi) (hg.shard q (List.mem_range.mp hq) i hi)
    rw [← he,← eq hr (hf.residual i hi) (hg.residual i hi)]
    exact sy i hi
  · intro i hi
    rw [← eq hr (hf.gamma i hi) (hg.gamma i hi)]
    exact nw i hi

#print axioms close_of_row

end Lachesis.AllReduce
