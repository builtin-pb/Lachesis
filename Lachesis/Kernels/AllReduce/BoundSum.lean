import Kernels.AllReduce.BoundRound

/-! # The rank sum and residual -/

namespace Lachesis.AllReduce.Bound
open Lachesis.Float Lachesis.Adam Finset
open Inputs (value)
set_option maxRecDepth 4096

theorem sum_list (f : ℕ → ℝ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ i ∈ range n, f i := by
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]

theorem sum_abs_list (f : ℕ → ℝ) (vs : List ℕ) :
    |(vs.map f).sum| ≤ (vs.map (fun v => |f v|)).sum := by
  induction vs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons]
    exact (abs_add_le _ _).trans (add_le_add le_rfl ih)

/-- One charge for each addition, against the total size of the summands. -/
private theorem added {vs : List ℕ} {s : ℕ} {B : ℝ}
    (h : Added vs s) (hn : vs.length ≤ 8)
    (hf : ∀ v ∈ vs, (bf16.ex false v).fin = true)
    (hs : (vs.map (fun v => |value bf16 v|)).sum ≤ B) (hb : B ≤ 2^50) :
    (f32.ex false s).fin = true ∧
    |real32 s - (vs.map (value bf16)).sum| ≤ vs.length * (1.05 * B / 2^24 + 6.1 / 2^126) := by
  induction h with
  | nil => exact ⟨zero.1,by simp [zero.2]⟩
  | @snoc vs v s a t _ hw hp ih =>
    simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add,
      List.map_append,List.map_cons,List.map_nil,List.sum_append,List.sum_cons,List.sum_nil,add_zero] at hn hs ⊢
    have h₀ := sum_abs_list (value bf16) vs
    have h₁ := abs_nonneg (vs.map (value bf16)).sum
    have h₂ := abs_nonneg (value bf16 v)
    obtain ⟨fs,es⟩ := ih (by omega) (fun x hx => hf x (by simp [hx])) (by linarith only [hs,h₂])
    obtain ⟨fa,ea,-⟩ := wide hw (hf v (by simp)) (by linarith only [hs,hb,h₀,h₁])
    have eh := abs_sub_abs_le_abs_sub (real32 s) (vs.map (value bf16)).sum
    have cost : 0 ≤ 1.05 * B / 2^24 + 6.1 / 2^126 := by linarith only [hs,h₀,h₁,h₂]
    have cap := mul_le_mul_of_nonneg_right (show (vs.length : ℝ) ≤ 8 by exact_mod_cast (show vs.length ≤ 8 by omega)) cost
    have em := abs_add_le (real32 a) (real32 s)
    rw [ea] at em
    have e : |real32 a + real32 s| ≤ B + 8 * (1.05 * B / 2^24 + 6.1 / 2^126) := by
      rw [ea]; linarith only [hs,h₀,es,eh,cap,em]
    obtain ⟨ft,et⟩ := add hp fa fs (by linarith only [hb,e])
    refine ⟨ft,(abs_sub_le _ (real32 a + real32 s) _).trans ?_⟩
    rw [show real32 a + real32 s - ((vs.map (value bf16)).sum + value bf16 v) =
      real32 s - (vs.map (value bf16)).sum by rw [ea]; ring,Nat.cast_add,Nat.cast_one]
    linarith only [e,es,et,hs,h₀,h₁,h₂]

private theorem summed {G : Inputs} {h v : ℕ} (hm : G.Moderate) (hi : h < 7168)
    (hs : Summed ((List.range 8).map (G.shard · h)) v) :
    (bf16.ex false v).fin = true ∧
    |value bf16 v - ∑ q ∈ range 8, value bf16 (G.shard q h)| ≤ G.offSum h - 1/2^126 := by
  obtain ⟨s,t,a,ha,hp,hn,rfl⟩ := hs
  have hb := (hm.room h hi).1
  have hf := (hm.finite h hi).1
  let vs := ((List.range 8).map (G.shard · h)).map sent
  let Y := ∑ q ∈ range 8, value bf16 (G.shard q h)
  have hl : vs.length = 8 := by simp [vs]
  have hv : ∀ v ∈ vs, (bf16.ex false v).fin = true := by
    simp only [vs,List.forall_mem_map,List.mem_range]
    exact fun q hq => (sent_eq (hf q hq)).1
  have eq : vs.map (value bf16) = (List.range 8).map (fun q => value bf16 (G.shard q h)) := by
    unfold vs; rw [List.map_map,List.map_map]
    exact List.map_congr_left fun q hq => (sent_eq (hf q (List.mem_range.mp hq))).2
  have eabs : (vs.map (fun x => |value bf16 x|)).sum = G.bulk h := by
    change (vs.map (abs ∘ value bf16)).sum = G.bulk h
    rw [← List.map_map (f:=value bf16) (g:=abs)]
    rw [eq,List.map_map,sum_list]
    rfl
  have em : |Y| ≤ G.bulk h := by
    unfold Inputs.bulk
    exact abs_sum_le_sum_abs _ _
  have ho := abs_nonneg Y
  have room : G.bulk h ≤ 2^50 := by linarith only [hb,abs_nonneg (value bf16 (G.residual h))]
  obtain ⟨fs,es⟩ := added ha hl.le hv eabs.le room
  change |real32 s - (vs.map (value bf16)).sum| ≤ (vs.length : ℝ) * _ at es
  rw [eq,sum_list,hl,Nat.cast_ofNat] at es
  have eb := abs_sub_abs_le_abs_sub (real32 s) Y
  obtain ⟨ft,et⟩ := add hp fs zero.1 (by rw [zero.2,add_zero]; linarith only [em,es,eb,room])
  rw [zero.2,add_zero] at et
  have ed := abs_sub_abs_le_abs_sub (real32 t) (real32 s)
  obtain ⟨fa,ea⟩ := narrow hn ft (by linarith only [em,es,et,eb,ed,room])
  obtain ⟨fv,ev⟩ := sent_eq fa
  rw [ev]
  refine ⟨fv,(abs_sub_le _ (real32 t) _).trans ?_⟩
  unfold Inputs.offSum
  linarith only [ea,abs_sub_le (real32 t) (real32 s) Y,et,ed,eb,es,em,ho]

/-- The stored number and the FTZ operand each obey the same bound. -/
theorem residual {G : Inputs} {h v y : ℕ} (hm : G.Moderate) (hi : h < 7168)
    (hs : Summed ((List.range 8).map (G.shard · h)) v) (hp : PlusHalf v (G.residual h) y) :
    (bf16.ex false y).fin = true ∧ |value bf16 y - G.y h| ≤ G.offY h ∧
    |operand y - G.y h| ≤ G.offY h ∧ |value bf16 y| ≤ 2^51 ∧ |operand y| ≤ 2^51 := by
  obtain ⟨fv,ev⟩ := summed hm hi hs
  let Y := ∑ q ∈ range 8, value bf16 (G.shard q h)
  let z := value bf16 v + value bf16 (G.residual h)
  have hb := (hm.room h hi).1
  have em : |Y| ≤ G.bulk h := by unfold Inputs.bulk; exact abs_sum_le_sum_abs _ _
  have hr := abs_nonneg (value bf16 (G.residual h))
  have es : G.offSum h ≤ 2^43 := by unfold Inputs.offSum; linarith only [em,hb,hr]
  have ey : |G.y h| ≤ 2^50 :=
    (abs_add_le Y _).trans (by linarith only [em,hb])
  have ez : |z - G.y h| ≤ G.offSum h - 1/2^126 := by
    rw [Inputs.y,show z = _ + _ from rfl,add_sub_add_right_eq_sub]; exact ev
  have h₁ := abs_sub_abs_le_abs_sub z (G.y h)
  have h₂ : |z| ≤ 2^50 + 2^43 := by linarith only [ey,ez,h₁,es]
  obtain ⟨fy,er⟩ := plus_half hp fv (hm.finite h hi).2.1 (by linarith only [h₂])
  have e : |value bf16 y - G.y h| ≤ G.offY h - 1/2^126 := by
    refine (abs_sub_le _ z _).trans ?_
    unfold Inputs.offY
    linarith only [h₁,ez,er]
  have m := abs_sub_abs_le_abs_sub (value bf16 y) (G.y h)
  have my : |value bf16 y| ≤ 2^50 + 2^45 := by
    unfold Inputs.offY at e
    linarith only [e,m,es,ey]
  have eo := operand_near fy (by linarith only [my])
  refine ⟨fy,by linarith only [e],(abs_sub_le _ (value bf16 y) _).trans ?_,by linarith only [my],?_⟩
  · linarith only [eo,e]
  · linarith only [my,eo,abs_sub_abs_le_abs_sub (operand y) (value bf16 y)]

end Lachesis.AllReduce.Bound
