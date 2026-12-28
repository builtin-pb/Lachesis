import Kernels.FA4SplitContext.PartialPeak
import Kernels.FA4SplitContext.PartialUpdate
import Kernels.FA4SplitContext.PartialBlock
import Kernels.FA4SplitContext.PartialCurrent

/-! # One complete forward iteration

Instantiate the preceding suffix at the same future reference, with
its factor product extended by this iteration's rescale. Both matrix
and log reductions use the same clipped interval. -/

namespace Lachesis.FA4SplitContext.Partial
set_option maxRecDepth 4096
open Finset
open FA4Causal (G Opens Moves Weighs Rescaled value value_zero)
open FA4Causal.Near (Transport)
open Lachesis.Float (bf16 f32)
local notation "v[" x "]" => value f32 x
local notation "b[" x "]" => value bf16 x
variable {B z κ M l o α : ℝ} {s n b r c d a old q y C μ w : Nat}
  {t : Nat → ℝ} {V x p h : Nat → Nat}

theorem advance (sz : Size B κ M) (hz : 0 ≤ z) (hu : z+1 ≤ B)
    (values : ∀ i < 64, (bf16.ex false (V (b+i))).fin ∧ |b[V (b+i)]| ≤ M)
    (peak : Peak s n b t κ x r c)
    (probs : ∀ i < 64, Probability κ (v[s]*v[r]) (unscaled t n (b+i)) (p i) (h i))
    (step : Update M (α*l) (α*o) (∑ i ∈ range 64, v[p i])
      (∑ i ∈ range 64, b[h i] * |b[V (b+i)]|) (∑ i ∈ range 64, b[h i] * b[V (b+i)]) d a)
    (prior : ∀ u ρ, |u| ≤ κ → Transport (u-v[s]*v[r]) ρ →
      Against t V n (b+64) u z κ M (ρ*α*l) (ρ*α*o)) :
    After t V s n b (z+1) κ M r d a := by
  refine ⟨peak.score,peak.kept,step.sum,step.out,?_⟩
  intro u ρ bound future
  have part := block (t:=fun i => unscaled t n (b+i)/(2:ℝ)^u)
    (P:=fun i => v[p i]) (H:=fun i => b[h i]) (v:=fun i => b[V (b+i)])
    sz.nonneg sz.small (by linarith only [sz.floor] : 0 ≤ M) future
    (fun i _ => div_nonneg (unscaled_nonneg _ _ _) (by positivity))
    (fun i hi => (probs i hi).bounded) (fun i hi => (values i hi).2)
    (fun i hi => (probs i hi).transported _ _ bound future)
    (fun i hi => (probs i hi).converted sz.nonneg (unscaled_nonneg _ _ _) bound future)
  have ext := step.accumulate sz hz hu future.nonneg future.le (prior u ρ bound future) part
  rw [interval_mass,interval_value t (fun i => |b[V i]|),interval_value t (fun i => b[V i])] at ext
  exact ext

theorem first (sz : Size B κ M) (pos : (f32.ex false s).pos) (active : b < n)
    (last : n ≤ b+64)
    (values : ∀ i < 64, (bf16.ex false (V (b+i))).fin ∧ |b[V (b+i)]| ≤ M)
    (keys : Keyed s n b t κ x)
    (op : Opens s (twice x) r c) (weights : ∀ i < 64, Weighs s c (x i) (p i) (h i))
    (sum : Summed none p d) (pv : Products 4 h (fun i => V (b+i)) 0 a) :
    After t V s n b 1 κ M r d a := by
  have peak := keys.first pos active op
  have probs := peak.weights keys pos sz.nonneg sz.small weights
  have step := update (l:=1*0) (n:=1*0) sz.floor sz.height probs values sum
    ⟨fun _ => mul_zero _,nofun⟩ pv
    ⟨rfl,by rw [value_zero,abs_zero]; positivity,by
      rw [value_zero,mul_zero,sub_self,abs_zero]
      linarith only [sz.floor]⟩
  rw [show (1:ℝ) = 0+1 by norm_num]
  refine advance (z:=0) (α:=1) (l:=0) (o:=0) sz le_rfl (by simpa using sz.blocks)
    values peak probs step ?_
  intro u ρ _ _
  simpa only [Against,Ico_eq_empty_of_le last,sum_empty,mul_zero] using
    (Acc.empty κ M)

theorem next (sz : Size B κ M) (pos : (f32.ex false s).pos)
    (hz : 0 ≤ z) (hu : z+1 ≤ B)
    (prev : After t V s n (b+64) z κ M old q y)
    (values : ∀ i < 64, (bf16.ex false (V (b+i))).fin ∧ |b[V (b+i)]| ≤ M)
    (keys : Keyed s n b t κ x)
    (op : Moves s (twice x) old r μ c) (weights : ∀ i < 64, Weighs s c (x i) (p i) (h i))
    (mul : G .mul [q,μ] w) (sum : Summed (some w) p d)
    (correct : Rescaled μ y C) (pv : Products 4 h (fun i => V (b+i)) C a) :
    After t V s n b (z+1) κ M r d a := by
  obtain ⟨peak,factor,move⟩ := keys.next pos sz.small prev op
  have probs := peak.weights keys pos sz.nonneg sz.small weights
  have cur := prev.current sz (by linarith only [hu])
  have step := update (l:=max v[μ] 0*v[q]) sz.floor sz.height probs values sum
    ⟨nofun,fun _ eq => by cases eq; exact cur.seed factor mul⟩ pv (cur.corrected factor correct)
  refine advance sz hz hu values peak probs step ?_
  intro u ρ bound future
  have ext := future.prepend move
  rw [show v[s]*v[r]-v[s]*v[old]+(u-v[s]*v[r]) = u-v[s]*v[old] by ring] at ext
  exact prev.later u _ bound ext

end Lachesis.FA4SplitContext.Partial
