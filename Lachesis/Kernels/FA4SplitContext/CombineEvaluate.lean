import Kernels.FA4SplitContext.CombineRestore
import Kernels.FA4SplitContext.CombineLogarithm

/-! # The real arithmetic consequence of the decoded combine instructions -/

namespace Lachesis.FA4SplitContext.Combine
set_option maxRecDepth 4096
open Front Finset
open FA4Causal (value Half)
open Lachesis.Float (f32)
local notation "v[" x "]" => value f32 x
variable {c : Call} {p f a : Launched} {b d u e l w x y : Nat} {κ B Z M : ℝ} {R : Replies}
    {P V : Nat → ℝ} {L : Type} {D : Inputs L}

theorem evaluate (H : Host c p f a) (hb : b < c.batch)
    (pos : 0 < Z) (p0 : ∀ j, 0 ≤ P j) (one : ∑ j ∈ range (c.nk b), P j = 1)
    (hm : 1/2^104 ≤ M) (hM : M ≤ 2^15)
    (hB : 1 ≤ B) (hB' : B ≤ 1024) (hk : 0 ≤ κ) (hu : κ ≤ 1024)
    (h : Pieces c b R (fun s => channel (D.lo s) (D.hi s) e) P V B κ M Z)
    (scale : ∀ s, D.weight s = R.weight s%2^32)
    (all : ∀ i < 32, Contributions R (c.count b) i)
    (res : Result (R.padded (c.count b)) R.max R.sums 0 l w)
    (out : Rounded D (R.trips (c.count b)) x y) :
    ∃ (W : ℝ) (n : Nat), 0 ≤ κ ∧ |W-1| ≤ Error.mass B κ ∧
      (f32.ex false n).fin ∧ |v[n]| ≤ 2^127 ∧ Half n (component x y e) ∧
      |v[n] * W - ∑ j ∈ range (c.nk b), P j * V j| ≤
        Error.numerator B κ (c.count b) * (∑ j ∈ range (c.nk b), P j * |V j|) + 2.8 * B/2^24*M ∧
      (f32.ex false (l%2^32)).fin ∧ |v[l%2^32] - (Real.log Z + Real.log W)| ≤
        (180 + 2*κ + 3*|Real.log Z|)/2^24 := by
  have logs := h.logs H
  obtain ⟨A,g⟩ := logs.ex_center all
  obtain ⟨wp,eq,correct⟩ := g.rescale logs pos
  have mw := h.mass H hb one hk
  obtain ⟨upper,small⟩ := mass_range hB' hu wp mw
  have log := log_accuracy hk hu logs g all res eq small (g.logZ logs hu eq small)
  rw [logs.visited] at out
  obtain ⟨v1,v2,acc,half⟩ := out.scalar logs.pos e
  have good := accumulation (Q:=fun s => term R (c.count b) A s / totalMass R (c.count b) A)
    (e:=e) hu logs.small hm hM (by
      intro i hi
      refine ⟨by rw [scale]; exact Nat.mod_lt _ (by decide),?_,(h i hi).out_fin,(h i hi).out_bound⟩
      have lim : i < 32 := hi.trans_le (logs.small.trans (by decide))
      obtain ⟨_,_,_,set⟩ := (all i lim).weight
      have fit : R.weight i < 2^32 := by rw [set]; exact Nat.mod_lt _ (by decide)
      rw [scale,Nat.mod_eq_of_lt fit]
      exact weight_accuracy hk hu logs g all hi) acc le_rfl
  exact ⟨_,_,hk,mw,good.finite,(good.small hu logs.small hm hM).trans (by norm_num),half,
    h.numerator H hb pos p0 one (by linarith only [hm]) hB hB' hk hu good wp upper correct,log⟩

end Lachesis.FA4SplitContext.Combine
