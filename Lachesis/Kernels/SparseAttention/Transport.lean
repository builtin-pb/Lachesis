import Kernels.SparseAttention.History
import Kernels.SparseAttention.Sums

/-! # From the common centre to a shifted softmax

Use the error of each exponential at its own arguments. Before the first
live tile only the finiteness and magnitude of a factor matter. This
avoids charging relative error for a jump from the finite sentinel. -/

namespace Lachesis.SparseAttention
open Front
open Lachesis.Float (f32)
open Finset (range)
open _root_.Real (exp log)

set_option maxRecDepth 4096
local notation "v[" x "]" => value f32 x

namespace Estimate
variable {k : KLaunch} {d : KDecoded} {r g h t b : Nat} {w : Row} {α T : ℝ}

theorem mass_nonneg (k : KLaunch) (d : KDecoded) (r h : Nat) (a : ℝ) (t j : Nat) :
    0 ≤ keyWeight k d r h a t j := by
  unfold keyWeight weight
  split <;> positivity

variable (H : Estimate k d r g h w α T)
include H

theorem scale_eq (ht : t < tiles k r) (hb : b < 2) :
    w.scale h t = exp (-(v[(w.lane t b h).center] * log 2)) := by
  rcases (by omega : b = 0 ∨ b = 1) with rfl|rfl
  · rfl
  · unfold Row.scale; rw [H.row.centers H.run ht h H.head]

theorem weighted (ht : t < tiles k r) (j : Nat) (hj : j < 64) :
    let Z := keyWeight k d r (32*g+h) α t j * w.scale h t
    let p := (w.lane t (j/32) h).power (j%32)
    (f32.ex false p).fin = true ∧ |v[p]| ≤ 100 ∧ Z ≤ 100 ∧
      |v[p] - Z| ≤ (0.000010*T + 0.0000015)*Z + 1/2^145 := by
  let b := j/32
  let i := j%32
  have hb : b < 2 := by unfold b; omega
  have hi : i < 32 := Nat.mod_lt _ (by decide)
  have e : 32*b+i = j := by unfold b i; omega
  have a := H.run.1 t ht b hb h H.head
  obtain ⟨z,hz,pow⟩ := a.2.2.2.2.2.2.1
  obtain ⟨x,hx,he,-⟩ := pow i hi
  have c := H.row.center H.run ht hb H.head
  dsimp only
  rw [H.scale_eq ht hb]
  cases hsel : selected k r (64*t+(32*b+i)) with
  | false =>
    rw [H.row.masked H.run ht hb H.head hi hsel] at hx
    obtain rfl := Float.f32_fma_masked hx H.row.1 (hz.negate c.1 c.2).1
    have e0 : (w.lane t b h).power i = 0 := he.2
    rw [e] at hsel
    unfold b i at e0
    simp only [keyWeight,hsel,Bool.false_eq_true,↓reduceIte,zero_mul,e0]
    refine ⟨rfl,?_,by norm_num,?_⟩ <;>
      rw [show v[0] = 0 from Float.f32_zero] <;> norm_num
  | true =>
    obtain ⟨fx,hd,-,herr⟩ := H.score ht hb hi hsel
    obtain ⟨fb,hu⟩ := H.included ht hb hi hsel
    have past := H.before_history ht hb
    have near := H.nearby ht hb fb (past.bound H.size.2.1)
    have center := H.history ht hb
    have anc := center.resolve_left (fun h0 => Bool.noConfusion
      ((h0.2.2 t (by omega) (32*b+i) (by omega)).symm.trans hsel))
    have bound : v[(w.lane t b h).score i]*v[scale2 k]-v[(w.lane t b h).center] ≤ 6.5 := by
      rw [mul_comm]; linarith only [hu,near]
    have a := initial_power H.size.1 H.size.2.1 fx c.2 c.1 H.row.1 hd H.near herr anc.2.1 bound hz hx he
    dsimp only at a
    rw [e] at hsel a
    rw [keyWeight,ite_eq_left hsel,weight,← Real.exp_add,← sub_eq_add_neg]
    exact a

theorem base (hne : kept k r ≠ ∅) :
    0.95 ≤ running (keyWeight k d r (32*g+h) α) (tiles k r) * w.scale h (tiles k r - 1) := by
  have ht : tiles k r - 1 < tiles k r := by have := two_le_tiles k r; omega
  have u : tiles k r - 1 + 1 = tiles k r := by omega
  have a := H.anchored ht (by decide : 0 < 2) (by rw [u]; exact (running_pos hne).ne')
  obtain ⟨i,hi,j,hj,lower⟩ := a.2.2
  refine lower.trans (mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le)
  unfold running
  apply le_trans _ (Finset.single_le_sum (fun t _ => Finset.sum_nonneg fun p _ => mass_nonneg ..)
    (Finset.mem_range.mpr (by omega : i < tiles k r)))
  exact Finset.single_le_sum (fun l _ => mass_nonneg ..) (Finset.mem_range.mpr hj)

end Estimate
end Lachesis.SparseAttention
