import Kernels.SparseAttention.Rescale
import Kernels.SparseAttention.Total
import Kernels.SparseAttention.Product
import Kernels.SparseAttention.Finish
import Kernels.SparseAttention.Empty

/-! # From the physical row to real sparse attention

Every term in the two error estimates carries the same final change
of scale. Cancel it in the quotient and take it out of the logarithm.
An empty row follows its own branch, with no logarithm of a zero mass. -/

namespace Lachesis.SparseAttention
open Front
open Lachesis.Float (f32 bf16)
variable {k : KLaunch} {d : KDecoded} {r g h e : Nat} {w : Row} {α T : ℝ}
set_option maxRecDepth 4096

theorem Estimate.online (H : Estimate k d r g h w α T) (hr : r < rows k)
    (hne : kept k r ≠ ∅) :
    Online w (tiles k r) h T (keyWeight k d r (32*g+h) α) (w.scale h) where
  tiles := ⟨two_le_tiles k r, H.setup.tiles_le hr⟩
  size := ⟨H.size.1,H.size.2.1⟩
  positive _ _ := Real.exp_pos _
  weight t ht j hj := ⟨mass_nonneg _ _ _ _ _ _ _, (H.weighted ht j hj).2.2.1⟩
  power t ht j hj := by
    obtain ⟨f,b,_,err⟩ := H.weighted ht j hj
    exact ⟨f,b,err⟩
  factor _ ht _ hb := H.rescale ht hb
  base := H.base hne

private theorem Estimate.result (H : Estimate k d r g h w α T) (hr : r < rows k)
    (hne : kept k r ≠ ∅) (he : e < 512) {m : ℝ} (hm : 1/2^100 ≤ m)
    (hv : ∀ i ∈ kept k r, |value bf16 (cache k d (slot k r i) e)| ≤ m) :
    (bf16.ex false (w.out h e)).fin ∧ (f32.ex false (w.lse h)).fin ∧
    |value f32 (w.lse h) - Real.log (mass k d r α (32*g+h))| ≤ 1/2^11 + T/2^15 ∧
    |value bf16 (w.out h e) - mean k d r α (32*g+h) e id| ≤
      (9/2^10 + T/2^14)*mean k d r α (32*g+h) e abs + m/2^11 := by
  have o := H.online hr hne
  have ht : tiles k r - 1 < tiles k r := by have := o.tiles.1; omega
  have ha (b) (hb : b < 2) := H.anchored ht hb (by
    rw [show tiles k r - 1 + 1 = tiles k r by omega]
    exact (running_pos hne).ne')
  have top (b) (hb : b < 2) : (w.lane (tiles k r - 1) b h).top ≠ negInf := by
    intro hn
    have := (ha b hb).1
    rw [hn] at this
    exact Bool.false_ne_true this
  refine H.run.finish (a := α) H.head he hne H.size hm hv ?_ ?_
  · have den := o.denominator (fun t ht b hb =>
      (H.run.1 t ht b hb h H.head).2.2.2.2.2.2.2) top (fun b hb =>
      (H.run.2.2 b hb h H.head).1)
    intro b hb x u Z
    have bd := (ha b hb).2.1
    have base := o.base
    have err := den b hb
    dsimp only at err
    rw [running_mass,H.scale_eq ht hb] at base err
    exact ⟨top b hb,(H.row.center H.run ht hb H.head).2,
      bd.trans (by linarith [H.size.2.1]),le_trans (by norm_num) base,err⟩
  · have logi := H.row.logical H.run (lt_trans H.setup.pool_lt (by decide))
    have num := o.numerator logi H.head he hm (H.row.logical_values he hm hv)
    dsimp only at num
    have q := running_mean k d r (32*g+h) e α id
    simp only [id] at q
    rw [q,running_mean k d r (32*g+h) e α abs,running_mass,
      H.scale_eq ht (by omega : e/128%2 < 2)] at num
    intro t x Z p
    refine ⟨num.1,num.2.1,?_⟩
    unfold Z x t
    rw [add_mul]
    simpa only [mul_assoc] using num.2.2

theorem Ordinary.close (a : Ordinary k d r g) (hs : Setup k d) (hr : r < rows k)
    (c : Computes k d r g false w) (hh : h < 32) (he : e < 512) :
    Close k d r (32*g+h) e (w.out h e) (w.lse h) := by
  unfold Close
  split
  · next empty => exact a.empty_result c empty hh he
  next hne =>
    intro α hα T hT
    have H : Estimate k d r g h w α T := ⟨hs,a,c,hh,hα,hT⟩
    obtain ⟨fo,fl,hl,_⟩ := H.result hr hne he (m := 2^16) (by norm_num)
      (fun i hi => (a.2.2.2.2 i (by have := mem_tiles hi; omega) e (by omega)).2)
    exact ⟨fo,fl,hl,fun _ hm hv => (H.result hr hne he hm hv).2.2.2⟩

#print axioms Ordinary.close
end Lachesis.SparseAttention
