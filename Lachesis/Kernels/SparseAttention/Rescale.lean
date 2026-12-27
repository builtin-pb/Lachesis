import Kernels.SparseAttention.Transport

/-! # The factors, including the first move from the sentinel -/

namespace Lachesis.SparseAttention
open Front
open Lachesis.Float (f32)
open _root_.Real (exp log)

local notation "v[" x "]" => value f32 x

/-- An upper bound sufficient for rescaling an empty prefix. -/
private theorem any_move {x y d p : Nat} (fx : (f32.ex false x).fin = true)
    (fy : (f32.ex false y).fin = true) (hx : |v[x]| ≤ 2^101) (hy : |v[y]| ≤ 2^101)
    (hm : v[x] ≤ v[y]) (hd : G .sub [x,y] d) (he : Float.Holds .ex2 false [d] p) :
    (f32.ex false p).fin = true ∧ |v[p]| ≤ 1.001 := by
  have hb : |v[x]-v[y]| ≤ 2^120 := by linarith only [abs_sub v[x] v[y],hx,hy]
  obtain ⟨fd,rd⟩ := Float.f32_sub hd fx fy hb
  change |v[d]-(v[x]-v[y])| ≤ max (|v[x]-v[y]| / 2^24) (1/2^150) at rd
  rw [abs_of_nonpos (sub_nonpos.mpr hm)] at rd
  have hu : v[d] ≤ 0.00001 := by
    rcases max_choice (-(v[x]-v[y]) / 2^24) (1/2^150) with a|a <;>
      rw [a] at rd <;> linarith only [hm,(abs_le.mp rd).2]
  obtain ⟨fp,rp⟩ := ex2_error he fd (hu.trans (by norm_num))
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)] at rp
  have log' : log 2 ≤ 1 := by linarith only [(abs_le.mp Real.log_two_near_10).2]
  have bound : log 2 * v[d] ≤ 0.00001 :=
    (mul_le_mul_of_nonneg_left hu (Real.log_pos (by norm_num : (1:ℝ) < 2)).le).trans
      (by linarith only [log'])
  have ex : exp (log 2 * v[d]) ≤ 1.0001 := by
    have a := Real.add_one_le_exp (-(log 2 * v[d]))
    rw [Real.exp_neg] at a
    have b := (le_inv_comm₀ (by norm_num : (0:ℝ) < 0.99999) (Real.exp_pos (log 2*v[d]))).mp
      (show 0.99999 ≤ (exp (log 2 * v[d]))⁻¹ by linarith only [a,bound])
    exact b.trans (by norm_num)
  refine ⟨fp,abs_le.mpr ⟨?_,?_⟩⟩ <;>
    linarith only [ex, Real.exp_pos (log 2 * v[d]), (abs_le.mp rp).1, (abs_le.mp rp).2]

namespace Estimate
variable {k : KLaunch} {d : KDecoded} {r g h t b : Nat} {w : Row} {α T : ℝ}
variable (H : Estimate k d r g h w α T)
include H

theorem rescale (ht : t < tiles k r) (hb : b < 2) :
    let p := (w.lane t b h).factor
    (f32.ex false p).fin = true ∧ |v[p]| ≤ 1.001 ∧
    (¬ w.moves t b → p = one) ∧
    (0 < t → w.scale h t ≤ w.scale h (t-1) ∧
      (running (keyWeight k d r (32*g+h) α) t ≠ 0 →
        |v[p] - w.scale h t / w.scale h (t-1)| ≤
          (0.0000001*T + 0.000001) * (w.scale h t / w.scale h (t-1)) + 1/2^145)) := by
  intro p
  let x := w.lane t b h
  let old := w.before t b h
  have hc := (H.row.center H.run ht hb H.head).2
  have ho := (H.old_input ht hb).2
  have mono : v[old] ≤ v[x.center] := (H.advance ht hb).1
  have ratio (pt : 0 < t) : w.scale h t / w.scale h (t-1) = exp ((v[old]-v[x.center])*log 2) := by
    rw [H.scale_eq ht hb,H.scale_eq (by omega : t-1 < tiles k r) hb, ← Real.exp_sub]
    unfold old Row.before x
    rw [ite_eq_right pt.ne']
    congr 1; ring
  have a := (H.run.1 t ht b hb h H.head).2.2.2.2.2.1
  split at a
  next hm =>
    obtain ⟨_,d,hd,hp⟩ := a
    have any := any_move ho hc ((H.before_history ht hb).bound H.size.2.1)
      ((H.history ht hb).bound H.size.2.1) mono hd hp
    refine ⟨any.1,any.2,fun x => False.elim (x hm),fun pt => ⟨?_,fun hprev => ?_⟩⟩
    · have pos : 0 < w.scale h (t-1) := Real.exp_pos _
      rw [← div_le_one pos,ratio pt,Real.exp_le_one_iff]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr mono) (Real.log_pos (by norm_num)).le
    · have active : ∀ u < tiles k r, u+1 = t →
          |v[(w.lane u b h).center]| ≤ 1.001*T + 0.0001 := by
        intro u hu e
        exact (H.anchored hu hb (by rwa [e])).2.1
      have u : |v[old]| ≤ 1.001*T + 0.0001 := by
        unfold old Row.before; rw [ite_eq_right pt.ne']; exact active _ (by omega) (by omega)
      have v : |v[x.center]| ≤ 1.001*T + 0.0001 := by
        rcases H.history ht hb with ⟨-,hc',_⟩|⟨-,anc⟩
        · have lo := (abs_le.mp u).1
          change (w.lane t b h).center = _ at hc'
          unfold x at mono; rw [hc'] at mono
          linarith only [lo,mono,sentinel.2,H.size.2.1]
        exact anc.1
      rw [ratio pt]
      exact (factor_error H.size.1 H.size.2.1 ho hc u v mono hd hp).2.2
  next hm =>
    have hc' : x.center = old := a.1
    have hp : p = one := a.2
    refine ⟨by rw [hp]; rfl,?_,fun _ => hp,fun pt => ?_⟩
    · rw [hp,show v[one] = 1 from Float.f32_one]; norm_num
    have same : w.scale h t / w.scale h (t-1) = 1 := by rw [ratio pt,hc',sub_self,zero_mul,Real.exp_zero]
    refine ⟨(div_le_one (by exact Real.exp_pos _ : 0 < w.scale h (t-1))).mp same.le,fun _ => ?_⟩
    rw [hp,show v[one] = 1 from Float.f32_one,same,sub_self,abs_zero]
    linarith only [H.size.1]

end Estimate
end Lachesis.SparseAttention
