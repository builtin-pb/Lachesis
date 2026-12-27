import Kernels.SparseAttention.Weights

/-! # A lower bound from the key that supplied the centre

A lane whose peak lies more than six above its old centre forces its
whole warp to move. If the centre changes, it is exactly the rounded
scaled score at a selected position. In particular the last centre
witnesses a positive lower bound on the final shifted mass. -/

namespace Lachesis.SparseAttention
open Front
open Lachesis.Float (f32 MaxInput)
open Finset (range)
open _root_.Real (exp log)
noncomputable section

set_option maxRecDepth 4096
local notation "v[" x "]" => value f32 x

/-- The unscaled weight of one position, after centering at a
rounded scaled score for that same position. -/
private theorem anchor_lower {T D α s x c : ℝ}
    (hu : T ≤ 1024) (hs : 0 ≤ s) (hD : |s*D| ≤ T) (hα : |α-log 2*s| ≤ s/2^20)
    (he : |s*x-s*D| ≤ 181/2^24*T+1/2^124) (hc : |c-s*x| ≤ 0.0001) :
    0.95 ≤ exp (α*D) * exp (-(c * log 2)) := by
  have e : |(α-log 2*s)*D| ≤ T/2^20 := by
    rw [abs_mul]
    refine (mul_le_mul_of_nonneg_right hα (abs_nonneg D)).trans ?_
    rw [div_mul_eq_mul_div]
    rw [abs_mul,abs_of_nonneg hs] at hD
    exact div_le_div_of_nonneg_right hD (by norm_num)
  have c' : |c-s*D| ≤ 0.02 := by
    refine (abs_sub_le c (s*x) (s*D)).trans ?_
    linarith only [hc,he,hu]
  have log' : |log 2| ≤ 1 := by
    have h := abs_le.mp Real.log_two_near_10
    exact abs_le.mpr ⟨by linarith only [h.1],by linarith only [h.2]⟩
  have e' : |(c-s*D)*log 2| ≤ 0.02 := by
    rw [abs_mul]; exact (mul_le_of_le_one_right (abs_nonneg _) log').trans c'
  rw [← Real.exp_add]
  apply le_trans _ (Real.add_one_le_exp _)
  linarith only [(abs_le.mp e).1, (abs_le.mp e').2, hu]

/-- The comparison is made on the rounded change. When it did not
trigger, bound the exact change, including near the threshold. -/
theorem within {x y r : Nat} (hx : (f32.ex false x).fin = true)
    (hy : (f32.ex false y).fin = true) (hb : |v[x]-v[y]| ≤ 2^120)
    (hr : G .sub [x,y] r)
    (h : cmp ⟨false,false,true,false⟩ r 0x40c00000 ≠ true) :
    v[x] ≤ v[y] + 6.1 := by
  obtain ⟨fr,er⟩ := Float.f32_sub hr hx hy hb
  have hv : v[0x40c00000] = 6 := by
    norm_num [value, Float.Ex.toRat, show f32.ex false 0x40c00000 = .num false 12582912 1 (-21) from rfl]
  have u : v[r] ≤ 6 := by
    by_contra! e
    rw [← hv] at e
    apply h
    unfold cmp
    unfold value at e
    rw [Float.f32_cmp fr (y := 0x40c00000) rfl,compare_gt_iff_gt.mpr e]
    rfl
  by_contra! e
  change |v[r]-(v[x]-v[y])| ≤ max (|v[x]-v[y]| / 2^24) (1/2^150) at er
  rw [abs_of_pos (by linarith only [e] : 0 < v[x]-v[y])] at er
  rcases max_choice ( (v[x]-v[y]) / 2^24) (1/2^150) with a|a <;>
    rw [a] at er <;> linarith only [u,e,(abs_le.mp er).1]

namespace Estimate
variable {k : KLaunch} {d : KDecoded} {r g h t b i : Nat} {w : Row} {α T : ℝ}

/-- A selected key of a finished tile supports this centre. -/
def Anchor (k : KLaunch) (d : KDecoded) (r h n : Nat) (α T : ℝ) (c : Nat) : Prop :=
  |v[c]| ≤ 1.001*T + 0.0001 ∧
  ∃ t < n, ∃ j < 64, 0.95 ≤ keyWeight k d r h α t j * exp (-(v[c]*log 2))

variable (H : Estimate k d r g h w α T)
include H

theorem peak_anchor (ht : t < tiles k r) (hb : b < 2)
    (hf : (f32.ex false (w.lane t b h).peak).fin = true) :
    Anchor k d r (32*g+h) (t+1) α T (w.lane t b h).peak := by
  obtain ⟨u,i,hi,hsel,hc⟩ := (H.peak ht hb).1 hf
  refine ⟨u,t,by omega,32*b+i,by omega,?_⟩
  rw [keyWeight,ite_eq_left hsel,weight]
  obtain ⟨-,hd,-,he⟩ := H.score ht hb hi hsel
  exact anchor_lower H.size.2.1 (Float.f32_pos H.row.1).2.le hd H.near he hc

theorem both_anchor (ht : t < tiles k r) (hb : b < 2)
    (hf : (f32.ex false (w.lane t b h).both).fin = true) :
    Anchor k d r (32*g+h) (t+1) α T (w.lane t b h).both := by
  have a := (H.run.1 t ht b hb h H.head).2.2.1.maximum (H.row.peak H.run ht hb H.head)
    (H.row.peak H.run ht (by omega) H.head)
  rcases a.2.1 with e|e <;> rw [e] at hf ⊢ <;> exact H.peak_anchor ht (by omega) hf

end Estimate
end
end Lachesis.SparseAttention
