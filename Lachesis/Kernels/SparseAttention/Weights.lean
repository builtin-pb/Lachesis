import Kernels.SparseAttention.Peers
import Kernels.SparseAttention.Power
import Kernels.SparseAttention.Online

/-! # The scale, the exact weights and each rounded maximum

Choose one head and one legal real scale. All other heads affect it
only through the vote. In particular no sum-of-magnitudes assumption
on another head is used here. -/

namespace Lachesis.SparseAttention
open Front
open Lachesis.Float (f32 bf16 MaxInput)
open Finset (range)
open _root_.Real (log exp)
noncomputable section

local notation "v[" x "]" => value f32 x

def keyWeight (k : KLaunch) (d : KDecoded) (r h : Nat) (α : ℝ) (t j : Nat) : ℝ :=
  if selected k r (64*t+j) then weight k d r α h (64*t+j) else 0

def Row.scale (w : Row) (h t : Nat) := exp (-(v[(w.lane t 0 h).center] * log 2))

structure Estimate (k : KLaunch) (d : KDecoded) (r g h : Nat) (w : Row) (α T : ℝ) : Prop where
  setup : Setup k d
  row : Ordinary k d r g
  run : Computes k d r g false w
  head : h < 32
  near : |α - log 2 * v[scale2 k]| ≤ v[scale2 k] / 2^20
  size : Size k d r (32*g+h) T

namespace Estimate
variable {k : KLaunch} {d : KDecoded} {r g h t b i : Nat} {w : Row} {α T : ℝ}
variable (H : Estimate k d r g h w α T)
include H

theorem score (ht : t < tiles k r) (hb : b < 2) (hi : i < 32)
    (hs : selected k r (64*t+(32*b+i)) = true) :
    let x := (w.lane t b h).score i
    let D := ∑ e ∈ range 576, term k d r (32*g+h) (64*t+(32*b+i)) e
    let s := v[scale2 k]
    (f32.ex false x).fin = true ∧ |s*D| ≤ T ∧ |s*v[x]| ≤ (1+1/2^24)*T + 1/2^150 ∧
    |s*v[x]-s*D| ≤ 181/2^24*T + 1/2^124 := by
  have c := H.run.1 t ht b hb h H.head
  have ha := c.1 i hi
  dsimp only at ha
  have p : pool k < 2^31 := lt_trans H.setup.pool_lt (by decide)
  have hj : 32*b+i < 64 := by omega
  rw [hs, funext (operand_selected d p hj hs)] at ha
  have e : operand k d true r t (32*b+i) = cache k d (slot k r (64*t+(32*b+i))) := by
    funext e; simp [operand,hs]
  rw [e] at ha
  have hV : ∀ e < 576, finiteSmall (cache k d (slot k r (64*t+(32*b+i))) e) :=
    H.row.2.2.2.2 _ (by omega)
  have sp : 0 < v[scale2 k] := (Float.f32_pos H.row.1).2
  have hT := H.size.2.2 _ (kept_iff.mpr hs)
  obtain ⟨f,-,u,e⟩ := ha.error hb (H.row.2.2.2.1 h H.head) hV sp.le H.row.2.2.1 hT
  refine ⟨f,?_,u,e⟩
  rw [abs_mul,abs_of_pos sp]
  exact (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) sp.le).trans hT

theorem peak (ht : t < tiles k r) (hb : b < 2) :
    let x := w.lane t b h
    ((f32.ex false x.peak).fin = true →
      |v[x.peak]| ≤ 1.001*T + 0.0001 ∧
      ∃ i < 32, selected k r (64*t+(32*b+i)) = true ∧
        |v[x.peak] - v[scale2 k]*v[x.score i]| ≤ 0.0001) ∧
    ∀ i < 32, selected k r (64*t+(32*b+i)) = true →
      (f32.ex false x.peak).fin = true ∧ v[scale2 k]*v[x.score i] ≤ v[x.peak]+0.0001 := by
  intro x
  have a := H.run.1 t ht b hb h H.head
  have sc : ∀ i < 32, MaxInput (x.score i) := by
    intro i hi
    refine ⟨(a.1 i hi).width,?_⟩
    cases hs : selected k r (64*t+(32*b+i)) with
    | true => exact .inl (H.score ht hb hi hs).1
    | false => exact .inr (H.row.masked H.run ht hb H.head hi hs)
  obtain ⟨m,hm,fm,fromS,le⟩ := a.2.1.maximum sc
  have sp : 0 < v[scale2 k] := (Float.f32_pos H.row.1).2
  rcases fm.2 with f|e
  · obtain ⟨i,hi,ei⟩ : ∃ i < 32, m = x.score i := fromS.resolve_left (by rintro rfl; contradiction)
    subst m
    have hs : selected k r (64*t+(32*b+i)) = true := by
      cases he : selected k r (64*t+(32*b+i)) with
      | true => rfl
      | false =>
        have : x.score i = negInf := H.row.masked H.run ht hb H.head hi he
        rw [this] at f; contradiction
    have u := (H.score ht hb hi hs).2.2.1
    have hu := H.size.2.1
    have hbnd : |v[x.score i]*v[scale2 k]| ≤ 1025 := by
      rw [mul_comm]; linarith only [u,hu]
    obtain ⟨fp,hp,-⟩ := Float.f32_mul hm f (Float.f32_pos H.row.1).1
      (hbnd.trans (by norm_num))
    change |v[x.peak] - v[x.score i] * v[scale2 k]| ≤
      max (|v[x.score i] * v[scale2 k]| / 2^24) (1/2^150) at hp
    have hp' : |v[x.peak] - v[scale2 k]*v[x.score i]| ≤ 0.00009 := by
      rw [mul_comm]
      exact hp.trans (max_le (by linarith only [hbnd]) (by norm_num))
    refine ⟨fun _ => ⟨?_,i,hi,hs,hp'.trans (by norm_num)⟩,fun j hj sj => ⟨fp,?_⟩⟩
    · have h' := abs_sub_abs_le_abs_sub v[x.peak] (v[scale2 k]*v[x.score i])
      linarith only [h',hp',u,H.size.1]
    · have le' : v[x.score j] ≤ v[x.score i] := (le j hj (H.score ht hb hj sj).1).2
      linarith only [mul_le_mul_of_nonneg_left le' sp.le,(abs_le.mp hp').1]
  · subst m
    have he : x.peak = negInf := hm.masked_mul H.row.1
    constructor
    · rw [he]; intro hf; contradiction
    · intro j hj hsel
      have := (le j hj (H.score ht hb hj hsel).1).1
      contradiction

end Estimate
end
end Lachesis.SparseAttention
