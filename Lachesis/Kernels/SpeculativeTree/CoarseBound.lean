import Kernels.SpeculativeTree.Coarse
import Kernels.SpeculativeTree.CoarseSum

/-! # Error of the two-stage coarse reduction

The 128-token trees feed 32 ordered warp totals. The resulting chunk
totals are added in chunk order. Every bound uses the exact mass of
the corresponding interval, including the zero padding. -/

namespace Lachesis.SpeculativeTree
open Finset Lachesis.Float

theorem sum_blocks (g : Nat → ℝ) (a w n : Nat) :
    (∑ k ∈ range n, ∑ j ∈ Ico (a+w*k) (a+w*(k+1)), g j) =
      ∑ j ∈ Ico a (a+w*n), g j := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,ih]
    exact sum_Ico_consecutive g (Nat.le_add_right ..)
      (Nat.add_le_add_left (Nat.mul_le_mul_left w (Nat.le_succ _)) _)

variable {r : Nat → Nat} {v m : Nat}

theorem chunk_approx (hr : ∀ z, r z < 0x7f800000) (c : Nat)
    (hs : (∑ i ∈ Ico (4096*c) (4096*(c+1)), value (r i)) ≤ 3/2) :
    Approx (chunkSum r c) (∑ i ∈ Ico (4096*c) (4096*(c+1)), value (r i)) 38 := by
  have group := sum_blocks (fun i => value (r i)) (4096*c) 128 32
  rw [show 4096*c + 128*32 = 4096*(c+1) by omega] at group
  rw [← group] at hs ⊢
  unfold chunkSum
  refine sequential_approx (d:=7) ?_ hs (by decide)
  intro j hj
  rw [show 4096*c+128*(j+1) = 4096*c+128*j+2^7 by omega]
  apply balanced_approx (d:=0) (h:=7) (i:=4096*c+128*j)
  · exact fun i _ => Approx.exact (hr i)
  · rw [group] at hs
    refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => (unsigned_fin (hr z)).2)) hs
    intro i hi
    rw [mem_Ico] at hi ⊢
    omega
  · decide

theorem chunks_mass (pad : ∀ z, v ≤ z → r z = 0) (hvm : v ≤ 4096*m) :
    (∑ c ∈ range m, ∑ i ∈ Ico (4096*c) (4096*(c+1)), value (r i)) =
      ∑ z ∈ range v, value (r z) := by
  have parts := sum_blocks (fun i => value (r i)) 0 4096 m
  simp only [zero_add,Nat.Ico_zero_eq_range] at parts
  rw [parts]
  symm
  apply sum_subset (range_mono hvm)
  intro i _ hi
  rw [mem_range,not_lt] at hi
  rw [pad i hi]
  exact f32_zero

private theorem step_error {a w : Nat} {s B : ℝ} (ha : a < 0x7f800000)
    (hw : Approx w s 38) (hB : value a ≤ B) (hb : B ≤ 2) (hs : s ≤ 3/2) :
    |value (fp .add a w) - value a - s| ≤ B/2^24 + 41/2^24*s := by
  have fit : value a + value w ≤ 2^120 := by
    linarith only [hB,hb,hw.upper hs (by decide)]
  obtain ⟨l,u⟩ := abs_le.mp ((fp_add_rel (unsigned_fin ha) (unsigned_fin hw.word) fit).2.2)
  obtain ⟨lw,uw⟩ := abs_le.mp hw.err
  rw [abs_le]
  constructor <;> linarith only [l,u,lw,uw,hB,hw.factor (by decide),hw.nonneg]

theorem coarse (hr : ∀ z, r z < 0x7f800000) (pad : ∀ z, v ≤ z → r z = 0)
    (mass : (∑ z ∈ range v, value (r z)) ≤ 3/2) (hvm : v ≤ 4096*m) (hm : m ≤ 512) :
    Coarse r v m := by
  let s (c : Nat) := ∑ i ∈ Ico (4096*c) (4096*(c+1)), value (r i)
  have pos (c) : 0 ≤ s c := sum_nonneg fun z _ => (unsigned_fin (hr z)).2
  have all : (∑ c ∈ range m, s c) = ∑ z ∈ range v, value (r z) := chunks_mass pad hvm
  have bound (c) (hc : c ≤ m) : (∑ j ∈ range c, s j) ≤ 3/2 :=
    (sum_le_sum_of_subset_of_nonneg (range_mono hc) (fun j _ _ => pos j)).trans (all.trans_le mass)
  have small (c) (hc : c < m) : s c ≤ 3/2 :=
    (single_le_sum (fun j _ => pos j) (mem_range.mpr hc)).trans (bound m le_rfl)
  have chunk (c) (hc : c < m) : Approx (chunkSum r c) (s c) 38 :=
    chunk_approx hr c (small c hc)
  have pref (c) (hc : c ≤ m) :
      Approx (sequential (chunkSum r) c) (∑ j ∈ range c, s j) (c+38) :=
    (sequential_approx (d:=38) (fun j hj => chunk j (hj.trans_le hc))
      (bound c hc) (by omega)).mono (by omega)
  have upper (c) (hc : c ≤ m) := (pref c hc).upper (bound c hc) (by omega)
  have mono (i j) (hi : i ≤ j) (hj : j ≤ m) :
      value (sequential (chunkSum r) i) ≤ value (sequential (chunkSum r) j) := by
    induction j, hi using Nat.le_induction with
    | base => exact le_rfl
    | succ j ij ih =>
      have h := Nat.le_of_succ_le hj
      apply (ih h).trans
      rw [sequential_succ]
      apply add_left_le (pref j h).word (chunk j hj).word
      linarith only [upper j h,(chunk j hj).upper (small j hj) (by decide)]
  refine ⟨fun c hc => (pref c hc).word, upper, mono, ?_, ?_, ?_⟩
  · have tot := pref m le_rfl
    rw [all] at tot
    refine tot.err.trans (mul_le_mul_of_nonneg_right ?_ tot.nonneg)
    have cast : (m:ℝ) ≤ 512 := by exact_mod_cast hm
    rw [Nat.cast_add]
    linarith only [cast]
  · intro c hc
    dsimp only
    rw [sequential_succ]
    exact step_error (pref c hc.le).word (chunk c hc) (mono c m hc.le le_rfl)
      (upper m le_rfl) (small c hc)
  · intro c hc hz
    have ch := chunk c hc
    change s c = 0 at hz
    have err := ch.err
    rw [hz,sub_zero,mul_zero,abs_nonpos_iff] at err
    have ha := (pref c hc.le).word
    rw [sequential_succ,add_exact ha ch.word ha (by rw [err,add_zero])]

end Lachesis.SpeculativeTree
#print axioms Lachesis.SpeculativeTree.coarse
