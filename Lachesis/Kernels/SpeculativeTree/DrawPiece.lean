import Kernels.SpeculativeTree.DrawWidth
import Kernels.SpeculativeTree.DrawActive

/-! # One chunk's positive positions, in order

On the last positive token no fine crossing is needed. Use the coarse
boundary instead. The induction carries the preceding local error and
the preceding final-add error separately. The former is charged by
positive variation and the latter is charged just once per cut. -/

namespace Lachesis.SpeculativeTree.Draw
open MeasureTheory
open scoped Classical

set_option maxRecDepth 4096

variable {r : Nat → Nat} {v c n t b a d : Nat}

def proposal (r : Nat → Nat) (a i : Nat) := fp .add a (inclusive r i)

private theorem signed_parts (x : ℝ) : max 0 x + max 0 (-x) = |x| := by
  rcases le_total 0 x with h|h
  · rw [max_eq_right h,max_eq_left (by linarith),add_zero,abs_of_nonneg h]
  rw [max_eq_left h,max_eq_right (by linarith),zero_add,abs_of_nonpos h]

theorem piece (A : Set Nat) {C : ℝ}
    (hu : ∀ z, r z < 0x7f800000) (pad : ∀ z, v ≤ z → r z = 0)
    (ht : 0 < value t) (ht' : value t ≤ 2)
    (ha : a < 0x7f800000) (ha' : value a ≤ 2)
    (hb : b < 0x7f800000) (hd : d < 0x7f800000)
    (hC : value b/2^24 ≤ C ∨ (value b ≤ 1 ∧ min (value b) (1/2)/2^24 ≤ C))
    (hi : ∀ z ∈ active r v c, inclusive r z < 0x7f800000 ∧ value (inclusive r z) ≤ 2)
    {last : Nat} {xs zs : List Nat}
    (hz : active r v c = xs ++ (zs ++ [last]))
    {p : Nat} {e f : ℝ} (hp : p < 0x7f800000)
    (hprev : min (value b) (value a + (xs.map (fun i => value (r i))).sum + e + f) ≤ value p)
    {E : Set (Fin (n+1) → ℝ)}
    (hE : ∀ u ∈ E, let y := (ideal u).scale t
      ¬below y p ∧ below y d ∧ below y b ∧ pick (proposal r a) y (zs ++ [last]) ∈ A) :
    value t * (uniforms n).real E ≤
      ((zs ++ [last]).map fun i => if i ∈ A then value (r i) else 0).sum +
      variation e (zs.map (localError r c)) + max 0 (-f) + zs.length * C +
      |value d - value a - ∑ i ∈ Finset.Ico (4096*c) (4096*(c+1)), value (r i)| := by
  let s := ∑ i ∈ Finset.Ico (4096*c) (4096*(c+1)), value (r i)
  let step := value d - value a - s
  induction zs generalizing xs p e f E with
  | nil =>
    have he : s = (xs.map fun i => value (r i)).sum + value (r last) := by
      unfold s
      rw [← active_sum hu pad _ (fun _ h => h),hz]
      simp
    have hhi : value (min b d) ≤ min (value b)
        (value a + (xs.map (fun i => value (r i))).sum + value (r last) + 0 + step) := by
      rw [value_min hb hd]
      unfold step
      exact le_of_eq (congrArg (min (value b)) (by linarith))
    have he' : ∀ u ∈ E, last ∈ A ∧ ¬below ((ideal u).scale t) p ∧ below ((ideal u).scale t) (min b d) := by
      intro u h
      obtain ⟨hp',hd',hb',hpk⟩ := hE u h
      rw [List.nil_append,pick_one] at hpk
      exact ⟨hpk,hp',below_min hb' hd'⟩
    have htkn := token_charge ht ht' hp ((min_le_left ..).trans_lt hb)
      (unsigned_fin (hu last)).2 hprev hhi he'
    simp only [List.nil_append,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero,
      List.length_nil,Nat.cast_zero,zero_mul,variation]
    rw [zero_sub] at htkn
    exact htkn.trans (add_le_add_right (max_le (abs_nonneg step) (le_abs_self step)) _)
  | cons i zs ih =>
    let z := proposal r a i
    have hmem : i ∈ active r v c := by rw [hz]; simp
    obtain ⟨hi₁,hi₂⟩ := hi i hmem
    have hl : value a + value (inclusive r i) ≤ 2^120 := by linarith
    have hz' : z < 0x7f800000 := unsigned_of_add ha hi₁ hl
    obtain ⟨j,hj,he⟩ := clipped_add ha hi₁ hb hl hC
    have he' : value (min b z) = min (value b)
        (value a + (xs.map (fun i => value (r i))).sum + value (r i) + localError r c i + j) := by
      have hv := active_prefix hu pad (i := i) (ys := zs ++ [last]) hz
      rw [localError, ← hv, show z = fp .add a (inclusive r i) from rfl,he]
      congr 1; ring
    let F := {u ∈ E | below ((ideal u).scale t) z}
    let G := {u ∈ E | ¬below ((ideal u).scale t) z}
    have hpk (u : Fin (n+1) → ℝ) :
        pick (proposal r a) ((ideal u).scale t) ((i::zs) ++ [last]) =
        if below ((ideal u).scale t) z then i
        else pick (proposal r a) ((ideal u).scale t) (zs ++ [last]) := by
      cases zs <;> apply pick_cons
    have hF : ∀ u ∈ F, i ∈ A ∧ ¬below ((ideal u).scale t) p ∧ below ((ideal u).scale t) (min b z) := by
      rintro u ⟨hh,htest⟩
      obtain ⟨hp',_,hb',h⟩ := hE u hh
      rw [hpk,ite_eq_left htest] at h
      exact ⟨h,hp',below_min hb' htest⟩
    have hG : ∀ u ∈ G, let y := (ideal u).scale t
        ¬below y z ∧ below y d ∧ below y b ∧ pick (proposal r a) y (zs ++ [last]) ∈ A := by
      rintro u ⟨hh,htest⟩
      obtain ⟨_,hd',hb',h⟩ := hE u hh
      rw [hpk,ite_eq_right htest] at h
      exact ⟨htest,hd',hb',h⟩
    have h₁ := token_charge ht ht' hp ((min_le_left ..).trans_lt hb) (unsigned_fin (hu i)).2
      hprev he'.le hF
    have h₂ := ih (xs := xs ++ [i]) (e := localError r c i) (f := j)
      (by simpa using hz) hz' (by
        simp only [List.map_append,List.map_singleton,List.sum_append,List.sum_singleton,
          ← add_assoc,← he']
        rw [value_min hb hz']; exact min_le_right ..) hG
    have bound : (uniforms n).real E ≤ (uniforms n).real F + (uniforms n).real G :=
      split (by
        intro u h
        by_cases h' : below ((ideal u).scale t) z
        · exact .inl ⟨h,h'⟩
        · exact .inr ⟨h,h'⟩)
    have h₃ := mul_le_mul_of_nonneg_left bound ht.le
    simp only [List.cons_append,List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,
      Nat.cast_one,variation]
    linarith only [h₁,h₂,h₃,(signed_parts j).trans_le hj]

end Lachesis.SpeculativeTree.Draw
