import Kernels.FA4SplitContext.CombinePeak
import Kernels.FA4Causal.CloseWords

/-! # Floating predicates used by combine on finite operands and padding -/

namespace Lachesis.FA4SplitContext.Combine
open Flow
open FA4Causal (value negInf ex_negInf value_zero)
open Lachesis.Float (f32 MaxInput)
local notation "v[" x "]" => value f32 x
variable {x y : Nat}

theorem higher_inf (hx : (f32.ex false x).fin) :
    (f32.ex false x).cmp (f32.ex false negInf) = some .gt := by
  rw [ex_negInf]
  cases e : f32.ex false x <;> rw [e] at hx <;> first | rfl | contradiction

theorem lower_inf (hx : (f32.ex false x).fin) :
    (f32.ex false negInf).cmp (f32.ex false x) = some .lt := by
  rw [ex_negInf]
  cases e : f32.ex false x <;> rw [e] at hx <;> first | rfl | contradiction

theorem cast_cmp (hx : (f32.ex false x).fin) (hy : (f32.ex false y).fin) :
    (f32.ex false x).cmp (f32.ex false y) = some (compare v[x] v[y]) :=
  Float.f32_cmp hx hy

theorem vote_self (hx : (f32.ex false x).fin) : testLog x = 1 := by
  simp only [testLog,AluOp.apply,higher_inf hx]
  rfl

theorem pair_choice (hx : MaxInput x) (hy : MaxInput y) :
    (pairPeak x y = x ∨ pairPeak x y = y) ∧
    (f32.ex false x).Below (f32.ex false (pairPeak x y)) ∧
    (f32.ex false y).Below (f32.ex false (pairPeak x y)) := by
  have self : (f32.ex false y).cmp (f32.ex false y) = some .eq := by
    rcases hy.2 with h|h
    · rw [cast_cmp h h,compare_eq_iff_eq.mpr rfl]
    rw [h]; rfl
  have left (p : pairPeak x y = x) (le : (f32.ex false y).Below (f32.ex false x)) :
      (pairPeak x y = x ∨ pairPeak x y = y) ∧
      (f32.ex false x).Below (f32.ex false (pairPeak x y)) ∧
      (f32.ex false y).Below (f32.ex false (pairPeak x y)) := by
    rw [p]; exact ⟨.inl rfl,.refl _,le⟩
  have right (p : pairPeak x y = y) (le : (f32.ex false x).Below (f32.ex false y)) :
      (pairPeak x y = x ∨ pairPeak x y = y) ∧
      (f32.ex false x).Below (f32.ex false (pairPeak x y)) ∧
      (f32.ex false y).Below (f32.ex false (pairPeak x y)) := by
    rw [p]; exact ⟨.inr rfl,le,.refl _⟩
  rcases hx.2 with h|h <;> rcases hy.2 with k|k
  · rcases lt_trichotomy v[x] v[y] with lt|eq|gt
    · refine right ?_ (fun _ => ⟨k,lt.le⟩)
      simp only [pairPeak,AluOp.apply,self,cast_cmp h k,compare_lt_iff_lt.mpr lt]
      rfl
    · refine right ?_ (fun _ => ⟨k,eq.le⟩)
      simp only [pairPeak,AluOp.apply,self,cast_cmp h k,compare_eq_iff_eq.mpr eq]
      rfl
    refine left ?_ (fun _ => ⟨h,gt.le⟩)
    simp only [pairPeak,AluOp.apply,self,cast_cmp h k,compare_gt_iff_gt.mpr gt]
    rfl
  · subst y
    refine left ?_ (by intro no; cases no)
    have hgt : (f32.ex false x).cmp (f32.ex false 0xff800000) = some .gt := higher_inf h
    simp only [pairPeak,AluOp.apply,self,hgt]
    rfl
  · subst x
    refine right ?_ (by intro no; cases no)
    have hlt : (f32.ex false 0xff800000).cmp (f32.ex false y) = some .lt := lower_inf k
    simp only [pairPeak,AluOp.apply,self,hlt]
    rfl
  subst x y
  exact right rfl (.refl _)

end Lachesis.FA4SplitContext.Combine
