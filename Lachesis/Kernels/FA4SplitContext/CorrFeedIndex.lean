import Kernels.FA4SplitContext.CorrNamedOrder

/-! # One correction release per tile, followed by a final unused release
The first arrives at scan time, even on a CTA with no active tile. The
loop's release follows the rescale. The last lets the lane retire. -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  (H : History c S p f a) (B : Block c) (t : S.Thread) {j u : Nat}

noncomputable def firstAt (c : FA4SplitContext.Call) (f : Launched) (t : S.Thread) (u : Nat) :=
  (startup c f t (t.2.2.val/32)).length+3+u

noncomputable def lastAt (u : Nat) :=
  let F := finals H B t
  let z := packed H B t
  if u=0 then outIndex H B t 1
  else outIndex H B t 1+(B.stageOut p.ℓ t 1 (F 1) (z 1)).length

noncomputable def lowerAt (u j : Nat) :=
  if j=0 then firstAt c f t u
  else if j≤turns c B.b B.s then cursor H B (2*(j-1)+u+1) t-2
  else lastAt H B t u

theorem cursor_mono : Monotone (fun j => cursor H B j t) := by
  apply monotone_nat_of_le_succ
  intro i
  exact (Nat.le_add_right _ 5).trans (cursor_step H B t i)

theorem before_loop (hu : u<2) : firstAt c f t u < cursor H B 0 t := by
  rw [firstAt,cursor]
  simp only [cue,lead,scan,List.length_append,List.length_cons]
  omega

theorem before_last (hu : u<2) : outIndex H B t u+5 < lastAt H B t u := by
  have jump := out_step H B t
  interval_cases u
  · rw [lastAt,if_pos rfl]
    omega
  rw [lastAt,if_neg (by decide),stageOut,List.length_append]
  have len : ∀ F, (stats (S.prog.env t) t.2.1.val t.2.2.val 1 F).length=8 :=
    fun _ => rfl
  rw [len]
  omega

theorem lower_after (hj : j<turns c B.b B.s) (hu : u<2) :
    slotAt H B t (j+1) u < lowerAt H B t u (j+1) := by
  simp only [slotAt,lowerAt,Nat.succ_ne_zero,↓reduceIte,if_pos (show j+1≤turns c B.b B.s by omega),Nat.add_sub_cancel]
  have := cursor_step H B t (2*j+u)
  omega

theorem lower_before (hj : j≤turns c B.b B.s) (hu : u<2) :
    lowerAt H B t u j < slotAt H B t (j+1) u := by
  rw [slotAt,if_neg (by omega),Nat.add_sub_cancel,lowerAt]
  have next := out_step H B t
  have start := out_begin H B t
  by_cases first : j=0
  · rw [if_pos first]
    have ini := before_loop H B t hu
    split
    · exact ini.trans_le (cursor_mono H B t (Nat.zero_le _))
    have m : cursor H B 0 t ≤ cursor H B (2*turns c B.b B.s) t :=
      cursor_mono H B t (Nat.zero_le _)
    interval_cases u <;> omega
  rw [if_neg first,if_pos hj]
  let i := 2*(j-1)+u
  have low := cursor_step H B t i
  have m : cursor H B (i+1) t ≤ cursor H B (2*j) t :=
    cursor_mono H B t (by unfold i; omega)
  split
  · have b : cursor H B (2*j) t ≤ cursor H B (2*j+u) t :=
      cursor_mono H B t (by omega)
    unfold i at *
    omega
  rw [show j=turns c B.b B.s by omega] at m
  unfold i at *
  interval_cases u <;> omega

theorem lower_sorted {i} (hu : u<2) (lt : i<j) (hj : j<turns c B.b B.s+2) :
    lowerAt H B t u i < lowerAt H B t u j := by
  have step : ∀ d<turns c B.b B.s+1,
      lowerAt H B t u d < lowerAt H B t u (d+1) := by
    intro d hd
    refine (lower_before H B t (j:=d) (by omega) hu).trans ?_
    by_cases fresh : d<turns c B.b B.s
    · exact lower_after H B t fresh hu
    have last := before_last H B t hu
    simp only [slotAt,lowerAt,Nat.succ_ne_zero,↓reduceIte,if_neg (show ¬ d+1≤turns c B.b B.s by omega)]
    omega
  induction j with
  | zero => omega
  | succ j ih =>
    have h := step j (by omega)
    rcases (show i≤j by omega).eq_or_lt with rfl|le
    · exact h
    exact (ih le (by omega)).trans h

end Lachesis.FA4SplitContext.Corr.Fix.Block
#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.lower_sorted
