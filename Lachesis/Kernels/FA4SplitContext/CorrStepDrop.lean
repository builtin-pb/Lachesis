import Kernels.FA4SplitContext.CorrCursor

/-! # Indexing the named barriers in the proposed transcript
Measure the ballot path with the cursor, avoiding any assumption
of equal record counts across warps. -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile
open Dispatch (Location)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  (H : History c S p f a) (B : Block c) (t : S.Thread) {j u : Nat}


theorem series_drop (le : j ≤ turns c B.b B.s) :
    (itinerary H B t).drop (cursor H B (2*j) t) =
      series t (factors H B t) (turns c B.b B.s-j) ++
        B.ending p f t (finals H B t) (packed H B t) := by
  induction j with
  | zero =>
    rw [Nat.mul_zero,cursor,← List.drop_drop,itinerary,trace,List.drop_left,script]
    rw [List.append_assoc,List.drop_left,Nat.sub_zero]
  | succ j ih =>
    have h := ih (by omega)
    let r := turns c B.b B.s-1-j
    have bound : r < turns c B.b B.s := by unfold r; omega
    have cnt := rewind H B t bound
    rw [show turns c B.b B.s-r=j+1 by unfold r; omega,
      show turns c B.b B.s-(r+1)=j by unfold r; omega] at cnt
    rw [show turns c B.b B.s-j=r+1 by unfold r; omega,series] at h
    rw [cnt,← List.drop_drop,← List.drop_drop,h,List.append_assoc,List.drop_left,
      List.append_assoc,List.drop_left,show turns c B.b B.s-(j+1) = r by unfold r; omega]

theorem phase_drop (lt : j < turns c B.b B.s) (hu : u<2) :
    ∃ tail, (itinerary H B t).drop (cursor H B (2*j+u) t) =
      one t (factors H B t (turns c B.b B.s-1-j)) u ++ tail := by
  let r := turns c B.b B.s-1-j
  have h := series_drop H B t (le_of_lt lt)
  rw [show turns c B.b B.s-j=r+1 by unfold r; omega,series,
    List.append_assoc,List.append_assoc] at h
  interval_cases u
  · exact ⟨_,h⟩
  have next := advance H B t r (d:=0) (by decide)
  rw [show B.roundIndex r 0 = 2*j by unfold roundIndex r; omega] at next
  rw [next,← List.drop_drop,h,List.drop_left]
  exact ⟨_,rfl⟩

theorem out_drop (hu : u<2) :
    ∃ tail, (itinerary H B t).drop (outIndex H B t u) =
      B.stageOut p.ℓ t u (finals H B t u) (packed H B t u) ++ tail := by
  rw [itinerary,separate]
  let k := (B.earlyActions p f t (factors H B t)).length
  interval_cases u
  · rw [show outIndex H B t 0 = k from rfl]
    unfold k
    rw [List.drop_left,ending]
    exact ⟨_,rfl⟩
  · rw [show outIndex H B t 1 =
        k+(B.stageOut p.ℓ t 0 (finals H B t 0) (packed H B t 0)).length from rfl]
    unfold k
    rw [← List.drop_drop,List.drop_left,ending,List.drop_left]
    exact ⟨_,rfl⟩

end Lachesis.FA4SplitContext.Corr.Fix.Block

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.phase_drop
