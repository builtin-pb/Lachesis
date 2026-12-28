import Kernels.FA4SplitContext.CorrStepDrop

/-! # Named slots shared with the softmax warps
The initial marker precedes the first tile, one marker per half
precedes each rescaling, and a final pair carries the row statistics. -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile
open Dispatch (Location)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  (H : History c S p f a) (B : Block c) (t : S.Thread) {j u : Nat}


def namedPC (j u : Nat) :=
  if j = 0 then 3554+4*u
  else if j ≤ turns c B.b B.s then 3564+232*u else 4036+606*u

noncomputable def slotAt (j u : Nat) :=
  if j = 0 then cursor H B 0 t-3+2*u
  else if j ≤ turns c B.b B.s then cursor H B (2*(j-1)+u) t
  else outIndex H B t u+1

noncomputable def front (p f : Launched) :=
  startup c f t (t.2.2.val/32) ++ (lead c p t ++ choices (S.prog.env t) c (params t) B.b ++
    read 3510 (params t 12) 0x3e47c895 :: sizes (words c p.ℓ) c B.b)

theorem open_cue :
    startup c f t (t.2.2.val/32) ++ cue c p t B.b =
      front (p:=p) (f:=f) B t ++ beginBars (S.prog.env t) t.2.2.val (shared t.2.1.val) := by
  simp only [front,cue,List.append_assoc,List.cons_append]

theorem first_cursor :
    cursor H B 0 t = (front (p:=p) (f:=f) B t).length+3 := by
  rw [cursor,← List.length_append,open_cue,List.length_append]
  rfl

theorem front_drop :
    ∃ tail, (itinerary H B t).drop (cursor H B 0 t-3) =
        beginBars (S.prog.env t) t.2.2.val (shared t.2.1.val) ++ tail := by
  rw [itinerary,trace,script,List.append_assoc,← List.append_assoc,open_cue,
    List.append_assoc,first_cursor,Nat.add_sub_cancel,List.drop_left]
  exact ⟨_,rfl⟩

theorem slot_get (hj : j < turns c B.b B.s+2) (hu : u<2) :
    (itinerary H B t)[slotAt H B t j u]? =
      some (Prepare.named (S.prog.env t) (B.namedPC j u) (slot t.2.2.val u) 64 true) := by
  unfold slotAt namedPC
  by_cases zero : j=0
  · rw [if_pos zero,if_pos zero,← List.getElem?_drop]
    obtain ⟨tail,h⟩ := front_drop H B t
    rw [h]
    interval_cases u <;> rfl
  rw [if_neg zero,if_neg zero]
  by_cases lt : j ≤ turns c B.b B.s
  · obtain ⟨tail,h⟩ := phase_drop H B t (j:=j-1) (by omega) hu
    rw [if_pos lt,if_pos lt,← Nat.add_zero (cursor H B _ t),← List.getElem?_drop,h]
    rfl
  obtain ⟨tail,h⟩ := out_drop H B t hu
  rw [if_neg lt,if_neg lt,← List.getElem?_drop,h]
  rfl

end Lachesis.FA4SplitContext.Corr.Fix.Block

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.slot_get
