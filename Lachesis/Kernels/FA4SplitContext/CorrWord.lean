import Kernels.FA4SplitContext.CorrNamedOrder

/-! # The reads between a named wait and its acknowledgment
Every noninitial gate has one scale or sum word. Only the last gate has
a second word, the reference exponent. -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile
open Dispatch (Location)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  (H : History c S p f a) (B : Block c) (t : S.Thread) {j u : Nat}


def Word (j d : Nat) : Prop :=
  0 < j ∧ j < turns c B.b B.s+2 ∧ (d=0 ∨ (j=turns c B.b B.s+1 ∧ d=1))

noncomputable def wordAt (j u d : Nat) := slotAt H B t j u+1+d

def wordPC (j u d : Nat) :=
  if j ≤ turns c B.b B.s then 3565+232*u else 4037+609*u+d

noncomputable def wordValue (j u d : Nat) :=
  if j ≤ turns c B.b B.s then
    (factors H B t (turns c B.b B.s-j) u).factor (S.prog.env t).lane
  else if d=0 then (finals H B t u).total else (finals H B t u).ref

variable {d : Nat}

theorem word_get (hu : u<2) (h : B.Word j d) :
    (itinerary H B t)[wordAt H B t j u d]? =
      some (read (B.wordPC j u d) (shared t.2.1.val (shift t.2.2.val u + 1024*d) 4)
        (wordValue H B t j u d)) := by
  obtain ⟨pos,lt,h⟩ := h
  rw [wordAt,slotAt,if_neg (by omega),wordPC,wordValue]
  by_cases middle : j ≤ turns c B.b B.s
  · obtain ⟨tail,drop⟩ := phase_drop H B t (j:=j-1) (by omega) hu
    rw [show turns c B.b B.s-1-(j-1)=turns c B.b B.s-j by omega] at drop
    rw [if_pos middle,if_pos middle,if_pos middle,show d=0 by omega,
      Nat.add_zero,← List.getElem?_drop,drop]
    rfl
  obtain ⟨tail,drop⟩ := out_drop H B t hu
  rw [if_neg middle,if_neg middle,if_neg middle,show outIndex H B t u+1+1+d =
      outIndex H B t u+(2+d) by omega,← List.getElem?_drop,drop]
  rcases h with rfl|⟨_,rfl⟩
  · rfl
  rw [show 4037+609*u+1=4038+609*u by omega]
  rfl

theorem slot_lt_word : slotAt H B t j u < wordAt H B t j u d := by
  unfold wordAt
  omega

theorem word_lt_ack (hu : u<2) (h : B.Word j d) :
    wordAt H B t j u d < ackAt H B t j u := by
  obtain ⟨pos,lt,hd⟩ := h
  rw [wordAt,slotAt,if_neg (by omega)]
  by_cases last : j=turns c B.b B.s+1
  · rw [if_neg (by omega),ackAt,if_pos last]
    omega
  rw [if_pos (by omega),ackAt,if_neg last,if_neg (by omega)]
  have one := cursor_step H B t (2*(j-1)+u)
  have two := cursor_step H B t (2*(j-1)+u+1)
  rw [show 2*(j-1)+u+1+1=2*j+u by omega] at two
  split
  · rw [out_begin]
    rw [show j = turns c B.b B.s by omega,show u=1 by omega] at one
    rw [show 2*(turns c B.b B.s-1)+1+1=2*turns c B.b B.s by omega] at one
    rw [show j = turns c B.b B.s by omega,show u=1 by omega]
    omega
  omega

end Lachesis.FA4SplitContext.Corr.Fix.Block

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.word_get
