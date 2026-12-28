import Kernels.FA4SplitContext.CorrNamedSlots

/-! # Releases allowing the workers to reuse their shared row
The return of half one occurs after the next half-zero turn. When
there is no next turn, the first instruction of the final handshake
returns that half instead. -/
namespace Lachesis.FA4SplitContext.Corr.Fix.Block
open Front Flow Prepare Tile
open Dispatch (Location)
variable {S : Launches} {c : FA4SplitContext.Call} {p f a : Launched}
  (H : History c S p f a) (B : Block c) (t : S.Thread) {j u : Nat}

def ackPC (j u : Nat) :=
  if j = turns c B.b B.s+1 then 4039+609*u
  else if j=0 ∧ u=0 then 3557
  else if j=turns c B.b B.s ∧ u=1 then 4035
  else 3795+232*(1-u)

noncomputable def ackAt (j u : Nat) :=
  if j = turns c B.b B.s+1 then outIndex H B t u+4
  else if j=0 ∧ u=0 then cursor H B 0 t-2
  else if j=turns c B.b B.s ∧ u=1 then outIndex H B t 0
  else cursor H B (2*j+u) t-1

theorem at_signal (lt : j < turns c B.b B.s) (hu : u<2) :
    (itinerary H B t)[cursor H B (2*j+u+1) t-1]? =
      some (release (3795+232*u) (shared t.2.1.val (216-8*u) 8)) := by
  obtain ⟨tail,h⟩ := phase_drop H B t lt hu
  let r := turns c B.b B.s-1-j
  have move := advance H B t r hu
  rw [show B.roundIndex r u = 2*j+u by unfold roundIndex r; omega] at move
  let st := stage (S.prog.env t) (shared t.2.1.val) t.2.1.val t.2.2.val u (factors H B t r u)
  have len : (one t (factors H B t r) u).length=st.length+2 := by
    rw [one,List.length_append]
    rfl
  rw [move,len,show cursor H B (2*j+u) t+(st.length+2)-1 =
      cursor H B (2*j+u) t+(st.length+1) by omega,
    ← List.getElem?_drop,h,one,List.append_assoc,← List.getElem?_drop]
  change ((st ++ (signal t.2.1.val u ++ tail)).drop st.length)[1]? = _
  rw [List.drop_left]
  rfl

theorem ack_get (hj : j < turns c B.b B.s+2) (hu : u<2) :
    (itinerary H B t)[ackAt H B t j u]? =
      some (release (B.ackPC j u) (shared t.2.1.val (208+8*u) 8)) := by
  unfold ackAt ackPC
  by_cases last : j=turns c B.b B.s+1
  · obtain ⟨tail,h⟩ := out_drop H B t hu
    rw [if_pos last,if_pos last,← List.getElem?_drop,h]
    rfl
  rw [if_neg last,if_neg last]
  by_cases first : j=0 ∧ u=0
  · obtain ⟨tail,h⟩ := front_drop H B t
    have end3 := first_cursor H B t
    rw [if_pos first,if_pos first,first.2,show cursor H B 0 t-2=cursor H B 0 t-3+1 by omega,
       ← List.getElem?_drop,h]
    rfl
  rw [if_neg first,if_neg first]
  by_cases pivot : j=turns c B.b B.s ∧ u=1
  · obtain ⟨tail,h⟩ := out_drop H B t (u:=0) (by decide)
    rw [if_pos pivot,if_pos pivot,pivot.2,← Nat.add_zero (outIndex H B t 0),
      ← List.getElem?_drop,h]
    rfl
  rw [if_neg pivot,if_neg pivot]
  interval_cases u
  · rw [show 2*j+0=2*(j-1)+1+1 by omega]
    exact at_signal H B t (j:=j-1) (u:=1) (by omega) (by decide)
  exact at_signal H B t (j:=j) (u:=0) (by omega) (by decide)

end Lachesis.FA4SplitContext.Corr.Fix.Block

#print axioms Lachesis.FA4SplitContext.Corr.Fix.Block.ack_get
