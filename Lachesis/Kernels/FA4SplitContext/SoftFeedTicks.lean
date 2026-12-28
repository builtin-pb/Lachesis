import Kernels.FA4SplitContext.SoftFeedQuiet

/-! # Count changes at individual waits and elected commits -/
namespace Lachesis.FA4SplitContext.Soft.Feed
open Front Flow Prepare Tile Tile.Matrix
open Dispatch (Location)
variable {pc x u o l j k a st v : Nat} {w : Port} {d g : Count}
  {winner : Fin 32} {e : Env Reg Location}

theorem receive (here : o=w.base+8*u) :
    Step x u l w (k,j) (k+1,j)
      (Tile.observe pc (shared x o 8) (Phase.odd .parity (k%2))) := by
  subst o
  rw [wake_parity]
  rintro _ _ ⟨_,v,rfl⟩
  refine ⟨⟨fun _ => ⟨v,rfl⟩,by simp [commits],by simp [commits]⟩,?_⟩
  simp [increment,Link.mark,Link.indexed,commits,Port.fp]

theorem sums (h : Step x u l w d g (Tile.observe (pc+13) (shared x (128+8*a) 8)
    (Phase.odd .parity (k%2)))) :
    Track x u l w d (Matrix.sums e winner pc x a st (k%2) j) g := by
  unfold Matrix.sums
  refine .cons Uncounted.meeting.step (.cons Uncounted.fence.step ?_)
  exact ((((Uncounted.product.selected.append Uncounted.product.selected).append
    (.cons h (.cons Uncounted.fence.step .nil))).append Uncounted.product.selected).append
      Uncounted.product.selected)

def sent (e : Env Reg Location) (winner : Fin 32) (k : Nat) :=
  if winner=e.lane then k else 0

private theorem noSignal (ne : o≠96+8*u) :
    shared x o 8 ≠ Port.score.fp x u := fun h => ne (Corr.Fix.shared_offset h)

private theorem noLast (ne : o≠160+8*u) :
    shared x o 8 ≠ shared x (160+8*u) 8 := fun h => ne (Corr.Fix.shared_offset h)

theorem tick (here : o=96+8*u) :
    Track x u l w (k,sent e winner k) (Matrix.give e winner pc x o) (k,sent e winner (k+1)) := by
  subst o
  unfold Matrix.give only sent
  refine .cons Uncounted.meeting.step ?_
  split
  · refine .cons ?_ .nil
    rintro _ _ ⟨_,rfl⟩
    have ne := noLast (x:=x) (u:=u) (o:=96+8*u) (by omega)
    refine ⟨⟨by simp [Link.mark],fun _ => le_rfl,by simp [commits,Access.signal,ne]⟩,?_⟩
    simp [increment,Link.mark,commits,Access.signal,Port.fp,Port.base]
  exact .nil

theorem lastTick (here : o=160+8*u) :
    Track x u l w (l,j) (Matrix.give e winner pc x o) (l,j) := by
  subst o
  refine .cons Uncounted.meeting.step ?_
  unfold only
  split
  · refine .cons ?_ .nil
    rintro _ _ ⟨_,rfl⟩
    have ne := noSignal (x:=x) (u:=u) (o:=160+8*u) (by omega)
    refine ⟨⟨by simp [Link.mark],by simp [commits,Access.signal,ne],fun _ => rfl⟩,?_⟩
    simp [increment,Link.mark,commits,Access.signal,ne]
  exact .nil

theorem other (ne : o≠96+8*u) (notLast : o≠160+8*u) :
    Track x u l w d (Matrix.give e winner pc x o) d := by
  refine .cons Uncounted.meeting.step ?_
  unfold only
  split
  · refine .cons ?_ .nil
    rintro _ _ ⟨_,rfl⟩
    have notScore := noSignal (x:=x) ne
    have notEnd := noLast (x:=x) notLast
    refine ⟨⟨by simp [Link.mark],by simp [commits,Access.signal,notScore],
      by simp [commits,Access.signal,notEnd]⟩,?_⟩
    simp [increment,Link.mark,commits,Access.signal,notScore]
  exact .nil

theorem other_empty : Track x u l w d (Matrix.give e winner pc x (emptyOff k)) d :=
  other (by unfold emptyOff; omega) (by unfold emptyOff; omega)

theorem other_full {odd} :
    Step x u l w d d (Tile.observe pc (shared x (fullOff k) 8) odd) :=
  (Uncounted.wait (by cases w <;> simp only [Port.base,fullOff] <;> omega)).step

end Lachesis.FA4SplitContext.Soft.Feed
#print axioms Lachesis.FA4SplitContext.Soft.Feed.sums
