import Kernels.FA4SplitContext.MatrixSafeReleased

/-! # Cell order, payload sources and overtaken initialization -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow Exec Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {s z : State} {r : Record}
  {x i j k m n q pc row col : Nat} {o : Offer} {ins : Offers}
  {e w d : H.E} {y : Ev Location}

namespace Seat
namespace Traffic
variable (A : Traffic H) (F : Frame H) (E : W15.Election H) (U : H.Units) (L : Lifetime H)
include A F E U L

theorem order (ne : e≠w) (wr : H.X.Writes e)
    (ni : ¬H.X.IsInit e) (nj : ¬H.X.IsInit w)
    (hl : H.X.In e (some 1,.cell x row col)) (hk : H.X.In w (some 1,.cell x row col))
    (diff : H.X.SameUnit e w → (H.X.operand? w).any (· != .acc)) :
    H.X.Cause e w ∨ H.X.Cause w e := by
  rcases A.at_cell F E ni hl with cell|gift|drop
  · rcases A.at_cell F E nj hk with unit|g|f
    · exact A.ordered cell unit wr diff
    · exact .inr (g.earlier F E U A ni hk hl ne.symm)
    exact .inl (A.cause F E ni nj hl hk (f.last L hk cell) ne)
  · exact .inl (gift.earlier F E U A nj hl hk ne)
  rcases A.at_cell F E nj hk with unit|g|f
  · exact .inr (A.cause F E nj ni hk hl (drop.last L hl unit) ne.symm)
  · exact .inr (g.earlier F E U A ni hk hl ne.symm)
  exact (ne (drop.unique F E f)).elim

theorem feed (x row col : Nat) : H.X.FedAt (some 1,.cell x row col) := by
  intro e w rd ni plain hl wr hk
  have u : UnitCell H x row col e := by
    rcases A.at_cell F E ni hl with unit|g|f
    · exact unit
    · rw [g.access.2.2.1] at plain; contradiction
    rw [f.access.2.2.1] at plain; contradiction
  obtain ⟨d,cell,wd,ne,ca⟩ := A.prior u rd
  have nd := (fresh cell).1
  by_cases init : H.X.IsInit w
  · exact .inr (.inr ⟨_,wd,cell.hit,H.ok.wf.co_init _ _ init wd ⟨_,hk,cell.hit⟩
      (by rintro rfl;exact nd init),ne,ca⟩)
  rcases A.at_cell F E init hk with unit|g|f
  · obtain ⟨_,_,ev⟩ := unit.unit
    exact .inl ((unit_cell F ev hk).1 wr)
  · have neq := g.other cell
    exact .inr (.inr ⟨_,wd,cell.hit,H.ok.co_of_cause wr wd ⟨_,hk,cell.hit⟩ neq
      (g.earlier F E U A nd hk cell.hit neq),ne,ca⟩)
  exact .inr (.inl (A.cause F E ni init hl hk (f.last L hk u) (f.other u).symm))

theorem overwrite (co : H.X.co e w) (next : ∀ d, H.X.co e d → ¬H.X.co d w)
    (ob : (H.X.wv e).obj) (wr : H.X.WriteOnly w) (ni : ¬H.X.IsInit w)
    (hl : H.X.In e (some 1,.cell x row col)) (hk : H.X.In w (some 1,.cell x row col)) : False := by
  have unit : UnitCell H x row col w := by
    rcases A.at_cell F E ni hk with unit|g|f
    · exact unit
    · exact (wr.2 g.access.1).elim
    exact (wr.2 f.access.1).elim
  by_cases init : H.X.IsInit e
  · obtain ⟨d,b,ev⟩ := unit.unit
    obtain ⟨g,gift,_⟩ := unit_granted F E U ev hk
    obtain ⟨lo,hi,_⟩ := source F ev hk
    have mem := gift.hit lo hi
    have wg := gift.access.2.1
    have ne := gift.other unit
    have ns := gift.access.2.2.2
    exact next g (H.ok.wf.co_init _ _ init wg ⟨_,hl,mem⟩ (by rintro rfl; exact ns init))
      (H.ok.co_of_cause wg wr.1 ⟨_,mem,hk⟩ ne (gift.earlier F E U A ni mem hk ne))
  obtain ⟨write,_⟩ := H.ok.wf.co_wf _ _ co
  rcases A.at_cell F E init hl with cell|gift|drop
  · obtain ⟨_,_,ev⟩ := cell.unit
    obtain ⟨_,eq⟩ := (unit_cell F ev hl).1 write
    rw [eq] at ob
    cases ob
  · rw [(gift.contents F E U A).1] at ob
    cases ob
  have ne := (drop.other unit).symm
  exact H.ok.co_cycle co (H.ok.co_of_cause wr.1 write ⟨_,hk,hl⟩ ne
    (A.cause F E ni init hk hl (drop.last L hl unit) ne))

theorem protect (x row col : Nat) {done : Prop} :
    H.X.Protected (some 1,.cell x row col) done := by
  refine ⟨fun ne wr _ ni nj hl hk diff =>
    .inr ((A.order F E U L ne wr ni nj hl hk diff).imp_right Or.inl),
    A.feed F E U L x row col,?_,A.overwrite F E U L,?_,?_,?_⟩
  · intro fed e ni _ hl
    rcases A.at_cell F E ni hl with unit|gift|drop
    · obtain ⟨_,_,ev⟩ := unit.unit
      exact payload F fed ev hl
    · exact (gift.contents F E U A).2
    exact (drop.contents F E U A).2
  · intro _ _ _ _ _ _ bad
    rw [cell_space] at bad
    cases bad
  · intro _ e remote
    exact (remote.2.2.2 (A.place F E remote.not_init remote.2.1).2.2).elim
  intro _ _ w wr ni hl _
  rcases A.at_cell F E ni hl with unit|gift|drop
  · obtain ⟨_,_,ev⟩ := unit.unit
    obtain ⟨_,eq⟩ := (unit_cell F ev hl).1 wr
    rw [eq];rfl
  · rw [(gift.contents F E U A).1];rfl
  rw [(drop.contents F E U A).1];rfl

end Traffic
end Seat
end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.Seat.Traffic.protect
