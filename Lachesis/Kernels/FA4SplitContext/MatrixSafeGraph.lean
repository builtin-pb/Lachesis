import Kernels.FA4SplitContext.MatrixSafeBound
import Kernels.FA4SplitContext.MatrixLifetime
import Kernels.FA4SplitContext.MatrixSafeValue

/-! # Unit order and coverage suffice for tensor cell safety

The unit comparisons are per column. The two allocator operations span
the whole tile, so their proofs quantify over every column. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow Exec Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {s z : State} {r : Record}
  {x i j k m n q pc row col : Nat} {o : Offer} {ins : Offers}
  {e w d : H.E} {y : Ev Location}

namespace Seat
variable {b : Access Location H.E .unit} {v : Val} {op : Upd}

structure Traffic (H : History c S p f a) : Prop where
  unit : ∀ ⦃x row col e d b⦄, H.X.ev e=.unit d b → H.X.In e (some 1,.cell x row col) →
    UnitCell H x row col e
  ordered : ∀ ⦃x row col e w⦄, UnitCell H x row col e → UnitCell H x row col w →
    H.X.Writes e → (H.X.SameUnit e w → (H.X.operand? w).any (· != .acc)) →
    H.X.Cause e w ∨ H.X.Cause w e
  prior : ∀ ⦃x row col e⦄, UnitCell H x row col e → H.X.Reads e →
    ∃ w, UnitCell H x row col w ∧ H.X.Writes w ∧ w≠e ∧ H.X.Cause w e

theorem Traffic.at_cell (A : Traffic H) (F : Frame H) (E : W15.Election H)
    (ni : ¬H.X.IsInit e) (hl : H.X.In e (some 1,.cell x row col)) :
    UnitCell H x row col e ∨ GiftAt H x e ∨ DropAt H x e := by
  cases ev : H.X.ev e with
  | init => exact (ni ⟨_,_,ev⟩).elim
  | unit => exact .inl (A.unit ev hl)
  | own => exact .inr (cell_cases F E ev hl)

theorem own_place (ht : t.1.val=1) (hx : t.2.1.val=x)
    (ev : H.X.ev w=.own t (t,i) k (.acc ⟨Matrix.cells x 0 512,.rmw .weak op none v⟩)) :
    H.X.proxy w=.generic ∧ H.X.address w=some 0 ∧
    H.X.originCta w=H.X.home (some 1,.cell x row col) := by
  subst x
  obtain ⟨_,_,_,_,_,_,_,_,home,_⟩ := H.graph
  refine ⟨by rw [proxy,ev],?_,?_⟩
  · rw [address,ev]
    dsimp only [Ev.fp]
    exact cell_addr S t.2.1.val 0 (n:=512) (by decide)
  simp only [originCta,ev,ctaOf,thOf,Option.map_some,Option.getD_some,H.cta_location,ht,home]
  rfl

theorem Traffic.place (A : Traffic H) (F : Frame H) (E : W15.Election H)
    (ni : ¬H.X.IsInit e) (hl : H.X.In e (some 1,.cell x row col)) :
    H.X.proxy e=.generic ∧ H.X.address e=some 0 ∧
    H.X.originCta e=H.X.home (some 1,.cell x row col) := by
  rcases A.at_cell F E ni hl with cell|⟨t,ht,hx,_,_,_,_,ev⟩|⟨t,ht,hx,_,_,_,ev⟩
  · obtain ⟨_,_,ev⟩ := cell.unit
    exact ⟨cell.proxy,cell.address,local_unit F ev hl⟩
  · exact own_place ht hx ev
  exact own_place ht hx ev

theorem Traffic.cause (A : Traffic H) (F : Frame H) (E : W15.Election H)
    (ni : ¬H.X.IsInit e) (nj : ¬H.X.IsInit w)
    (hl : H.X.In e (some 1,.cell x row col)) (hk : H.X.In w (some 1,.cell x row col))
    (base : H.X.BaseCause e w) (ne : e≠w) : H.X.Cause e w := by
  obtain ⟨pe,ae,_⟩ := A.place F E ni hl
  obtain ⟨pw,aw,_⟩ := A.place F E nj hk
  exact base.cause ne pe pw (ae.trans aw.symm)

theorem DropAt.last (h : DropAt H x w) (L : Lifetime H)
    (mem : H.X.In w (some 1,.cell x row col)) (cell : UnitCell H x row col e) :
    H.X.BaseCause e w := by
  obtain ⟨_,_,_,_,_,_,ev⟩ := h
  obtain ⟨_,_,unit⟩ := cell.unit
  rcases L ev mem with ⟨⟨_,_,bad⟩,_⟩|⟨_,last⟩
  · injection bad with bad
    have eq := congrArg Access.op bad
    cases eq
  exact last unit cell.hit

theorem GiftAt.first (gift : GiftAt H x w) (F : Frame H) (E : W15.Election H)
    (U : H.Units) (cell : UnitCell H x row col e) : H.X.BaseCause w e := by
  obtain ⟨_,_,ev⟩ := cell.unit
  exact gift.before F E U ev cell.hit

end Seat
end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
