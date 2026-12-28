import Kernels.FA4SplitContext.MatrixSafeInitial

/-! # Releasing a full tile reads a number

The grant initializes all columns as leftover contents. A unit store
supplies a number, and the release may also read unused columns. -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow Exec Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {s z : State} {r : Record}
  {x i j k m n q pc row col : Nat} {o : Offer} {ins : Offers}
  {e w d : H.E} {y : Ev Location}

namespace Seat

theorem DropAt.contents (h : DropAt H x e) (F : Frame H) (E : W15.Election H)
    (U : H.Units) (A : Traffic H) :
    H.X.wv e=.unheld ∧ ∀ op ∈ H.X.acc? e, op.2.defined := by
  obtain ⟨t,ht,hx,tid,i,v,ev⟩ := id h
  obtain ⟨g,gift,_⟩ := h.prior F E
  have earlier : g≠e := by
    rintro rfl
    obtain ⟨_,_,_,_,_,_,_,eq⟩ := gift
    cases eq.symm.trans ev
  have value : ∃ n, H.X.rv e=.num n := by
    refine (H.ok.wf.rv_wf _ h.access.1).number ?_
    intro w l rf
    obtain ⟨write,_,hk,hl⟩ := H.ok.wf.rf_wf _ _ _ rf
    obtain ⟨_,_,rfl,lo,hi⟩ := touched ev hl
    by_cases init : H.X.IsInit w
    · have granted := gift.hit lo hi
      exact (H.ok.no_read_init rf init gift.access.2.1 granted gift.access.2.2.2 earlier
        (gift.earlier F E U A h.access.2.2.2 granted hl earlier)).elim
    rcases A.at_cell F E init hk with cell|grant|released
    · obtain ⟨_,_,unit⟩ := cell.unit
      obtain ⟨_,num⟩ := (unit_cell F unit hk).1 write
      rw [num]; rfl
    · rw [(grant.contents F E U A).1]; rfl
    obtain rfl := released.unique F E h
    exact (H.ok.rf_self rf init).elim
  obtain ⟨n,num⟩ := value
  have : v=.num n := by rw [rv,acc?,ev] at num;exact num
  subst v
  refine ⟨by rw [wv,acc?,ev];rfl,?_⟩
  intro b mem
  simp only [acc?,ev,Option.mem_def,Option.some.injEq] at mem
  subst b
  rfl

theorem fresh (u : UnitCell H x row col w) :
    ¬H.X.IsInit w ∧ (∀ e, H.X.IsThread e → w≠e) := by
  obtain ⟨_,_,ev⟩ := u.unit
  constructor
  · rintro ⟨_,_,bad⟩
    cases ev.symm.trans bad
  rintro e ⟨_,_,_,_,eq⟩ rfl
  cases ev.symm.trans eq

theorem GiftAt.other (gift : GiftAt H x e) (u : UnitCell H x row col w) : e≠w := by
  obtain ⟨_,_,_,_,_,_,_,ev⟩ := gift
  exact ((fresh u).2 e ⟨_,_,_,_,ev⟩).symm

theorem DropAt.other (h : DropAt H x e) (u : UnitCell H x row col w) : e≠w := by
  obtain ⟨_,_,_,_,_,_,ev⟩ := h
  exact ((fresh u).2 e ⟨_,_,_,_,ev⟩).symm

end Seat
end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.Seat.DropAt.contents
