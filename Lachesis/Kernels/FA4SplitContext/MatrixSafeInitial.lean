import Kernels.FA4SplitContext.MatrixSafeGraph

/-! # Each grant reads only unheld cells -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow Exec Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {s z : State} {r : Record}
  {x i j k m n q pc row col : Nat} {o : Offer} {ins : Offers}
  {e w d : H.E} {y : Ev Location}

namespace Seat

theorem GiftAt.access (h : GiftAt H x e) :
    H.X.Reads e ∧ H.X.Writes e ∧ H.X.obj e ∧ ¬H.X.IsInit e := by
  obtain ⟨_,_,_,_,_,_,_,ev⟩ := h
  exact ⟨by rw [Exec.Reads,acc?,ev];rfl,by rw [Writes,acc?,ev];rfl,
    by rw [obj,acc?,ev];rfl,not_init_own ev⟩

theorem DropAt.access (h : DropAt H x e) :
    H.X.Reads e ∧ H.X.Writes e ∧ H.X.obj e ∧ ¬H.X.IsInit e := by
  obtain ⟨_,_,_,_,_,_,ev⟩ := h
  exact ⟨by rw [Exec.Reads,acc?,ev];rfl,by rw [Writes,acc?,ev];rfl,
    by rw [obj,acc?,ev];rfl,not_init_own ev⟩

theorem GiftAt.earlier (h : GiftAt H x e) (F : Frame H) (E : W15.Election H)
    (U : H.Units) (A : Traffic H) (nj : ¬H.X.IsInit w)
    (hl : H.X.In e (some 1,.cell x row col)) (hk : H.X.In w (some 1,.cell x row col))
    (ne : e≠w) : H.X.Cause e w := by
  refine A.cause F E h.access.2.2.2 nj hl hk ?_ ne
  rcases A.at_cell F E nj hk with u|g|r
  · exact h.first F E U u
  · exact (ne (h.unique F E g)).elim
  exact h.drop r F E

theorem GiftAt.contents (h : GiftAt H x e) (F : Frame H) (E : W15.Election H)
    (U : H.Units) (A : Traffic H) :
    H.X.wv e=.leftover ∧ ∀ op ∈ H.X.acc? e, op.2.defined := by
  obtain ⟨t,ht,hx,tid,i,n,v,ev⟩ := id h
  have value : H.X.rv e=.unheld := by
    refine initial_object H.ok h.access.1 h.access.2.2.2
      ⟨_,h.hit (row:=0) (col:=0) (by decide) (by decide)⟩ rfl ?_ ?_
    · intro w l init hw hl
      obtain ⟨_,_,rfl,_⟩ := touched ev hl
      obtain ⟨z,m,eq⟩ := init
      rw [In,fp,eq,List.mem_singleton] at hw
      subst z
      rw [wv,eq,H.graph.initial_value eq]
      simp only [Launches.prog,Option.bind_some,H.launches]
      rfl
    intro w l _ nj hk hl ne
    obtain ⟨_,_,rfl,_⟩ := touched ev hl
    exact h.earlier F E U A nj hl hk ne.symm
  have : v=.unheld := by rw [rv,acc?,ev] at value; exact value
  subst v
  refine ⟨by rw [wv,acc?,ev];rfl,?_⟩
  intro b mem
  simp only [acc?,ev,Option.mem_def,Option.some.injEq] at mem
  subst b
  rfl

end Seat
end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.Seat.GiftAt.contents
