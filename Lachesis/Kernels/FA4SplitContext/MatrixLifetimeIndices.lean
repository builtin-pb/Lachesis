import Kernels.FA4SplitContext.MatrixLifetimeOwn

/-! # A single grant and a single release per CTA -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow Exec Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {s z : State} {r : Record}
  {x i j k m n q pc row col : Nat} {o : Offer} {ins : Offers}
  {e w d : H.E} {y : Ev Location}

namespace Seat
variable {v : Val} {d' : Nat}

theorem sample : (some 1,Loc.cell x 0 0) ∈ Matrix.cells x 0 512 :=
  List.mem_map_of_mem (f:=(some 1,·)) (cell_rectangle.mpr ⟨rfl,by decide,le_rfl,by decide⟩)

theorem same_point {xs : List (Entry Location)} {P : Combine.Path H t xs z n}
    (left : Combine.Point P i k) (right : Combine.Point P j k) : i=j := by
  have := left.order right
  have := right.order left
  omega

theorem gift_index (F : Frame H) (B : Book H t)
    (ev : H.X.ev w = .own t (t,i) 3 (.acc ⟨Matrix.cells x 0 512,.rmw .weak (.alloc d' 16) none v⟩))
    (raw : ownAt H.runs t i 3 j = some (.acc ⟨Matrix.cells x 0 512,.rmw .weak (.alloc d' 16) none v⟩)) :
    Combine.Point B.path i (requesting c t).length ∧ j = 0 := by
  obtain ⟨r,hr,hit⟩ := Option.bind_eq_some_iff.mp raw
  obtain ⟨_,pc,site⟩ := actor (x:=x) (row:=0) (col:=0) F B.launch ev hr hit (by dsimp only; exact sample)
  rcases shape B ev hr hit site with ⟨pt,s,u,d,rfl,_⟩|⟨_,s,u,rfl⟩|⟨_,s,u,rfl⟩
  · refine ⟨pt,?_⟩
    cases j with
    | zero => rfl
    | succ j => cases hit
  · cases hit
  cases hit

theorem drop_index (F : Frame H) (B : Book H t)
    (ev : H.X.ev w = .own t (t,i) 2 (.acc ⟨Matrix.cells x 0 512,.rmw .weak (.dealloc 0 0 16) none v⟩))
    (raw : ownAt H.runs t i 2 j = some (.acc ⟨Matrix.cells x 0 512,.rmw .weak (.dealloc 0 0 16) none v⟩)) :
    Combine.Point B.path i (B.rest.length+2) ∧ j = 1 := by
  obtain ⟨r,hr,hit⟩ := Option.bind_eq_some_iff.mp raw
  obtain ⟨_,pc,site⟩ := actor (x:=x) (row:=0) (col:=0) F B.launch ev hr hit (by dsimp only; exact sample)
  rcases shape B ev hr hit site with ⟨_,s,u,d,rfl,_⟩|⟨_,s,u,rfl⟩|⟨pt,s,u,rfl⟩
  · have bad := (gift_mem (x:=x) (row:=0) (col:=0) hit (by dsimp only; exact sample)).1
    omega
  · exact (no_permit (x:=x) (row:=0) (col:=0) hit (by dsimp only; exact sample)).elim
  exact ⟨pt,(drop_mem (x:=x) (row:=0) (col:=0) hit (by dsimp only; exact sample)).2.1⟩


theorem GiftAt.unique (F : Frame H) (E : W15.Election H)
    (left : GiftAt H x w) (right : GiftAt H x d) : w = d := by
  obtain ⟨t,ht,hx,tid,i,n,v,ev⟩ := left
  obtain ⟨u,hu,ux,uid,j,n',v',ev'⟩ := right
  obtain rfl := Combine.same_thread (ht.trans hu.symm) (hx.trans ux.symm) (tid.trans uid.symm)
  obtain ⟨B⟩ := book F E ht (by omega)
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  obtain ⟨_,_,eq,nw,raw⟩ := Prog.own_name hn ev
  obtain ⟨_,_,eq',nd,raw'⟩ := Prog.own_name hn ev'
  cases eq
  cases eq'
  obtain ⟨p,rfl⟩ := gift_index F B ev raw
  obtain ⟨q,rfl⟩ := gift_index F B ev' raw'
  obtain rfl := same_point p q
  exact inj (nw.trans nd.symm)

theorem DropAt.unique (F : Frame H) (E : W15.Election H)
    (left : DropAt H x w) (right : DropAt H x d) : w = d := by
  obtain ⟨t,ht,hx,tid,i,v,ev⟩ := left
  obtain ⟨u,hu,ux,uid,j,v',ev'⟩ := right
  obtain rfl := Combine.same_thread (ht.trans hu.symm) (hx.trans ux.symm) (tid.trans uid.symm)
  obtain ⟨B⟩ := book F E ht (by omega)
  obtain ⟨name,inj,_,hn,_⟩ := H.graph
  obtain ⟨_,_,eq,nw,raw⟩ := Prog.own_name hn ev
  obtain ⟨_,_,eq',nd,raw'⟩ := Prog.own_name hn ev'
  cases eq
  cases eq'
  obtain ⟨p,rfl⟩ := drop_index F B ev raw
  obtain ⟨q,rfl⟩ := drop_index F B ev' raw'
  obtain rfl := same_point p q
  exact inj (nw.trans nd.symm)

end Seat
end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.Seat.GiftAt.unique
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.Seat.DropAt.unique
