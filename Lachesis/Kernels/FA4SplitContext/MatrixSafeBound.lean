import Kernels.FA4SplitContext.MatrixLifetimeEffects
import Kernels.FA4SplitContext.MatrixSafePayload

/-! # The two allocator accesses cover precisely the physical tile -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow Exec Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {s z : State} {r : Record}
  {x i j k m n q pc row col : Nat} {o : Offer} {ins : Offers}
  {e w d : H.E} {y : Ev Location}

namespace Seat
variable {b : Access Location H.E .unit} {v : Val} {l : Location}
  {op : Upd}

theorem accesses (ev : H.X.ev w=.own t (t,i) k (.acc ⟨Matrix.cells x 0 n,
    .rmw .weak op none v⟩)) (lo : row<128) (hi : col<n) :
    H.X.In w (some 1,.cell x row col) := by
  rw [In,fp_own ev]
  apply List.mem_map.mpr
  refine ⟨(some 1,.cell x row col),?_,rfl⟩
  exact List.mem_map_of_mem (f:=(some 1,·)) (cell_rectangle.mpr ⟨rfl,lo,Nat.zero_le _,by omega⟩)

theorem touched (ev : H.X.ev w=.own t (t,i) k (.acc ⟨Matrix.cells x 0 n,
    .rmw .weak op none v⟩)) (hit : H.X.In w l) :
    ∃ row col, l=(some 1,.cell x row col) ∧ row<128 ∧ col<n := by
  rw [In,fp_own ev] at hit
  obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hit
  change z ∈ Matrix.cells x 0 n at hz
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp hz
  obtain ⟨row,lo,col,hi,rfl⟩ := mem_rectangle.mp hw
  exact ⟨row,0+col,rfl,lo,by omega⟩

theorem DropAt.prior (h : DropAt H x w) (F : Frame H) (E : W15.Election H) :
    ∃ e, GiftAt H x e ∧ H.X.BaseCause e w := by
  obtain ⟨t,ht,rfl,tid,i,v,ev⟩ := h
  obtain ⟨B⟩ := book F E ht (by omega)
  obtain ⟨_,_,eq,raw⟩ := H.own ev
  cases eq
  obtain ⟨pt,_⟩ := drop_index F B ev raw
  have le := B.head.length_le
  rw [List.length_append,List.length_singleton] at le
  obtain ⟨lt,r,hr,hs,ok⟩ := pt.prior (by omega) B.grant_get
  have lead : (S.prog.env t).leads := (leads H ht).mpr (by omega)
  obtain ⟨s,u,_,_,_,_,_,rfl⟩ := collective_done hs ok
  obtain ⟨s',u',n,eq,_⟩ := grant_ok H ht lead hs
    (b:=⟨[(S.prog.env t).meet full s.meets],.rmw .weak .rendezvousArrive none (u.own 0)⟩)
    (by simp [syncEvs])
  rw [eq] at hr
  have seen := H.visible_before ev lt hr
  obtain ⟨e,grant⟩ := seen (k:=3) (j:=0) rfl
  exact ⟨e,⟨t,ht,rfl,tid,_,n,_,grant⟩,.of_po_acc (H.po grant ev (.inl lt)) grant ev⟩

theorem GiftAt.drop (gift : GiftAt H x d) (released : DropAt H x w)
    (F : Frame H) (E : W15.Election H) : H.X.BaseCause d w := by
  obtain ⟨_,h,ca⟩ := released.prior F E
  rwa [gift.unique F E h]

theorem GiftAt.hit (gift : GiftAt H x w) (lo : row<128) (hi : col<512) :
    H.X.In w (some 1,.cell x row col) := by
  obtain ⟨_,_,_,_,_,_,_,ev⟩ := gift
  exact accesses ev lo hi

end Seat
end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
