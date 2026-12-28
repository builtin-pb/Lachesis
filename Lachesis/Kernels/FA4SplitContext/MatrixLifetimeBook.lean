import Kernels.FA4SplitContext.MatrixLifetimeRanks

/-! # Warp 12 has the same allocation and release positions for work and padding -/
namespace Lachesis.FA4SplitContext.Tile.Matrix.Tensor
open Front Flow Exec Prepare
open Dispatch (Location Record)
variable {c : FA4SplitContext.Call} {S : Launches} {p f a : Launched}
  {H : History c S p f a} {t : S.Thread} {s z : State} {r : Record}
  {x i j k m n q pc row col : Nat} {o : Offer} {ins : Offers}
  {e w d : H.E} {y : Ev Location}

namespace Seat

structure Book (H : History c S p f a) (t : S.Thread) where
  launch : t.1.val = 1
  warp : t.2.2.val/32 = 12
  xs : List (Entry Location)
  rest : List (Entry Location)
  state : State
  fuel : Nat
  plan : W15.Table
  stop : Nat
  path : Combine.Path H t xs state fuel
  ok : W15.Exact path
  table : W15.Script H t plan stop 0 xs
  ranks : Ranks plan stop
  head : requesting c t ++ [initialGrant t] <+: rest
  tail : xs = rest ++ Matrix.close (S.prog.env t) t.2.1.val

theorem book (F : Frame H) (E : W15.Election H) (ht : t.1.val = 1) (hw : t.2.2.val/32 = 12) :
    Nonempty (Book H t) := by
  obtain ⟨G,D,R⟩ := W15.inputs F E
  have zero := handles F t.2.1.val t ht rfl hw
  obtain ⟨xs,z,n,P,ok,choice⟩ := visible F D G R ht hw (handles F _)
  have pref : requesting c t ++ [initialGrant t] <+: Matrix.opening c p t := by
    simp only [requesting,initialGrant,Matrix.opening,boot,acquire,
      List.append_assoc,List.cons_append,List.nil_append]
    exact ⟨_,rfl⟩
  rcases choice with ⟨_,rfl⟩|⟨b,hb,_,hi,rfl⟩
  · refine ⟨⟨ht,hw,_,Matrix.opening c p t ++ [Prepare.read 1517 (params t 17) c.batch],_,_,_,_,P,ok,
      idle_plan F D ht zero,idle_ranks,pref.trans (List.prefix_append ..),?_⟩⟩
    simp only [resting,List.append_assoc,List.cons_append,List.nil_append]
  refine ⟨⟨ht,hw,_,_,_,_,_,_,P,ok,live_plan F D G R ht zero hb hi,live_ranks _,?_,rfl⟩⟩
  exact (((pref.trans (List.prefix_append ..)).trans
    (List.prefix_append ..)).trans (List.prefix_append ..)).trans (List.prefix_append ..)

noncomputable def relinquishing (t : S.Thread) :=
  collective (S.prog.env t) 2159 0 (relinquish (S.prog.env t) t.2.1.val)
noncomputable def releasing (t : S.Thread) :=
  collective (S.prog.env t) 2162 (Nat.pair 512 0) (Matrix.free (S.prog.env t) t.2.1.val)

namespace Book
variable (B : Book H t)

theorem grant_get : B.xs[(requesting c t).length]? = some (initialGrant t) := by
  obtain ⟨ys,h⟩ := B.head
  rw [B.tail,← h,List.append_assoc,List.append_assoc,
    List.getElem?_append_right le_rfl,Nat.sub_self]
  rfl

theorem grant_rank : meetings (B.xs.take (requesting c t).length) = 6 := by
  obtain ⟨ys,h⟩ := B.head
  rw [B.tail,← h,List.append_assoc,List.append_assoc,List.take_append_of_le_length le_rfl,List.take_length]
  have total := (before_read (accept:=fun _ => True) B.launch H).total
  have eq : beforeRead c t = requesting c t ++
      [initialGrant t,named (S.prog.env t) 1363 2 416 true] := by
    simp only [beforeRead,requesting,initialGrant,List.append_assoc,List.cons_append,List.nil_append]
  rw [eq,W15.meetings_append,Nat.zero_add] at total
  change meetings (requesting c t) + 2 = 8 at total
  omega

theorem hand_get : B.xs[B.rest.length]? = some (relinquishing t) := by
  rw [B.tail,List.getElem?_append_right le_rfl,Nat.sub_self]
  rfl

theorem gate_get :
    B.xs[B.rest.length+1]? = some (named (S.prog.env t) 2160 2 416 true) := by
  rw [B.tail,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  rfl

theorem free_get : B.xs[B.rest.length+2]? = some (releasing t) := by
  rw [B.tail,List.getElem?_append_right (Nat.le_add_right _ _),Nat.add_sub_cancel_left]
  rfl

theorem last_ranks : meetings (B.xs.take B.rest.length)+3 = B.stop ∧
    meetings (B.xs.take (B.rest.length+2))+1 = B.stop := by
  have total := B.table.total
  rw [B.tail,W15.meetings_append,Nat.zero_add] at total
  change meetings B.rest + 3 = B.stop at total
  have base : B.xs.take B.rest.length = B.rest := by simp [B.tail]
  have two : meetings (B.xs.take (B.rest.length+2)) = meetings B.rest + 2 := by
    rw [List.take_add_one,B.gate_get,W15.meetings_append,
      List.take_add_one,B.hand_get,W15.meetings_append,base]
    rfl
  rw [two,base]
  exact ⟨total,total⟩

theorem locate (ev : H.X.ev w = .own t (t,i) k y) (hr : (H.runs t)[i]? = some r)
    (h : Room.sitePC pc) {arg : Nat}
    (mark : (r.own[0]?).bind (·[0]?) =
      some (.meet ((S.prog.env t).meet full m) ⟨pc,arg⟩ ins)) :
    Combine.Point B.path i (requesting c t).length ∨
      Combine.Point B.path i B.rest.length ∨ Combine.Point B.path i (B.rest.length+2) := by
  obtain ⟨j,a,pt,get,shape⟩ := Combine.at_point B.path (B.ok.checked.seen ev) hr (by
    rintro rfl; cases mark)
  have role := B.table.locate get
  rw [Nat.zero_add] at role
  have mem : Ev.meet ((S.prog.env t).meet full m) ⟨pc,arg⟩ ins ∈ r.own.flatten := by
    obtain ⟨st,hs,hy⟩ := Option.bind_eq_some_iff.mp mark
    exact List.mem_flatten.mpr ⟨_,List.mem_of_getElem? hs,List.mem_of_getElem? hy⟩
  have one : a.meets = 1 := by
    cases role with
    | plain _ quiet | pinned _ quiet => exact (quiet _ shape _ _ _ mem).elim
    | speaks count => exact count
  have eq := congrArg Offer.site (role.predict shape mem).2
  change pc = _ at eq
  rw [eq] at h
  rcases B.ranks _ h with atGrant|atHand|atRelease
  · have same := rank_eq get B.grant_get one rfl (atGrant.trans B.grant_rank.symm)
    exact .inl (same ▸ pt)
  · have same := rank_eq get B.hand_get one rfl (Nat.add_right_cancel (atHand.trans B.last_ranks.1.symm))
    exact .inr (.inl (same ▸ pt))
  have same := rank_eq get B.free_get one rfl (Nat.add_right_cancel (atRelease.trans B.last_ranks.2.symm))
  exact .inr (.inr (same ▸ pt))

end Book
end Seat
end Lachesis.FA4SplitContext.Tile.Matrix.Tensor
#print axioms Lachesis.FA4SplitContext.Tile.Matrix.Tensor.Seat.Book.locate
