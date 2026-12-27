import Kernels.SparseAttention.Around

/-! # The elected initialization writes and the unique launch record -/

namespace Lachesis.SparseAttention.History
open Front Warp

variable {k : KLaunch} {d : KDecoded} {t : Thread k} {H : History k d}
    {i j n m pc : Nat} {r : Rec}

theorem Target.reserve (goal : H.Target t n r) (hw : wp t = 2) : H.InPlace t n r := by
  have first := goal.begin
  rw [Tree.prepare,ite_eq_left hw] at first
  have granted : H.Find t n 3 [] (Tree.barWarp t 119 (H.receive t)) := by
    refine first.through goal ?_ ?_
    · intro x hx; exact quiet_grant hx
    · intro j x hj hx here; exact ⟨H.grant_ok hw hj hx here,rfl⟩
  obtain ⟨j,le,x,note,hj,hx,_⟩ := granted.action goal
  have e : x.recd = Tree.meetRecord t 3 119 0 true true [] true x.told := hx.2.2.2
  have quiet : Quiet x.recd := by rw [e]; exact Quiet.meeting Quiet.empty
  rcases le.lt_or_eq with lt|rfl
  swap
  · obtain rfl := Option.some.inj (goal.at_.symm.trans hj)
    exact .inl quiet
  have meet : MeetR x.recd (.meet t.1 (wp t) full 3) ⟨119,0⟩ x.told.ins := by
    rw [e]
    exact ⟨0,0,Tree.meetRecord_offer ..⟩
  have site : (H.st t j).pc = 119 := (offer_site hj meet).symm
  have bound : 8 ≤ j := by
    by_contra! low
    have h := (H.common_at t).earlier low hj (goal.past.mono lt.le) meet
    obtain ⟨_,hc⟩ := H.count hj meet
    have := (Loc.meet.inj hc).2.2.2
    omega
  have len := (List.getElem?_eq_some_iff.mp goal.at_).1
  obtain ⟨lo,hi⟩ := edge site.ge (by omega) (by omega)
  exact goal.tail (by simp [bank,hw]) (by omega) lt lo hi ((notices_same hj quiet).trans note)

theorem in_place (at_ : (H.runs t)[n]? = some r) (past : H.Past t n) (early : n < H.start t) :
    H.InPlace t n r := by
  by_cases quiet : Quiet r
  · exact .inl quiet
  have wanted : H.Target t n r := ⟨past,early,at_,quiet⟩
  have h := wanted.begin
  rcases (show wp t = 0 ∨ wp t = 1 ∨ wp t = 2 ∨ 3 ≤ wp t by omega) with hw|hw|hw|hw
  · rw [Tree.prepare,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_left hw] at h
    exact h.publish wanted (fun u hu => H.control u (hu.trans hw)) (by simp [bank,hw])
  · rw [Tree.prepare,ite_eq_right (by omega),ite_eq_left hw] at h
    exact h.publish wanted (fun u hu => H.pipeline u (hu.trans hw)) (by simp [bank,hw])
  · exact wanted.reserve hw
  · rw [Tree.prepare,ite_eq_right (by omega),ite_eq_right (by omega),ite_eq_right (by omega)] at h
    have no : bank t = [] := by unfold bank; split_ifs <;> first | rfl | omega
    exact h.finish wanted le_rfl (by rw [no]; rfl) (fun u hu => H.direct u (by omega))

end Lachesis.SparseAttention.History
#print axioms Lachesis.SparseAttention.History.in_place
