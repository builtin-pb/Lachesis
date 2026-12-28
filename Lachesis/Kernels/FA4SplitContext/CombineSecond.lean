import Kernels.FA4SplitContext.CombineRounds
import Kernels.FA4SplitContext.CombinePosts

/-! # The second CTA barrier follows exactly fifteen warp rounds -/

namespace Lachesis.FA4SplitContext.Combine
open Front Flow Prepare
open Dispatch (Location Record)
variable {S : Launches} {c : Call} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i j k n l m b pc : Nat} {z : State}
  {R : Replies} {x : Entry Location} {r : Record}

private theorem plain_post
    (lo : firstBar t c p a b+17 ≤ i) (hi : i < secondBar t c p a b)
    (hx : (trace t c p a b R)[i]? = some x) (h : x.shape m r) :
    x.reply r ∧ x.meets = 0 ∧ r.own.length < 4 ∧ ∀ l o ins, Ev.meet l o ins ∉ r.own.flatten := by
  rcases post_at lo hi hx with ⟨_,rfl⟩|⟨_,_,rfl⟩|⟨_,_,rfl⟩
  · obtain ⟨_,_,rfl⟩ := h
    exact ⟨trivial,rfl,by simp,by simp⟩
  · cases h
    exact ⟨trivial,rfl,by simp,by simp⟩
  obtain ⟨_,_,rfl⟩ := h
  exact ⟨trivial,rfl,by simp,by simp⟩

private theorem post_meets (h : firstBar t c p a b+17 ≤ i) (hi : i ≤ secondBar t c p a b) :
    meetings ((trace t c p a b R).take i) =
      meetings ((trace t c p a b R).take (firstBar t c p a b+17)) := by
  induction i, h using Nat.le_induction with
  | base => rfl
  | succ i lo ih =>
    have lim : i < (trace t c p a b R).length :=
      lt_trans hi (List.getElem?_eq_some_iff.mp second_index).1
    have hx := List.getElem?_eq_getElem lim
    have zero : (trace t c p a b R)[i].meets = 0 := by
      rcases post_at lo hi hx with ⟨_,eq⟩|⟨_,_,eq⟩|⟨_,_,eq⟩ <;> rw [eq] <;> rfl
    rw [more hx,zero,Nat.add_zero,ih (by omega)]

variable (F : Frame H) (G : Supply H) (U : H.Units) (A : Active c t b) (P : Lane H t b z)
include F G U A P

theorem second_seat : Seat P (secondBar t c p a b) (scanCount b+16) 323 (fun _ => 0) := by
  obtain ⟨ready,past,count⟩ := synced F G U b (i:=15) le_rfl t z A P
  apply Meeting.barrier0.seat A.third second_index
  · rw [post_meets (i:=secondBar t c p a b) (by unfold secondBar; omega) le_rfl]
    exact count
  · refine ready.advance ?_
    intro j lo hi x hx i r pt hr shape vis
    exact (plain_post lo hi hx shape).1
  intro i j pt lt k d q o ins hit
  rcases lt_or_ge j (firstBar t c p a b + 17) with early|later
  · exact past pt early hit
  obtain ⟨r,hr,hx⟩ := Option.bind_eq_some_iff.mp (id hit)
  obtain ⟨st,hs,hj⟩ := Option.bind_eq_some_iff.mp hx
  have mem := List.mem_flatten.mpr ⟨st,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩
  have small : j < (trace t c p a b (expected H t b)).length :=
    lt_trans lt (List.getElem?_eq_some_iff.mp second_index).1
  have hx := List.getElem?_eq_getElem small
  exact ((plain_post later lt hx (pt.shape hx hr)).2.2.2 _ _ _ mem).elim

theorem index_checked : Checked P (secondBar t c p a b + 1) := by
  refine Meeting.barrier0.advance F A.third second_index (second_seat F G U A P) ?_
  intro u same sameX warp i k j o ins hit seen
  have B := A.peer same sameX
  obtain ⟨y,⟨Q⟩⟩ := lane H B
  have loc : (S.prog.env t).meet full (scanCount b+16) = (S.prog.env u).meet full (scanCount b+16) := by
    rw [History.meet,History.meet,same,sameX,warp]
  rw [loc] at hit
  exact (second_seat F G U B Q).identify hit seen

end Lachesis.FA4SplitContext.Combine
