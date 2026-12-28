import Kernels.FA4SplitContext.W15Gate

/-! # A common number of rendezvous even when actions differ by lane -/

namespace Lachesis.FA4SplitContext.W15
open Front Flow Prepare
open Dispatch (Location Record)
variable {c : Call} {S : Launches} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i j k b m n pc stop : Nat} {live : Bool}
  {xs : List (Entry Location)} {z : State} {x y : Entry Location} {r : Record}

structure Track (H : History c S p f a) (t : S.Thread) (live : Bool) (stop : Nat)
    (xs : List (Entry Location)) : Prop where
  ht : t.1.val = 1
  prefix_ : Tile.opening c t <+: xs
  order : Ordered xs
  size : meetings xs = stop
  one : ∀ x ∈ xs, x.meets ≤ 1
  kind : ∀ x ∈ xs, x ∈ Tile.opening c t ∨ Gate t live x
  active : live = true ↔ t.2.1.val < c.tickets c.batch
  run : live = true → ∃ b j, xs = Tile.working c p f t b j
  send : live = true → Fin.ofNat 32 (f.ℓ.leader t.2.1.val 15 full) = (S.prog.env t).lane →
    Tile.release 733 (Tile.shared t.2.1.val 2368 8) ∈ xs
  ret : live = true → Tile.release 739 (Tile.shared t.2.1.val 2376 8) ∈ xs

private theorem opening_plan (H : History c S p f a) (ht : t.1.val = 1) :
    Script H t (table c 0 0 (fun _ => True)) 6 0 (Tile.opening c t) := by
  unfold Tile.opening
  rw [← List.cons_append]
  refine (start H ht).append (prologue H (w:=15) ?_ ?_)
  all_goals intro i hi; interval_cases i <;> rfl

private theorem opening_one (H : History c S p f a) (ht : t.1.val = 1)
    (hx : x ∈ Tile.opening c t) : x.meets ≤ 1 := by
  obtain ⟨_,h⟩ := List.mem_iff_getElem?.mp hx
  exact ((opening_plan H ht).locate h).one

theorem track_idle (H : History c S p f a) (F : Frame H) (D : Domains H)
    (ht : t.1.val = 1) (idle_ : c.tickets c.batch ≤ t.2.1.val) : Track H t false 13 (Tile.resting c p t) := by
  refine ⟨ht,⟨_,rfl⟩,idle_order ..,by simpa using (idle F D ht).total,?_,fun _ => Gate.idle,
    by simp [idle_.not_gt],by simp,by simp,by simp⟩
  intro y hy
  exact (Gate.idle hy).elim (opening_one H ht) Gate.one

theorem track_live (F : Frame H) (D : Domains H) (ht : t.1.val = 1)
    (warp : t.2.2.val/32 = 15) (live : t.2.1.val < c.tickets c.batch)
    (answer : Answer H t.2.1.val j) :
    Track H t true (next b+8+1) (Tile.working c p f t b j) := by
  refine ⟨ht,⟨_,rfl⟩,order ..,?_,?_,fun _ => Gate.active,iff_of_true rfl live,fun _ => ⟨_,_,rfl⟩,?_,?_⟩
  · rw [separate,meetings_append]
    have size := (send (b:=b) F D ht warp answer).total
    have z : meetings (out t.2.1.val c.batch) = 0 := rfl
    rw [z,Nat.add_zero]
    exact (Nat.zero_add _).symm.trans size
  · intro y hy
    exact (Gate.active hy).elim (opening_one H ht) Gate.one
  · intro _ winner
    simp only [Tile.working,Tile.send,warp,winner,if_true,List.mem_append,List.mem_cons]
    tauto
  intro _
  simp only [Tile.working,Tile.send,Tile.back,List.mem_append,List.mem_cons]
  tauto

namespace Track
set_option maxRecDepth 16384
set_option maxHeartbeats 500000

variable (A : Track H t live stop xs)
include A

theorem rank_open (h : j < (Tile.opening c t).length) : meetings (xs.take j) < 6 := by
  obtain ⟨ys,he⟩ := A.prefix_
  rw [← he,List.take_append_of_le_length h.le]
  have le : j ≤ 30 := Nat.le_of_lt_succ h
  have total : meetings (Tile.opening c t) = 6 := by simpa using (opening_plan H A.ht).total
  have hx : (Tile.opening c t)[30]? = some (Tile.adjust (S.prog.env t) 180 (some 1,.wg t.2.1.val (t.2.2.val/128))) := rfl
  have base := before_meet hx (show 30 < (Tile.opening c t).length from Nat.ble_eq.mp rfl)
  rw [List.take_length,total] at base
  change meetings ((Tile.opening c t).take 30) + 1 ≤ 6 at base
  have eq := List.take_append_drop j ((Tile.opening c t).take 30)
  rw [List.take_take,Nat.min_eq_left le] at eq
  have more := congrArg meetings eq
  rw [meetings_append] at more
  omega

theorem rank_late (h : (Tile.opening c t).length ≤ j) : 6 ≤ meetings (xs.take j) := by
  have eq := List.take_append_drop (Tile.opening c t).length (xs.take j)
  rw [List.take_take,Nat.min_eq_left h] at eq
  have more := congrArg meetings eq
  have base : meetings (xs.take (Tile.opening c t).length) = 6 := by
    obtain ⟨ys,he⟩ := A.prefix_
    rw [← he,List.take_append_of_le_length le_rfl,List.take_length]
    simpa using (opening_plan H A.ht).total
  rw [meetings_append] at more
  omega

theorem gate (hx : xs[j]? = some x) (le : 6 ≤ meetings (xs.take j)) : Gate t live x := by
  rcases A.kind x (List.mem_of_getElem? hx) with h|g
  · obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp h
    have small := (List.getElem?_eq_some_iff.mp hit).1
    have first : xs[i]? = some x := by
      obtain ⟨ys,he⟩ := A.prefix_
      rwa [← he,List.getElem?_append_left small]
    have lt : i < j := small.trans_le (le_of_not_gt fun k => (A.rank_open k).not_ge le)
    exact (lt_irrefl _ ((tags_lt A.order first hx).mp lt)).elim
  exact g

theorem encounter (h : 6 ≤ m) (lt : m < stop) :
    ∃ j pc v, xs[j]? = some (Prepare.exchange (S.prog.env t) pc v) ∧
      meetings (xs.take j) = m ∧ pc ≤ 728 := by
  obtain ⟨j,x,hx,rank,one⟩ := ordinal A.one (lt.trans_eq A.size.symm)
  obtain ⟨pc,lev,v,rfl⟩ := (A.gate hx (rank ▸ h)).speaks one
  exact ⟨_,_,_,hx,rank,lev⟩

theorem separated (ht : t.1.val = 1)
    (P : Combine.Path H t xs z n) {u : Nat} {rec : Record}
    (hr : (H.runs t)[u]? = some rec)
    (meeting : ∃ ins, Ev.meet ((S.prog.env t).meet full 5) ⟨180,0⟩ ins ∈ rec.own.flatten)
    (prior : u < i) (le : i ≤ P.pre.length)
    (mark : Combine.Point P i j) (hx : xs[j]? = some x) : 6 ≤ meetings (xs.take j) := by
  apply A.rank_late
  by_contra! lt
  obtain ⟨v,mem⟩ := meeting
  obtain ⟨k,y,g,hy,shape⟩ := Combine.at_point P (prior.le.trans le) hr (by rintro rfl; simp at mem)
  have first := (g.order mark).mp prior
  have role := (prefix_point P A.prefix_ (opening_plan H ht) (first.trans lt) hy).1
  have eq := (role.predict shape mem).1
  have one : y.meets = 1 := by
    cases role with
    | speaks e => exact e
    | plain _ h | pinned _ h => exact (h _ shape _ _ _ mem).elim
  have lower := before_meet hy first
  have upper := A.rank_open lt
  omega

end Track
end Lachesis.FA4SplitContext.W15

#print axioms Lachesis.FA4SplitContext.W15.Track.encounter
