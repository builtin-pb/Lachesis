import Kernels.FA4SplitContext.CombineBetween

/-! # After the first arrival a CTA word has a single possible store site -/

namespace Lachesis.FA4SplitContext.Combine.Shared
open Front Flow Prepare Exec
open Dispatch (Location Record)
variable {S : Launches} {c : Call} {p f a : Launched} {t : S.Thread}
  {H : History c S p f a} {i j k n l m b pc x : Nat} {z : State}
  {R : Replies} {r : Record} {P : Path H t (Combine.trace t c p a b R) z 790} {w : H.E}

theorem not_array {x' : Buffer} {off} :
    addr x j ∉ source c p.ℓ x' off n := by
  intro hit
  obtain ⟨g,hg,rfl'⟩ := List.mem_map.mp hit
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hg
  unfold arrayLoc at rfl'
  cases h : p.ℓ.allocLoc 1 (c.base x'+(off+k)) with
  | none => rw [h] at rfl'; cases rfl'
  | some a =>
    obtain ⟨_,_,_,_,rfl⟩ := KLaunch.allocLoc_heap h
    rw [h] at rfl'; cases rfl'

theorem Writer.post (W : Writer H w x n t i r) (ht : t.1.val = 2)
    (hr : (H.runs t)[i]? = some r) (epoch : 0 < H.barIndex t i)
    (checked : Checked P (secondBar t c p a b+1)) :
    (Point P i (firstBar t c p a b+17) ∧ addr x n ∈ logBytes t) ∨
    (Point P i (firstBar t c p a b+18) ∧ t.2.2.val%32 = 0 ∧ addr x n ∈ indexBytes t) ∨
    ∃ k, addr x n ∈ stage t k := by
  have last (pos : secondBar t c p a b < P.done.length)
      (late : P.along.pos (secondBar t c p a b) < i) : ∃ k, addr x n ∈ stage t k := by
    have low : 23 ≤ secondBar t c p a b := by
      have := first_size t c p a b
      have := second_gt t c p a b
      omega
    rcases W.after ht hr second_index (.inr rfl) low pos late with ⟨h,_⟩|⟨h,_⟩|yes
    · omega
    · omega
    exact yes
  rcases le_or_gt i P.pre.length with le|later
  · obtain ⟨j,e,pt,hx,shape⟩ := at_point P le hr W.event
    have lo : firstBar t c p a b < j :=
      lt_of_not_ge fun early => epoch.ne' (before_round pt early)
    rcases Nat.lt_trichotomy j (secondBar t c p a b) with hi|rfl|gt
    · rcases middle lo hi hx with quiet|⟨rfl,rfl⟩|⟨lead,rfl,rfl⟩|⟨_,_,rfl⟩
      · exact .inr (.inr (W.cold (quiet shape)))
      · obtain ⟨_,_,s⟩ := shape
        exact .inl ⟨pt,(W.single s).1⟩
      · exact .inr (.inl ⟨pt,lead,(W.single shape).1⟩)
      obtain ⟨_,_,s⟩ := shape
      exact (not_array (W.single s).1).elim
    · exact (W.at_bar (pt.shape second_index hr)).elim
    have v := pt.through le_rfl
    exact .inr (.inr (last (gt.trans_le v.1) (v.2 _ gt)))
  obtain ⟨_,_,_,ev⟩ := W.seen
  have len : secondBar t c p a b < P.done.length := checked.later ev later
  obtain ⟨_,_,small,_⟩ := action P (List.getElem?_eq_getElem len)
  exact .inr (.inr (last len (small.trans later)))

theorem Writer.index (W : Writer H w x n t i r) (A : Active c t b)
    (hr : (H.runs t)[i]? = some r) (checked : Checked P (secondBar t c p a b+1))
    (hn : 1024 ≤ n) (small : n < 1152) :
    Point P i (firstBar t c p a b+18) ∧ t.2.2.val%32 = 0 ∧ addr x n ∈ indexBytes t := by
  have bound := (H.combine_thread A.third).1
  have epoch : 0 < H.barIndex t i := by
    rcases le_or_gt i P.pre.length with le|later
    · obtain ⟨j,_,pt,_⟩ := at_point P le hr W.event
      rcases Nat.lt_trichotomy j (firstBar t c p a b) with lt|rfl|gt
      · rcases pre_arrival pt lt hr with cold|⟨_,shape⟩
        · obtain ⟨_,hit⟩ := W.cold cold
          exact (small.not_ge (ring_above hit)).elim
        unfold initialLog logs at shape
        split at shape
        · obtain ⟨_,eq⟩ := shape
          exact (hn.not_gt (below (W.copy eq).1 bound)).elim
        exact (hn.not_gt (below (W.single shape).1 bound)).elim
      · exact (W.at_bar (pt.shape first_index hr)).elim
      have v := pt.through le_rfl
      exact after_first A.third (gt.trans_le v.1) (v.2 _ gt)
    obtain ⟨_,_,_,ev⟩ := W.seen
    have len : secondBar t c p a b < P.done.length := checked.later ev later
    obtain ⟨_,_,small,_⟩ := action P (List.getElem?_eq_getElem len)
    exact Nat.zero_lt_one.trans (after_second A.third len (small.trans later))
  rcases W.post A.third hr epoch checked with ⟨_,hit⟩|index|⟨_,hit⟩
  · exact (hn.not_gt (below hit (by unfold producer; omega))).elim
  · exact index
  exact (small.not_ge (ring_above hit)).elim

end Lachesis.FA4SplitContext.Combine.Shared
