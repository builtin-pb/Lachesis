import Kernels.DeepSeekRouter.Producer.Link
import Kernels.DeepSeekRouter.Producer.Protocol

/-! # Private-store safety from the completed reduction pairs

The low meeting with number m supplies an offer at m and all earlier
replies. Its own reply is not needed from the peer. Reconstruct both
halves of the key offered by that lane. -/

namespace Lachesis.Router.Producer.Trace
open Front Flow

variable {g : Gate} {k : KLaunch} {S : Launches} {t : S.Thread}

set_option maxHeartbeats 1000000 in
theorem offered (d : Trace g k t) (h : group t = 0) {i : Nat} (hi : i < 12) :
    let p := (d.detail h).proposal i
    d.answers i = p.2.tables ∧ d.offer (7+2*i) = p.1 / 2^32 ∧
      d.offer (8+2*i) = p.2.lowOffer p.1 := by
  unfold answers offer told rendezvous
  simp only [ite_eq_right (show ¬7+2*i < 7 by omega),ite_eq_right (show ¬8+2*i < 7 by omega),dite_eq_left h]
  interval_cases i <;> exact ⟨rfl,rfl,rfl⟩

private theorem peers {d : Trace g k t} {m i : Nat}
    (hj : d.Joined m) (hi : i < 12) (hl : 8+2*i ≤ m) (q : Fin 32) :
    ∃ u : S.Thread, ∃ e : Trace g k u, ∃ hu : group u = 0,
      toLane u = q ∧ (∀ j < i, d.answers j = e.answers j) ∧
      Key.Offered (d.answers i).1 (d.answers i).2 q ((e.detail hu).proposal i).1 := by
  obtain ⟨u,e,hu,hq,earlier,lo,high⟩ := hj (8+2*i) (by omega) hl (by omega) q
  refine ⟨u,e,hu,Fin.ext hq,?_,?_⟩
  · intro j hj
    unfold answers
    rw [earlier _ (by omega) (by omega),earlier (8+2*j) (by omega) (by omega)]
  · obtain ⟨tables,x,y⟩ := e.offered hu hi
    rw [show 8+2*i-1 = 7+2*i by omega,x] at high
    rw [y] at lo
    have same := (earlier (7+2*i) (by omega) (by omega)).trans (congrArg Prod.fst tables)
    refine ⟨_,_,high,lo,rfl,?_⟩
    change _ = if _ = reduxOf (.max 32 false) 0 (d.told (7+2*i)).ins then _ else _
    rw [same]
    rfl

theorem group_bound {d : Trace g k t} {m : Nat} (hj : d.Joined m) (hl : 14 ≤ m)
    (i : Nat) (hi : i < 4) : Key.index (Key.winner (d.answers i)) ≤ 8 := by
  apply Key.group_id_le
  intro q
  obtain ⟨u,e,hu,hq,_,offer⟩ := peers hj (i:=i) (by omega) (by omega) q
  exact ⟨_,hq ▸ (e.detail hu).group hi,offer⟩

theorem expert_offers {d : Trace g k t} {m n : Nat} (hj : d.Joined m) (hn : n < 8)
    (hl : 16+2*n ≤ m) (q : Fin 32) :
    ∃ z, Key.Good 287 z ∧
      Key.Offered (d.answers (4+n)).1 (d.answers (4+n)).2 q z := by
  obtain ⟨u,e,hu,_,same,offer⟩ := peers hj (i:=4+n) (by omega) (by omega) q
  refine ⟨_,(e.detail hu).expert_good ?_ hn,offer⟩
  intro i hi
  have h := group_bound hj (by omega) i hi
  rw [same i (by omega),(e.offered hu (i:=i) (by omega)).1] at h
  exact h

theorem stored_key (d : Trace g k t) (h : group t = 0) (n : Nat) (hn : n < 8) :
    stored (d.detail h) n = Key.index (Key.winner (d.answers (4+n))) := by
  rw [(d.offered h (i:=4+n) (by omega)).1]
  interval_cases n <;> rfl

theorem stored_bound (d : Trace g k t) (h : group t = 0) (n : Nat) (hn : n < 8)
    (hj : d.Joined (16+2*n)) : stored (d.detail h) n < 288 := by
  rw [stored_key d h n hn]
  exact Key.stored_id_lt (expert_offers hj hn le_rfl)

#print axioms stored_bound
end Lachesis.Router.Producer.Trace
