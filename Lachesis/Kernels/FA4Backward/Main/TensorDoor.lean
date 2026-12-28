import Kernels.FA4Backward.Main.TensorMessage

/-! # Barrier five publishes the allocation to all consumer warps -/

namespace Lachesis.Backward.Main.Tensor
open Front Setup Script Exec Forward Named

set_option maxRecDepth 16000
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {t u : S.Thread}
  {H : History S} {f g q e : H.E} {i j n k c : Nat} {pos : S.Thread → Nat → Nat}
  {b : BarId} {x : Ev Place}


theorem grant_seen
    (emb : ∀ t, Active D t →
      (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t))
    (ok : H.Sound) (h : Active D t) (hw : warp t = 12) (lead : lane t = 0)
    (ha : H.X.ev e = .own t (t,pos t (atGate D t)) 2 x) :
    ∃ g, GrantCells D H pos (block t) g ∧ H.X.BaseCause g e := by
  have lt : pos t (atTake D t) < pos t (atGate D t) :=
    (emb t h).mono (by rw [atGate,ite_eq_left hw]; omega)
  obtain ⟨r,m,hr,hs,ok'⟩ := (emb t h).prior ⟨_,_,_,ha⟩ lt (take_at D hw)
  have gnt : Handle.Grant H t (pos t (atTake D t)) := ⟨m,r,hr,hs.1,ok' _ rfl⟩
  rcases Nat.mod_two_eq_zero_or_one (block t) with even | odd
  · obtain ⟨b,v,stage⟩ := cells_stage gnt lead even
    obtain ⟨g,hg⟩ := H.earlier ha (.inl lt) stage
    exact ⟨g,⟨t,h,hw,lead,by omega,b,v,hg⟩,BaseCause.of_allocator
      (H.po hg ha (.inl lt)) (by simp [allocator,tcgen05,acc?,hg])⟩
  obtain ⟨v,stage,_⟩ := Alloc.odd_stores lead odd hs.1 (ok' _ rfl)
  obtain ⟨z,hz⟩ := H.earlier ha (n:=2) (j:=0)
    (z:=.acc ⟨[Alloc.hand (block t)],.read (.strong .relaxed .cluster)
      (.wait (.cmp .ne 8 false 0 false)) v⟩) (.inl lt) (by rw [ownAt,hr]; simp [stage])
  obtain ⟨g,hg,hop⟩ := message emb ok hz (H.po hz ha (.inl lt))
  exact ⟨g,hg,_,.single (.inr (.inl hop)),.refl⟩

theorem after_grant
    (emb : ∀ t, Active D t →
      (schedule (actions D) (finish D) t).Embedding H t (actions D t) (pos t))
    (ok : H.Sound) (prot : (plan D H pos).Protocol Word.mode H.X)
    (h : Active D t) (st : Seat t 5) (past : H.Present t (pos t i)) (lt : atGate D t < i) :
    ∃ g q v w, GrantCells D H pos (block t) g ∧
      H.X.ev q = .own t (t,pos t (atGate D t)) 3 (waitFor (block t) 5 v w) ∧ H.X.BaseCause g q := by
  obtain ⟨q,v,w,hq,wait⟩ := passed_barrier emb h st (gate_at D st) past ((emb t h).mono lt)
  obtain ⟨u,hu,hw,lead,pair,parity⟩ := pick_leader h ⟨block t%2,by omega⟩
  have same : block u = block t := by
    have : block t-block t%2 = block u-block u%2 := Loc.hand.inj (Prod.mk.inj pair).2
    change block u%2 = block t%2 at parity
    omega
  have su := doorSeat hw
  have count : phase D u 5 (atGate D u) < phase D t 5 (atGate D t) + 1 := by
    rw [phase_gate,phase_gate]; decide
  obtain ⟨a,b,ha,via⟩ := wait.from_tag (gate_at D su) count prot plan.named_arr
    (.inr (.inr wait)) hu same su
  obtain ⟨g,hg,ge⟩ := grant_seen emb ok hu hw lead ha
  rw [same] at hg
  exact ⟨g,q,v,w,hg,hq,ge.path via⟩

end Lachesis.Backward.Main.Tensor
#print axioms Lachesis.Backward.Main.Tensor.after_grant
