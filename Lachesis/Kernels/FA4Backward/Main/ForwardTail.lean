import Kernels.FA4Backward.Main.ForwardSpare

/-! # No overlap between a pending body instruction and the tail

All blockers of a thread at a stalled prefix belong to one record.
A meeting in that record determines its unique slot. At the one
nonmeeting wait in either tail use the exclusion of word 296. -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Exec Script Warp Named

set_option maxRecDepth 12288
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t : S.Thread}
  {i j pc x : Nat} {a y : Act} {p : Point}

theorem coincide (p : Pending σ D t i) (q : Pending σ D t j)
    (ha : (actions D t)[i]? = some a) (hy : (actions D t)[j]? = some y) :
    ∃ r, shape t a (slot D t i) r ∧ shape t y (slot D t j) r := by
  obtain ⟨a',ha',b,wait,_,n,k,_,v,r,ev,hr,_,sh⟩ := p
  obtain ⟨y',hy',c,stop,_,d,l,_,w,s,ec,hs,_,sy⟩ := q
  cases Option.some.inj (ha'.symm.trans ha)
  cases Option.some.inj (hy'.symm.trans hy)
  obtain ⟨_,_,_,_,ro,_⟩ := σ.hx.upTo
  rcases lt_trichotomy n d with lt|rfl|gt
  · exact (wait.1.1 (stop.1.2.2 _ (Prog.po_own ro ev ec (.inl lt)))).elim
  · cases Option.some.inj (hs.symm.trans hr)
    exact ⟨_,sh,sy⟩
  exact (stop.1.1 (wait.1.2.2 _ (Prog.po_own ro ec ev (.inl gt)))).elim

open private Named.offered_point from Kernels.FA4Backward.Main.NamedRank in
private theorem single_slot (pend : Pending σ D t i) (q : Pending σ D t j)
    (hy : (actions D t)[j]? = some y) (hp : point y = some p)
    (lt : i < j) : False := by
  obtain ⟨a,ha,_⟩ := id pend
  obtain ⟨r,sh,sy⟩ := coincide pend q ha hy
  obtain ⟨o,ins,met⟩ := point_head sy hp
  obtain ⟨x,hx⟩ := Named.offered_point sh met
  have eq := Meeting.location sh met
  simp only [shuffle_slot,Prod.mk.injEq,Loc.meet.injEq,true_and] at eq
  exact (slot_lt ha hx lt).ne eq.symm

private theorem issuer_tail (h : Active D t) (before : σ.Earlier 1)
    (hw : warp t = 12) (lt : i < atStop D t) (le : atStop D t ≤ j)
    (pend : Pending σ D t i) (q : Pending σ D t j) : False := by
  have l := no_last h q
  rw [issuer_length D hw] at l
  have lo := le_of_not_gt fun e => issuer_start h hw before i e pend
  have lt' := lt.trans_le le
  obtain ⟨k,rfl⟩ : ∃ k, j = atStop D t+k := ⟨j-atStop D t,by omega⟩
  rcases k with _|_|_|_|_|_|_|_|_|k
  · exact single_slot pend q (release_at D hw false)
      (p:=.check 1595 0) rfl lt'
  · obtain ⟨_,_,_,atC⟩ := closing h (seat hw.le)
    rw [atClose,ite_eq_left hw] at atC
    exact single_slot pend q atC rfl lt'
  · exact fence_clear D hw (k:=2) (by decide) q
  · exact fence_clear D hw (k:=3) (by decide) q
  · have atA : (actions D t)[atStop D t + 4]? = some (.broadcast 1600 (block t%2)) :=
      close_at D hw 4
    exact single_slot pend q atA rfl lt'
  · have atS : (actions D t)[atStop D t+5]? = some
        (.signal (sharedBytes (Issuer.other t) 296 8) .cluster .release 0) :=
      close_at D hw 5
    refine inactive_step atS ?_ q
    rintro m r ⟨⟨_,rfl⟩,_⟩ y hy z rfl
    simp [signalRecord] at hy
    subst z; rfl
  · have atP : (actions D t)[atStop D t+6]? = some
        (.poll (sharedBytes (block t) 296 8) .cluster false) :=
      close_at D hw 6
    obtain ⟨a,ha,_⟩ := id pend
    obtain ⟨r,sh,⟨⟨_,rfl⟩,_⟩⟩ := coincide pend q ha atP
    exact no_tail hw lo lt ha sh
  · exact fence_clear D hw (k:=7) (by decide) q
  · exact single_slot pend q (release_at D hw true)
      (p:=.check 1609 (Nat.pair 512 0)) rfl lt'
  omega

theorem both_inside (h : Active D t) (before : σ.Earlier 1)
    (mid : inside D t i) (pend : Pending σ D t i) (q : Pending σ D t j) :
    inside D t j := by
  constructor
  · intro hw
    exact lt_of_not_ge fun bad => issuer_tail h before hw (mid.1 hw) bad pend q
  intro low
  have endAt := no_last h q
  have hi : j ≤ atClose D t := by
    rw [atClose,ite_eq_right (by omega : warp t ≠ 12)]
    omega
  rcases hi.lt_or_eq with lt|rfl
  · exact lt
  obtain ⟨_,_,_,atC⟩ := closing h (seat low.le)
  exact (single_slot pend q atC rfl (mid.2 low)).elim

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.both_inside
