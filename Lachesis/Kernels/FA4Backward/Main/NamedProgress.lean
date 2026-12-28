import Kernels.FA4Backward.Main.NamedPending

/-! # Completion of the common path, even in a stall

Take a putative blocked action in the common prefix. Induct on its
instruction address. All earlier addresses have already passed in all
warps. Every peer at this same warp instruction has at least arrived.
For a cluster wait, both CTAs have passed the strictly earlier send. -/

namespace Lachesis.Backward.Main.Named
open Front Setup Script Exec

set_option maxRecDepth 12000
set_option maxHeartbeats 1500000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t u : S.Thread}
  {i j k : Nat} {x y : Point}

private theorem Visited.arrived (visit : Visited σ D t i)
    (h : Active D t) (atI : PointAt D t i x) : σ.H.Arrived t (slot D t i) := by
  obtain ⟨_,a,ha,pt⟩ := atI
  obtain ⟨n,r,hr,cov,sh,_,ok⟩ := visit _ ha
  have form : x.form t (slot D t i) r := by
    cases a with
    | handle | localStep => cases pt
    | broadcast => cases pt; exact sh
    | check => cases pt; exact sh.2
  obtain ⟨_,_,met⟩ := Point.head form
  have recOK := Meeting.scheduled h (List.mem_of_getElem? ha) sh met
  obtain ⟨st,hs,s,v,hv⟩ := recOK.sent ok
  obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hs
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hv
  have atJ : ownAt σ.H.runs t n k j = some (.acc ⟨[(S.prog.env t).meet full (slot D t i)],
      .rmw s .rendezvousArrive none v⟩) := by
    rw [ownAt,hr,Option.bind_some,hk,Option.bind_some,hj]
  obtain ⟨e,he⟩ := cov atJ
  exact ⟨e,_,_,_,_,he⟩

end Lachesis.Backward.Main.Named

namespace Lachesis.Backward.Main.Cluster
open Front Setup

open private at_index pair_in from Kernels.FA4Backward.Main.NamedIndex in
theorem emission {S : Launches} (D : Setup S) (t : S.Thread) {k : Nat} (hk : k < 1) :
    Named.PointAt D t (actionIndex D t (emit t k)) (.check (code k) 0) := by
  have hr := at_index (pair_in D t hk).1
  exact ⟨(List.getElem?_eq_some_iff.mp hr).1.le,_,(pair_present D t hk).1,rfl⟩

end Lachesis.Backward.Main.Cluster

namespace Lachesis.Backward.Main.Named
open Front Setup Script Exec

variable {S : Launches} {D : Setup S} {σ : Stall S} {t u : S.Thread}
  {i j k : Nat} {x y : Point}

private theorem Visited.sent (hk : k < 1)
    (visit : Visited σ D u (Cluster.actionIndex D u (Cluster.emit u k)))
    (h : Active D u) (peer : Cluster.Same t u) :
    ∃ q a, Cluster.Arrived σ.H t k u q a := by
  obtain ⟨i,r,hr,cov,sh,_,ok⟩ := visit _ (Cluster.pair_present D u hk).1
  obtain ⟨⟨v,rfl⟩,_⟩ := sh
  have passed : Cluster.Passed σ.H u i (send u k .relaxed) := ⟨_,_,v,hr,ok⟩
  obtain ⟨w,hw⟩ := Cluster.send_at h passed
  rw [peer.word_eq] at hw
  obtain ⟨a,ha⟩ := cov hw
  exact ⟨⟨i,0,.relaxed⟩,a,w,ha⟩

private theorem PointAt.unique (a : PointAt D t i x) (b : PointAt D t i y) : x = y := by
  obtain ⟨_,_,ha,hx⟩ := a
  obtain ⟨_,_,hb,hy⟩ := b
  cases Option.some.inj (ha.symm.trans hb)
  exact Option.some.inj (hx.symm.trans hy)

private theorem reached {pc : Nat}
    (before : σ.Earlier 1)
    (ih : ∀ u : S.Thread, Active D u → ∀ j y, PointAt D u j y → line y < pc →
        Pending σ D u j → False)
    (h : Active D t) (atI : PointAt D t i x) (le : line x ≤ pc) :
    Visited σ D t i ∨ (line x = pc ∧ σ.H.Arrived t (slot D t i)) := by
  obtain ⟨n,stop,past⟩ := status h before
  by_cases lt : i < n
  · exact .inl (past i lt)
  rcases stop with finish|pending
  · obtain ⟨_,a,ha,_⟩ := atI
    have := (List.getElem?_eq_some_iff.mp ha).1
    omega
  obtain ⟨y,atN,joined,_⟩ := pending.early h (le_trans (le_of_not_gt lt) atI.1)
  rcases (le_of_not_gt lt).lt_or_eq with lower|eq
  · exact (ih t h n y atN ((atN.compare atI lower).trans_le le) pending).elim
  subst n
  rcases le.lt_or_eq with lower|same
  · exact (ih t h i x atI lower pending).elim
  exact .inr ⟨same,joined⟩

private theorem no_pending (D : Setup S) (before : σ.Earlier 1) (pc : Nat) :
    ∀ t : S.Thread, Active D t → ∀ i x, PointAt D t i x → line x = pc →
      Pending σ D t i → False := by
  induction pc using Nat.strong_induction_on with
  | ind pc ih =>
    intro t h i x atI rank here
    have past {u : S.Thread} {j : Nat} {y : Point}
        (hu : Active D u) (hy : PointAt D u j y) (le : line y ≤ pc) :=
      reached before (fun u hu j y atJ lt => ih _ lt u hu j y atJ rfl) hu hy le
    obtain ⟨z,atZ,_,mode⟩ := here.early h atI.1
    obtain rfl : x = z := atI.unique atZ
    rcases mode with ⟨_,b,k,v,blocked,ev⟩|⟨k,hk,eq,b,r,v,blocked,ev⟩
    · have count : σ.H.X.Counted
          (some t.1.val,.meet (block t) (warp t) full (slot D t i)) := by
        rw [h.launch]
        exact Meeting.counted D σ.sound _ _ _ _
      apply σ.meet_answer (by rw [h.threads]) count blocked ev
      intro u launch c w
      have hu : Active D u := ⟨by rw [launch,h.launch]⟩
      have peer : SameWarp t u := ⟨h.launch.trans hu.launch.symm,c.symm,w.symm⟩
      obtain ⟨j,atJ,same⟩ := atI.peer peer
      rw [← same]
      rcases past hu atJ rank.le with visit|⟨_,joined⟩
      · exact visit.arrived hu atJ
      exact joined
    obtain ⟨pos,_,rounds⟩ := Cluster.rounds D σ.sound
    refine (Cluster.answer σ.hi σ.hx σ.hang σ.hp σ.ok h (rounds t h k) ev ?_).not_blocked blocked
    intro u peer
    have hu := Cluster.Same.active h peer
    have lt : Cluster.code k < pc := by omega
    rcases past hu (Cluster.emission D u hk) lt.le with visit|⟨no,_⟩
    · exact visit.sent hk hu peer
    exact (lt.ne no).elim

/-- All actions in the common path through the register adjustment,
including each individual initializer in an elected lane. -/
theorem progress (h : Active D t) (before : σ.Earlier 1)
    (le : i ≤ (prologue D t).length) : Visited σ D t i := by
  obtain ⟨j,stop,past⟩ := status h before
  apply past
  rcases stop with finish|pending
  · rw [finish,actions,List.length_append,List.length_cons]; omega
  by_contra! bad
  obtain ⟨x,atJ,_⟩ := pending.early h (bad.trans le)
  exact no_pending D before _ t h j x atJ rfl pending

end Lachesis.Backward.Main.Named
#print axioms Lachesis.Backward.Main.Named.progress
