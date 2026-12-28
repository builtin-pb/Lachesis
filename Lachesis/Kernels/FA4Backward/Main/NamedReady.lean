import Kernels.FA4Backward.Main.NamedBlocked
import Kernels.FA4Backward.Main.NamedProgress

/-! # Local progress rules for any role

To pass a warp meeting, all lanes need their strict predecessors.
To pass a CTA barrier, the same suffices at the matching phase for
each participant warp. There is no requirement that other participants
have left the instruction, or that any CTA wait has returned. -/

namespace Lachesis.Backward.Main.Named
open Front Setup Exec Script Warp

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {b : BarId} {i j k pc : Nat} {w : Bool}
  {x : Point} {a : Act}

open private project lift from Kernels.FA4Backward.Main.NamedOrder in
theorem peer (ha : (actions D t)[i]? = some a) (hx : point a = some x)
    (same : SameWarp t u) :
    ∃ j y, (actions D u)[j]? = some y ∧ point y = some x ∧ slot D u j = slot D t i := by
  have full := project ha hx
  have eq : (actions D t).filterMap point = (actions D u).filterMap point :=
    Main.agree D same
  rw [eq] at full
  exact lift full

theorem reached_action (h : Active D t) (before : σ.Earlier 1)
    (ha : (actions D t)[i]? = some a)
    (prior : ∀ k < i, ¬ Pending σ D t k) :
    Visited σ D t i ∨ Pending σ D t i := by
  obtain ⟨n,stop,seen⟩ := status h before
  by_cases lt : i < n
  · exact .inl (seen i lt)
  rcases stop with endOf|pending
  · exact (lt (endOf.symm ▸ (List.getElem?_eq_some_iff.mp ha).1)).elim
  rcases (le_of_not_gt lt).lt_or_eq with small | rfl
  · exact (prior _ small pending).elim
  exact .inr pending

theorem arrival (h : Active D t) (before : σ.Earlier 1)
    (ha : (actions D t)[i]? = some a) (hx : point a = some x)
    (prior : ∀ k < i, ¬ Pending σ D t k) :
    σ.H.Arrived t (slot D t i) := by
  rcases reached_action h before ha prior with seen|pending
  · obtain ⟨n,r,hr,cov,sh,_,ok⟩ := seen _ ha
    obtain ⟨_,_,met⟩ := point_head sh hx
    have recOK := Meeting.scheduled h (List.mem_of_getElem? ha) sh met
    obtain ⟨st,hs,s,v,hv⟩ := recOK.sent ok
    obtain ⟨k,hk⟩ := List.mem_iff_getElem?.mp hs
    obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hv
    have atJ : ownAt σ.H.runs t n k j = some (.acc ⟨[(S.prog.env t).meet full (slot D t i)],
        .rmw s .rendezvousArrive none v⟩) := by
      rw [ownAt,hr,Option.bind_some,hk,Option.bind_some,hj]
    obtain ⟨e,he⟩ := cov atJ
    exact ⟨e,_,_,_,_,he⟩
  obtain ⟨y,hy,b,wait,_,n,k,j,v,r,ev,hr,atJ,sh⟩ := pending
  cases Option.some.inj (hy.symm.trans ha)
  exact Meeting.current h wait ev hr atJ (List.mem_of_getElem? ha) sh (by
    change (point a).toList.length = 1
    rw [hx]; rfl)

/-- A pending warp wait forces a strict predecessor in a peer lane. -/
theorem warp_ready (h : Active D t) (before : σ.Earlier 1)
    (ha : (actions D t)[i]? = some a) (hx : point a = some x)
    (prior : ∀ u, Active D u → SameWarp t u → ∀ j y,
      (actions D u)[j]? = some y → point y = some x →
      slot D u j = slot D t i → ∀ k < j, ¬ Pending σ D u k) :
    ¬σ.WarpWait t (slot D t i) := by
  rintro ⟨_,b,n,v,blocked,ev⟩
  have count : σ.H.X.Counted
      (some t.1.val,.meet (block t) (warp t) full (slot D t i)) := by
    rw [h.launch]
    exact Meeting.counted D σ.sound _ _ _ _
  apply σ.meet_answer (by rw [h.threads]) count blocked ev
  intro u launch c w
  have hu : Active D u := ⟨by rw [launch,h.launch]⟩
  have same : SameWarp t u := ⟨h.launch.trans hu.launch.symm,c.symm,w.symm⟩
  obtain ⟨j,y,hy,hp,eq⟩ := peer ha hx same
  rw [← eq]
  exact arrival hu before hy hp (prior u hu same _ _ hy hp eq)

theorem barrier_ready (h : Active D t) (before : σ.Earlier 1)
    (st : Seat t b) (tag : Tag D t b i w)
    (all : ∀ u, Active D u → block u = block t → Seat u b →
      ∃ j w', Tag D u b j w' ∧ phase D u b j = phase D t b i)
    (prior : ∀ u, Active D u → block u = block t → Seat u b →
      ∀ j w', Tag D u b j w' → phase D u b j = phase D t b i →
      ∀ v, Active D v → SameWarp u v → ∀ n y x,
        (actions D v)[n]? = some y → point y = some x → slot D v n = slot D u j →
        ∀ k < n, ¬ Pending σ D v k) :
    ¬ Pending σ D t i := by
  obtain ⟨pos,emb,_⟩ := Cluster.rounds D σ.sound
  have posted (u : S.Thread) (hu : Active D u) (hc : block u = block t) (seat : Seat u b)
      {j w'} (tag' : Tag D u b j w') (eq : phase D u b j = phase D t b i) :
      ¬ σ.WarpWait u (slot D u j) ∧
      ∃ e, Arr D σ.H pos (.bar (block t) b) (phase D t b i) (tid u - lo b) e := by
    obtain ⟨pc,ha⟩ := tag'.2
    have pt : point (.barrier u pc b (size b) w') = some (.check pc b.val) := rfl
    have pre := prior u hu hc seat j w' tag' eq
    have done := warp_ready hu before ha pt (fun v hv same n y atN hp =>
      pre v hv same n y _ atN hp)
    refine ⟨done,?_⟩
    rw [← hc,← eq]
    have earlier := pre u hu ⟨rfl,rfl,rfl⟩ j _ _ ha pt rfl
    rcases reached_action hu before ha earlier with seen|pending
    · exact seen.posted (emb u hu) hu seat tag'
    exact (((pending.barrier (pos:=pos) (fun _ h => emb _ h) hu seat tag').2.resolve_left
      done).2.1)
  intro pending
  have issue := pending.barrier (pos:=pos) (fun _ h => emb _ h) h st tag
  obtain ⟨_,_,u,hu,hc,seat,absent⟩ := issue.2.resolve_left (posted t h rfl st tag rfl).1
  obtain ⟨j,w',tag',eq⟩ := all u hu hc seat
  exact absent (posted u hu hc seat tag' eq).2

end Lachesis.Backward.Main.Named
#print axioms Lachesis.Backward.Main.Named.warp_ready
#print axioms Lachesis.Backward.Main.Named.barrier_ready
