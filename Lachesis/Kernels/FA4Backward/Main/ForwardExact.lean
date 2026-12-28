import Kernels.FA4Backward.Main.ForwardBlock

/-! # The actual current wait

A parity test may recur with the same footprint and sense. Use the
record at its embedding position in all progress inductions. This
keeps repeated tile visits separate even while a warp is stalled. -/

namespace Lachesis.Backward.Main.Forward
open Front Setup Exec Script Warp Named

set_option maxRecDepth 8192
set_option maxHeartbeats 1100000

variable {S : Launches} {D : Setup S} {σ : Stall S} {t u : S.Thread}
  {pos : S.Thread → Nat → Nat} {a : Act} {p : Point}
  {i j m : Nat} {b : BarId} {w : Bool}

def Passed (σ : Stall S) (D : Setup S) (pos : S.Thread → Nat → Nat)
    (t : S.Thread) (i : Nat) : Prop :=
  ∀ j < i, ¬ Stopped σ D t (pos t) j

variable (before : σ.Earlier 1)
  (emb : ∀ t, Active D t →
    (schedule (actions D) (finish D) t).Embedding σ.H t (actions D t) (pos t))

include before emb in
theorem at_choice (h : Active D t) (ha : (actions D t)[i]? = some a)
    (prior : Passed σ D pos t i) :
    Visited σ D t i ∨ Stopped σ D t (pos t) i := by
  by_cases done : σ.Done t
  · have free (j : Nat) : ¬Pending σ D t j := by
      rintro ⟨_,_,_,wait,_⟩
      exact wait.1.1 (done _ wait.2)
    exact .inl ((reached_action h before ha (fun j _ => free j)).resolve_right (free i))
  obtain ⟨j,s⟩ := stopped_at h before (emb t h) done
  rcases lt_trichotomy i j with lt|rfl|gt
  · exact .inl (s.seen i lt)
  · exact .inr s
  exact (prior j gt s).elim

include before emb in
theorem crossed (h : Active D t)
    (prior : Passed σ D pos t (i+1)) : Indexed σ D t (pos t) i := by
  by_cases done : σ.Done t
  · apply indexed h before (emb t h)
    rintro _ _ ⟨_,_,_,wait,_⟩
    exact wait.1.1 (done _ wait.2)
  obtain ⟨j,s⟩ := stopped_at h before (emb t h) done
  exact s.prior i (lt_of_not_ge fun bad => prior _ (by omega) s)

open private Named.project from Kernels.FA4Backward.Main.NamedOrder in
include before emb in
theorem lane_arrived (h : Active D t)
    (ha : (actions D t)[i]? = some a) (hp : point a = some p)
    (prior : Passed σ D pos t i) : σ.H.Arrived t (slot D t i) := by
  have one : (schedule (actions D) (finish D) t).meetings a = 1 := by
    change (point a).toList.length = 1
    rw [hp]; rfl
  rcases at_choice before emb h ha prior with seen | stopped
  · obtain ⟨n,r,hr,cov,sh,rep,_⟩ := seen _ ha
    exact Meeting.crossed (σ:=σ) h
      ⟨n,r,a,hr,cov,one,⟨sh,fun _ e => Named.project ha e⟩,rep⟩
  obtain ⟨y,hy,q,wait,_,n,k,j,v,r,ev,hr,atJ,sh⟩ := stopped.pending
  cases Option.some.inj (hy.symm.trans ha)
  exact Meeting.current h wait ev hr atJ (List.mem_of_getElem? ha) sh one

include before emb in
theorem vote_ready (h : Active D t)
    (ha : (actions D t)[i]? = some a) (hp : point a = some p)
    (prior : ∀ u, Active D u → SameWarp t u → ∀ j y,
      (actions D u)[j]? = some y → point y = some p →
      slot D u j = slot D t i → Passed σ D pos u j) :
    ¬ Vote σ t (slot D t i) := by
  rintro ⟨b,n,k,sem,v,bad,ev⟩
  have count : σ.H.X.Counted
      (some t.1.val,.meet (block t) (warp t) full (slot D t i)) := by
    rw [h.launch]
    exact Meeting.counted D σ.sound _ _ _ _
  apply σ.meet_answer (by rw [h.threads]) count bad ev
  intro u launch c w
  have hu : Active D u := ⟨by rw [launch,h.launch]⟩
  have same : SameWarp t u := ⟨h.launch.trans hu.launch.symm,c.symm,w.symm⟩
  obtain ⟨j,y,hy,hp,eq⟩ := peer ha hp same
  rw [← eq]
  exact lane_arrived before emb hu hy hp (prior u hu same _ _ hy hp eq)

include before emb in
theorem sync_ready (h : Active D t)
    (st : Seat t b) (tag : Tag D t b i w)
    (all : ∀ u, Active D u → block u = block t → Seat u b →
      ∃ j w', Tag D u b j w' ∧ phase D u b j = phase D t b i)
    (prior : ∀ u, Active D u → block u = block t → Seat u b →
      ∀ j w', Tag D u b j w' → phase D u b j = phase D t b i →
      ∀ v, Active D v → SameWarp u v → ∀ n y x,
        (actions D v)[n]? = some y → point y = some x → slot D v n = slot D u j →
        Passed σ D pos v n) :
    ¬ Pending σ D t i := by
  have posted (u : S.Thread) (hu : Active D u) (hc : block u = block t) (seat : Seat u b)
      {j w'} (tag' : Tag D u b j w') (eq : phase D u b j = phase D t b i) :
      ¬ σ.WarpWait u (slot D u j) ∧
      ∃ e, Arr D σ.H pos (.bar (block t) b) (phase D t b i) (tid u - lo b) e := by
    obtain ⟨pc,ha⟩ := tag'.2
    have pt : point (.barrier u pc b (Named.size b) w') = some (.check pc b.val) := rfl
    have pre := prior u hu hc seat j w' tag' eq
    have vote := vote_ready before emb hu ha pt (fun v hv same n y atN hp =>
      pre v hv same n y _ atN hp)
    have done : ¬σ.WarpWait u (slot D u j) := by
      rintro ⟨_,e,k,v,no,he⟩
      exact vote ⟨e,k,1,_,v,no,he⟩
    refine ⟨done,?_⟩
    rw [← hc,← eq]
    have earlier := pre u hu ⟨rfl,rfl,rfl⟩ j _ _ ha pt rfl
    rcases at_choice before emb hu ha earlier with seen|pending
    · exact seen.posted (emb u hu) hu seat tag'
    exact (((pending.pending.barrier (pos:=pos) (fun _ h => emb _ h) hu seat tag').2.resolve_left
      done).2.1)
  intro pending
  have issue := pending.barrier (pos:=pos) (fun _ h => emb _ h) h st tag
  obtain ⟨_,_,u,hu,hc,seat,absent⟩ := issue.2.resolve_left (posted t h rfl st tag rfl).1
  obtain ⟨j,w',tag',eq⟩ := all u hu hc seat
  exact absent (posted u hu hc seat tag' eq).2

end Lachesis.Backward.Main.Forward
#print axioms Lachesis.Backward.Main.Forward.sync_ready
