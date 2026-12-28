import Kernels.FA4Backward.Main.Cluster
import Kernels.FA4Backward.Handoff

/-! # What an acquire at a cluster rendezvous has heard

A returned read of a cluster word observes an arrival from each thread.
Use the read-modify-write chain as in MegaMoeEightGpus.Rounds, keeping the
observation itself. A relaxed arrival can carry a restricted fence's
initializations even though it cannot carry arbitrary preceding events.
-/

namespace Lachesis.Backward.Main.Cluster
open Front Setup Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

variable {S : Launches} {D : Setup S} {H : History S}
  {sites : S.Thread → List Site} {t u : S.Thread} {k i j m : Nat}
  {a b z y f : H.E} {d q : Site}

/-- The two endpoints have cluster scope, the same proxy, the same
address and exactly the same singleton footprint. -/
theorem strength (h : Active D t) (same : Same t u)
    (ha : Arrived H t k u q a) (hb : Returned H t k t d b) :
    H.X.MorallyStrong a b := by
  obtain ⟨_,ha⟩ := ha
  obtain ⟨_,hb⟩ := hb
  have pair : H.X.cluOf a = H.X.cluOf b := by
    rw [home (same.active h) ha,home h hb,same.1,same.2]
  have sa : H.X.scope? a = some .cluster := by simp [scope?,acc?,ha,Op.mapR,Op.scope?]
  have sb : H.X.scope? b = some .cluster := by simp [scope?,acc?,hb,Op.mapR,Op.scope?]
  refine ⟨.inr ⟨?_,?_⟩,?_,fun _ _ => ⟨?_,.inl ?_⟩⟩
  · simpa only [ScopeIncludes,sa] using pair
  · simpa only [ScopeIncludes,sb] using pair.symm
  · rw [proxy_own ha,proxy_own hb]
  · intro l
    rw [In,In,fp_own ha,fp_own hb]
    rfl
  rw [Exec.address_own ha,Exec.address_own hb]
  rfl

/-- Every member of the coherence prefix of the read's source
both precedes the read and is observed by it. -/
private theorem heard {I : Ids} {E : Type} {G : Exec I E} (ok : G.Admitted)
    {l : I.Loc} [I.Lone l] (count : G.Counted l)
    {A : Finset E} (all : ∀ a, a ∈ A ↔ G.Arrival l a)
    {a b z : E} {t r j n v}
    (hb : G.ev b = .own t r j (.acc ⟨[l],.read (.strong .acquire .cluster)
      (.wait (.reached n)) v⟩))
    (ha : a ∈ A) (hz : z ∈ A) (rf : G.rf z l b)
    (co : a = z ∨ G.co a z) (ms : G.MorallyStrong a b) :
    G.Before a b ∧ G.Obs a b := by
  have first : G.Before z b := .single (.inr (.inr ⟨l,rf⟩))
  refine ⟨co.elim (fun h => h ▸ first)
    (fun h => .trans (Warp.arrive_before ok count all a ha z hz h) first),.inr ⟨?_,ms⟩⟩
  have arr : G.CountedFp [l] A := CountedFp.of_word ok
    (fun w hw hl => (count.writes hw hl).imp_right (all w).mpr) fun e he => by
      obtain ⟨_,_,_,_,u,ev⟩ := (all e).mp he
      exact ⟨_,_,_,_,_,u,ev,rfl,fun v => by cases v <;> simp [Upd.eval]⟩
  have endpt : G.ReadsFrom z b ∧ G.AtomicWith z b := by
    obtain ⟨_,_,_,_,_,ev⟩ := (all z).mp hz
    exact ⟨.of_lone rf (fun _ => count.one (ok.wf.rf_wf _ _ _ rf).2.2.2),
      AtomicWith.of_obj ev hb rfl rfl⟩
  rcases co with rfl | co
  · exact .single endpt
  exact .tail (arr.chain ok a ha z hz co) endpt

namespace Events
variable (ev : Events H sites t k) (h : Active D t)
include ev h

/-- Exactly 1024 arrivals through the observed write. The bound is
on the prefix, so none of the named arrivals can be later than that
write. In particular it does not suffice to count the issued records. -/
theorem completed (hb : Returned H t k t d b) :
    H.X.rv b = .arrived 1024 ∧
    ∀ u : S.Thread, Same t u → ∃ q a, (sites u)[k]? = some q ∧
      Passed H u q.arrive (send u k q.order) ∧ Arrived H t k u q a ∧
      H.X.Before a b ∧ H.X.Obs a b := by
  classical
  let l := word t k
  let A := (Counted.finite H.graph l).toFinset
  have all : ∀ e, e ∈ A ↔ H.X.Arrival (word t k) e := by simp [A,l]
  have count := ev.counted h
  obtain ⟨v,read⟩ := hb
  obtain ⟨z,hz,rf,le⟩ := count.source H.ok all (by decide) read
  let B := insert z (A.filter (H.X.co · z))
  have self : z ∉ A.filter (H.X.co · z) :=
    fun hz' => H.ok.wf.co_irrefl z (Finset.mem_filter.mp hz').2
  have card : B.card = (A.filter (H.X.co · z)).card + 1 :=
    Finset.card_insert_of_notMem self
  have sub : ∀ a ∈ B, a ∈ A ∧ (a = z ∨ H.X.co a z) := by
    intro a ha
    rcases Finset.mem_insert.mp ha with rfl | ha
    · exact ⟨hz,.inl rfl⟩
    exact ⟨(Finset.mem_filter.mp ha).1,.inr (Finset.mem_filter.mp ha).2⟩
  obtain ⟨part,inj⟩ := ev.senders h (A:=B) (fun a ha => (all a).mp (sub a ha).1)
  have whole : B.image (sender H) = Finset.range 1024 := by
    apply Finset.eq_of_subset_of_card_le part
    rw [Finset.card_range,inj,card]
    exact le
  rw [whole,Finset.card_range,card] at inj
  constructor
  · have wv := bar_count (A:=A) H.ok (fun _ _ => count.one)
      (fun w hw hl => (count.writes hw hl).imp_right (all w).mpr)
      (fun a ha => (all a).mp ha) count.init z hz
    rw [← inj] at wv
    rw [H.ok.rv_one (fun _ _ => count.one) rf (by simp [wv,Val.obj]),wv]
  intro u hu
  have mem : index u ∈ B.image (sender H) := by
    rw [whole]
    exact Finset.mem_range.mpr (index_lt (hu.active h))
  obtain ⟨a,ha,eq⟩ := Finset.mem_image.mp mem
  obtain ⟨inA,co⟩ := sub a ha
  obtain ⟨u',q,hu',atq,pass,arr⟩ := ev.arrival h ((all _).mp inA)
  rw [arr.sender_eq] at eq
  obtain rfl := index_inj h hu' hu eq
  exact ⟨q,a,atq,pass,arr,heard H.ok count all read inA hz rf co
    (strength h hu' arr ⟨v,read⟩)⟩

theorem observed (hb : Returned H t k t d b) (hu : Same t u)
    (slot : (sites u)[k]? = some q) :
    ∃ a, Arrived H t k u q a ∧ H.X.Before a b ∧ H.X.Obs a b := by
  obtain ⟨q',a,eq,_,rest⟩ := (ev.completed h hb).2 u hu
  obtain rfl := Option.some.inj (eq.symm.trans slot)
  exact ⟨a,rest⟩

/-- The release version gives a path that can carry all earlier
events along their own paths. -/
theorem release (hb : Returned H t k t d b) (hu : Same t u)
    (slot : (sites u)[k]? = some q) (rel : q.order = .release) :
    ∃ a, Arrived H t k u q a ∧ H.X.Sync a b ∧ H.X.BasePath a b := by
  obtain ⟨a,ha,_,obs⟩ := ev.observed h hb hu slot
  have ms := strength h hu ha hb
  refine ⟨a,ha,?_⟩
  obtain ⟨_,ha⟩ := ha
  obtain ⟨_,hb⟩ := hb
  have sy := Exec.Sync.of_obs obs (by simp [Exec.rel,acc?,ha,rel,Op.mapR,Op.rel])
    (heads_own hb rfl (fun _ => rfl)) (by simp [acq,acc?,hb,Op.mapR,Op.acq]) ms
    (by rintro rfl; have bad := ha.symm.trans hb; simp at bad)
  exact ⟨sy,sy.base (not_restrictedFence_acc ha) (not_restrictedFence_acc hb)⟩

/-- An initializing thread posted the fence before the arrival. A
receiver's return forces the presence of both the fence and the
initialization. This also applies to the relaxed arrivals. -/
theorem init (hb : Returned H t k t d b) (hu : Same t u)
    (slot : (sites u)[k]? = some q) {fp : List Place} {c : MbCount}
    (fresh : (H.runs u)[i]? = some ⟨[[.acc ⟨fp,.fresh c⟩]],[]⟩)
    (fence : (H.runs u)[j]? = some initFence) (ij : i < j) (js : j < q.arrive) :
    ∃ z, H.X.ev z = .own u (u,i) 0 (.acc ⟨fp,.fresh c⟩) ∧ H.X.BaseCause z b := by
  obtain ⟨a,⟨_,ha⟩,_,obs⟩ := ev.observed h hb hu slot
  obtain ⟨_,hb⟩ := hb
  have atf : ownAt H.runs u j 0 0 = some (.fence (.restricted .mbarInit)) := by
    rw [ownAt,fence]; rfl
  have atz : ownAt H.runs u i 0 0 = some (.acc ⟨fp,.fresh c⟩) := by
    rw [ownAt,fresh]; rfl
  obtain ⟨f,hf⟩ := H.earlier ha (.inl js) atf
  obtain ⟨z,hz⟩ := H.earlier hf (.inl ij) atz
  refine ⟨z,hz,cluster_init hz hf hb (H.po hz hf (.inl ij)) (H.po hf ha (.inl js)) ?_ ?_ obs⟩
  · simp [strong,scope?,acc?,ha,Op.mapR,Op.scope?]
  rw [home (hu.active h) hf,home h hb,hu.1,hu.2]

end Events

theorem Returned.unit_before (hb : Returned H t k t d b)
    (later : H.X.po b y) (issued : H.X.issueOf z = some y) : H.X.Before b z := by
  obtain ⟨_,hb⟩ := hb
  exact wait_before_unit (by simp [blocks,acc?,hb,Op.mapR,Op.blocks])
    (by simp [acq,acc?,hb,Op.mapR,Op.acq]) later issued

/-! ## At a stall

Work entirely on the admitted restriction for the count. No future
record of the stalled graph has to be justified in advance. -/

namespace Events
variable (ev : Events H sites t k) (h : Active D t)
include ev h

/-- In the reverse direction, one actual arrival of each member
implies the full count even without any returned wait. -/
theorem full (present : ∀ u : S.Thread, Same t u → ∃ q a, Arrived H t k u q a) :
    ∃ A : Finset H.E, (∀ a, a ∈ A ↔ H.X.Arrival (word t k) a) ∧ A.card = 1024 := by
  classical
  let A := (Counted.finite H.graph (word t k)).toFinset
  have all : ∀ e, e ∈ A ↔ H.X.Arrival (word t k) e := by simp [A]
  obtain ⟨sub,card⟩ := ev.senders h (A:=A) (fun a ha => (all a).mp ha)
  have rev : Finset.range 1024 ⊆ A.image (sender H) := by
    intro j hj
    obtain ⟨u,hu,eq⟩ := member h (Finset.mem_range.mp hj)
    obtain ⟨q,a,ha⟩ := present u hu
    exact Finset.mem_image.mpr ⟨a,(all a).mpr ha.arrival,ha.sender_eq.trans eq⟩
  have same : A.image (sender H) = Finset.range 1024 := le_antisymm sub rev
  rw [same,Finset.card_range] at card
  exact ⟨A,all,card.symm⟩

/-- All maximal writes of the word in the admitted restriction
give the value on which the missing read must return. -/
theorem last (init : H.X.IsInit z) (inside : H.X.In z (word t k))
    (present : ∀ u : S.Thread, Same t u → ∃ q a, Arrived H t k u q a) :
    (∃ w, H.X.Writes w ∧ H.X.In w (word t k) ∧
      ∀ w', H.X.Writes w' → H.X.In w' (word t k) → ¬H.X.co w w') ∧
    ∀ w, H.X.Writes w → H.X.In w (word t k) →
      (∀ w', H.X.Writes w' → H.X.In w' (word t k) → ¬H.X.co w w') →
      H.X.wv w = .arrived 1024 := by
  classical
  have count := ev.counted h
  obtain ⟨A,all,card⟩ := ev.full h present
  have kinds : ∀ w, H.X.Writes w → H.X.In w (word t k) → H.X.IsInit w ∨ w ∈ A :=
    fun w hw hl => (count.writes hw hl).imp_right (all w).mpr
  have arr (a) (ha : a ∈ A) :
      H.X.Writes a ∧ H.X.In a (word t k) ∧ ¬H.X.IsInit a := by
    obtain ⟨_,_,_,_,_,he⟩ := (all a).mp ha
    refine ⟨by simp [Writes,acc?,he,Op.writes],?_,not_init_own he⟩
    rw [In,fp_own he]
    exact (show (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).Lone (word t k)
      from inferInstance).mem.mpr (.head _)
  refine ⟨last_write H.ok kinds (fun a ha => ⟨(arr a ha).1,(arr a ha).2.1⟩)
      init inside,?_⟩
  intro w wr loc top
  rcases kinds w wr loc with hi | ha
  · obtain ⟨a,ha⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
    obtain ⟨wa,la,na⟩ := arr a ha
    exact (top _ wa la (H.ok.wf.co_init _ _ hi wa ⟨_,loc,la⟩
      (fun e => by subst w; exact na hi))).elim
  have prior : A.filter (H.X.co · w) = A.erase w := by
    ext a
    rw [Finset.mem_filter,Finset.mem_erase]
    constructor
    · rintro ⟨inA,co⟩
      exact ⟨fun eq => by subst a; exact H.ok.wf.co_irrefl _ co,inA⟩
    rintro ⟨ne,inA⟩
    obtain ⟨wa,la,_⟩ := arr a inA
    exact ⟨inA,(H.ok.wf.co_total a w wa wr ⟨_,la,loc⟩ ne).resolve_right (top a wa la)⟩
  rw [bar_count (A:=A) H.ok (fun _ _ => count.one) kinds
    (fun a ha => (all a).mp ha) count.init w ha,prior,Finset.card_erase_of_mem ha,card]

end Events

/-- The blocking read in the original graph can use the last count
of the done graph. Its own told value in the stalled trace is irrelevant. -/
theorem answer {E : Type}
    {G : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host) E}
    {done : E → Prop} {R : Nat × Nat → Prop}
    {Y : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host) {e // done e}}
    {runs : S.Thread → List Record} {b : E} {v : Val}
    (runsOk : S.prog.Runs runs) (graph : S.prog.Executes runs G)
    (hang : G.HangAt done R) (res : G.RestrictsTo done Y) (adm : Y.Admitted)
    (h : Active D t)
    (ev : Events (History.done runsOk graph hang res adm) sites t k)
    (wait : G.ev b = .own t (t,i) 2 (.acc ⟨[word t k],
      .read (.strong .acquire .cluster) (.wait (.reached 1024)) v⟩))
    (present : ∀ u : S.Thread, Same t u → ∃ q a,
      Arrived (History.done runsOk graph hang res adm) t k u q a) :
    G.AnswersLast Y b := by
  -- Like Router.Stall.last_done, keep the multi-launch host in the event type.
  have origin (l : Place) : ∃ w, G.ev w = .init l (S.prog.init l) := by
    obtain ⟨name,_,all,valid,_⟩ := graph
    obtain ⟨w,hw⟩ := all (.init l) (by simp [Prog.evAt])
    have atw := valid w
    rw [hw] at atw
    refine ⟨w,?_⟩
    cases hg : G.ev w <;> simp [Prog.evAt,hg,Event.mapE] at atw ⊢
    exact ⟨atw.1.symm,atw.2.symm⟩
  obtain ⟨w,hw⟩ := origin (word t k)
  have iw : G.IsInit w := ⟨_,_,hw⟩
  let z : {e // done e} := ⟨w,hang.1 _ iw⟩
  have init : Y.IsInit z := (res.IsInit z).mpr iw
  have inside : Y.In z (word t k) := (res.In z _).mpr (by
    change G.In w (word t k)
    simp [In,fp,hw])
  let hist := History.done runsOk graph hang res adm
  let first : hist.E := z
  have initial : hist.X.IsInit first := by change Y.IsInit z; exact init
  have member : hist.X.In first (word t k) := by change Y.In z (word t k); exact inside
  obtain ⟨⟨a,wa,la,top⟩,value⟩ := Events.last (H:=hist) (z:=first) ev h initial member present
  have bytes (l : Place) : G.In b l ↔ l = word t k := by
    have lone : (ids S.Thread (Nat × Nat) (Nat × Nat) Place S.host).Lone (word t k) :=
      inferInstance
    simp only [In,fp_own wait,Ev.fp,List.map_cons,List.map_nil,lone.byte,List.mem_singleton]
  refine ⟨.arrived 1024,rfl,⟨a,word t k,(bytes _).mpr rfl,wa,la,top⟩,?_,?_⟩
  · intro a l hl wr loc last
    obtain rfl := (bytes l).mp hl
    exact value a wr loc last
  simp [acc?,wait,Op.withVal,Op.answers,Cond.eval]

/-! ## From the two action lists to a later operation -/

section Log
variable {actions : S.Thread → List Act} {finish : S.Thread → List Record → Prop}
  {n pc : Nat} {rs more log : List Record} {acts : List Act} {pos : Nat → Nat}
  (path : (schedule actions finish t).Positions t n rs acts log pos) (run : H.runs t = rs ++ more)
include path run

/-- Use the positions from `Slots.Uniform.logged`. Branches between
actions can change their record indices independently in each warp. -/
theorem passed_at {body : Told → List (List (Ev Place))}
    (entry : acts[i]? = some (together t pc false body)) :
    Passed H t (pos i) body := by
  obtain ⟨r,_,hr,⟨⟨⟨v,rfl⟩,_⟩,_⟩,reply⟩ := path.seen i _ entry
  refine ⟨n + ((acts.take i).map (schedule actions finish t).meetings).sum,pc,v,?_,
    reply (.check pc 0) rfl⟩
  rw [run,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hr).choose]
  exact hr

theorem fixed_at {r : Record} (entry : acts[i]? = some (fixed r)) :
    (H.runs t)[pos i]? = some r := by
  obtain ⟨s,_,hr,⟨⟨eq,_⟩,_⟩,_⟩ := path.seen i _ entry
  have e : s = r := eq
  rw [run,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hr).choose,hr,e]

end Log

/-- An ordinary access or issue after the wait sees the initialization.
For a Tensor Memory issue the after-fence has to appear on the path.
The restricted fence gives `BaseCause`, enough for D-INIT at the
signal, even though the stronger `BasePath` of Kit.Copy.init_signal
would be inappropriate here. -/
theorem Events.init_before (ev : Events H sites t k) (h : Active D t)
    (hu : Same t u) (slot : (sites u)[k]? = some q) {fp : List Place} {c : MbCount}
    (fresh : (H.runs u)[i]? = some ⟨[[.acc ⟨fp,.fresh c⟩]],[]⟩)
    (fence : (H.runs u)[j]? = some initFence) (ij : i < j) (js : j < q.arrive)
    (wait : Passed H t d.wait (recv t k)) {n : Nat} {x : Ev Place}
    (later : H.X.ev y = .own t (t,m) n x) (lt : d.wait < m)
    (afterFence : H.X.tcgen05 y = true → ∃ p, d.wait < p ∧ p < m ∧
      (H.runs t)[p]? = some ⟨[[.fence .tcAfter]],[]⟩) :
    ∃ z, H.X.ev z = .own u (u,i) 0 (.acc ⟨fp,.fresh c⟩) ∧ H.X.BaseCause z y ∧
      ∀ s, H.X.issueOf s = some y → H.X.obj s → H.X.Cause z s := by
  have there : H.Present t m := ⟨_,_,_,later⟩
  obtain ⟨b,hb⟩ := returned (d:=d) h wait (there.before lt)
  obtain ⟨z,hz,prior⟩ := ev.init h hb hu slot fresh fence ij js
  obtain ⟨v,hb⟩ := hb
  have reach : H.X.BaseCause z y := by
    refine prior.path ?_
    cases tc : H.X.tcgen05 y with
    | false => exact (CausalPo.ordinary (H.po hb later (.inl lt)) (by simp [tcgen05,hb]) tc).base
    | true =>
      obtain ⟨p,wp,pm,hp⟩ := afterFence tc
      have line : ownAt H.runs t p 0 0 = some (.fence .tcAfter) := by rw [ownAt,hp]; rfl
      obtain ⟨f,hf⟩ := H.earlier later (.inl pm) line
      exact path_after hf (H.po hb hf (.inl wp)) (H.po hf later (.inl pm)) tc
        (by simp [allocator,tcgen05,hb])
  exact ⟨z,hz,reach,fun s issue obj =>
    .inr (.inr (.inr ⟨⟨_,_,_,_,_,hz⟩,obj,y,issue,reach⟩))⟩

end Lachesis.Backward.Main.Cluster

#print axioms Lachesis.Backward.Main.Cluster.Events.completed
#print axioms Lachesis.Backward.Main.Cluster.Events.init_before
#print axioms Lachesis.Backward.Main.Cluster.answer
