import Kernels.FA4Backward.Depart

/-! # The done prefix of a stall, following Router.Stall and Router.Resident -/

namespace Lachesis.Backward
open Front Exec

structure Stall (S : Launches) where
  runs : S.Thread → List (StepOut (Option Nat × Loc))
  E : Type
  X : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) E
  D : E → Prop
  R : Nat × Nat → Prop
  G : Exec (ids S.Thread (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) {e // D e}
  hi : S.prog.Runs runs
  hx : S.prog.Executes runs X
  hang : X.HangAt D R
  hp : X.RestrictsTo D G
  ok : G.Admitted
  clean : ¬G.Failed
  blocked : ∀ b, X.WaitsAt D b → R (X.cluOf b) → X.Blocked D G b
  stop : ∀ t, ∃ z, Run (S.prog.env t) (S.prog.env t).start (runs t) z ∧
    ((∀ e, X.thOf e = some t → D e) → ∀ r y, ¬Valid (S.prog.env t) z r y)

namespace Stall
variable {S : Launches} (σ : Stall S)
def H : History S := History.done σ.hi σ.hx σ.hang σ.hp σ.ok

def Done (t : S.Thread) : Prop := ∀ e, σ.X.thOf e = some t → σ.D e

def Finished (t : S.Thread) : Prop := ∃ q k e, σ.G.ev e = .own t q k .exit

def Waiting (t : S.Thread) (b : σ.E) : Prop := σ.X.WaitsAt σ.D b ∧ σ.X.thOf b = some t

def Earlier (k : Nat) : Prop := ∀ u : S.Thread, u.1.val < k → σ.Done u ∧ σ.Finished u

theorem sound : σ.H.Sound := .inr σ.clean

theorem present {t} (done : σ.Done t) : ∀ i, σ.H.Covered t i := by
  intro i k j x at_
  obtain ⟨e,he⟩ := σ.hx.own_event at_
  exact ⟨⟨e,done e (by simp [thOf,he])⟩,σ.hp.own_iff.mpr he⟩

theorem ended {t} (h : σ.Finished t) : σ.X.Ended σ.D t := by
  obtain ⟨q,k,e,he⟩ := h
  exact ⟨e.val,e.property,.inl ⟨q,k,σ.hp.own_iff.mp he⟩⟩

theorem exit (D : Setup S) {t} (h : σ.X.Ended σ.D t) : σ.Finished t := by
  obtain ⟨e,de,⟨q,k,he⟩|⟨_,_,_,_,he,_⟩⟩ := h
  · exact ⟨q,k,⟨e,de⟩,σ.hp.own_iff.mpr he⟩
  · exact (σ.H.no_request D (evt := ⟨e,de⟩) (σ.hp.own_iff.mpr he)).elim

/-- Every issue completes together with all its units. If something of a thread is missing, some thread event is missing. -/
theorem undone {t} (h : ¬σ.Done t) :
    ∃ e, σ.X.IsThread e ∧ σ.X.thOf e = some t ∧ ¬σ.D e := by
  unfold Done at h
  push Not at h
  obtain ⟨e,ht,ne⟩ := h
  cases he : σ.X.ev e with
  | init => simp [thOf,he] at ht
  | own => exact ⟨e,⟨_,_,_,_,he⟩,ht,ne⟩
  | unit i a =>
    cases hi : σ.X.ev i with
    | init | unit => simp [thOf,he,hi] at ht
    | own =>
      exact ⟨i,⟨_,_,_,_,hi⟩,by simpa [thOf,he,hi] using ht,
        fun di => ne (σ.hang.2.2.1 e i di (by simp [issueOf,he]))⟩

/-- The program-order prefix of a waiting thread belongs to the admitted graph. -/
theorem before_wait {t b i k x} (pending : σ.X.WaitsAt σ.D b)
    (hb : σ.X.ev b = .own t (t,i) k x) {m n j y}
    (lt : m < i ∨ m = i ∧ n < k) (at_ : ownAt σ.runs t m n j = some y) :
    ∃ e, σ.G.ev e = .own t (t,m) n y := by
  obtain ⟨a,ha⟩ := σ.hx.own_event at_
  obtain ⟨_,_,_,_,ro,_⟩ := σ.hx.upTo
  exact ⟨⟨a,pending.2.2 _ (Prog.po_own ro ha hb lt)⟩,σ.hp.own_iff.mpr ha⟩

theorem of_hangs (D : Setup S) (hangs : S.prog.Hangs) : Nonempty (Stall S) := by
  obtain ⟨runs,sched,E,X,dn,R,hx,hang,clear,post⟩ := hangs
  have hi := Prog.Runs.of_post sched post
  obtain ⟨_,_,_,_,G,hp,ok,blocked⟩ := id hang
  have clean : ¬G.Failed := by
    rintro ⟨e,t,q,k,he⟩
    exact clear e.val t q k e.property (hp.own_iff.mp he)
  refine ⟨⟨runs,E,X,dn,R,G,hi,hx,hang,hp,ok,clean,blocked,?_⟩⟩
  intro t
  obtain ⟨z,run,stop⟩ := post t
  refine ⟨z,run,fun h => (stop h).resolve_right ?_⟩
  rintro ⟨e,_,_,_,de,he,_⟩
  let H := History.done hi hx hang hp ok
  exact H.no_request D (evt := ⟨e,de⟩) (hp.own_iff.mpr he)

variable {t u : S.Thread} {e b : σ.E}

private theorem same (ht : σ.X.thOf e = some t) (h : b = e ∨ σ.X.po b e) :
    σ.X.thOf b = some t := by
  rcases h with rfl|⟨_,_,_,_,_,_,_,a,c,_⟩
  · exact ht
  · simpa [thOf,a,c] using ht

private theorem launch (v : S.Thread) : σ.X.launchOf v = v.1.val := by
  obtain ⟨_,_,_,_,_,hc,hl,_⟩ := σ.hx.upTo
  rw [launchOf,hc,hl]
  rfl

private theorem order (D : Setup S) (u t : S.Thread) :
    σ.X.Prereq u t ∨ σ.X.InFlight u t ↔ u.1.val < t.1.val := by
  have mem : S.launches[t.1] ∈ [D.A,D.M,D.Q,D.K,D.V] := by
    have h : S.launches[t.1] ∈ S.launches := List.getElem_mem t.1.isLt
    exact (congrArg (fun l => S.launches[t.1] ∈ l) D.ls).mp h
  have jf := (D.inv.common _ mem).1
  rw [Prereq,InFlight,σ.launch,σ.launch]
  change u.1.val ∈ S.host.prereqs t.1.val ∨ u.1.val ∈ S.host.inFlight t.1.val ↔ _
  change u.1.val ∈ (S.launches[t.1.val]?).elim [] (·.prereqs) ∨
    u.1.val ∈ (S.launches[t.1.val]?).elim [] (·.inFlight) ↔ _
  rw [List.getElem?_eq_getElem t.1.isLt]
  change u.1.val ∈ S.launches[t.1].prereqs ∨ u.1.val ∈ S.launches[t.1].inFlight ↔ _
  rw [History.prerequisites D.inv D.ls,jf]
  simp

private theorem finished_held (h : σ.Finished t) : σ.R (σ.X.clu (σ.X.cta t)) := by
  obtain ⟨q,k,e,he⟩ := h
  have ev := σ.hp.own_iff.mp he
  simpa [cluOf,ctaOf_own ev] using σ.hang.2.1.1.1 e.val ⟨_,_,_,_,ev⟩ e.property

private theorem held_before (D : Setup S) (before : t.1.val < u.1.val)
    (held : σ.R (σ.X.clu (σ.X.cta u))) : σ.R (σ.X.clu (σ.X.cta t)) := by
  obtain ⟨pre,early⟩ := σ.hang.2.1.1.2 t u held
  rcases (σ.order D t u).mpr before with h|h
  · exact σ.finished_held (σ.exit D (pre h))
  rcases early h with ⟨g,dg,⟨_,_,_,hg⟩,eq⟩|⟨ended,_⟩
  · simpa [cluOf,eq] using σ.hang.2.1.1.1 g ⟨_,_,_,_,hg⟩ dg
  · exact σ.finished_held (σ.exit D ended)

theorem free (D : Setup S) {k} (prev : ∀ v : S.Thread, v.1.val < k → σ.Finished v)
    (eq : t.1.val = k) (ht : σ.X.thOf e = some t) : ¬σ.X.KeptBack σ.D σ.R e := by
  have prior (v : S.Thread) (dep : σ.X.Prereq v t ∨ σ.X.InFlight v t) : σ.X.Ended σ.D v := by
    have := (σ.order D v t).mp dep
    exact σ.ended (prev v (by omega))
  rintro ⟨t',ht',back⟩
  have : t' = t := Option.some.inj (ht'.symm.trans ht)
  subst t'
  rcases back with ⟨_,w,u,⟨v,hv,hw⟩,hu,hwe⟩|⟨miss,⟨u,dep,hu⟩|⟨u,held,hu,ne,dev⟩⟩
  · obtain rfl : v = t := Option.some.inj (hv.symm.trans (σ.same ht hwe))
    exact hu (prior u (hw.imp And.right And.right))
  · exact hu (prior u dep)
  · rw [σ.launch,σ.launch] at ne
    rcases Nat.lt_or_gt_of_ne ne with lt|lt
    · exact hu (σ.ended (prev u (by omega)))
    · exact miss (σ.held_before D lt held)

theorem unfinished (D : Setup S) {k} (earlier : σ.Earlier k)
    (eq : t.1.val = k) (miss : ¬σ.Done t) :
    ∃ b, σ.Waiting t b ∧ σ.X.Blocked σ.D σ.G b := by
  have prev (u) (lt) := (earlier u lt).2
  obtain ⟨e,he,ht,nd⟩ := σ.undone miss
  obtain ⟨_,b,hw,hb⟩ := ((σ.hang.2.1.2 e he).mp nd).resolve_right (σ.free D prev eq ht)
  have hv := σ.same ht hb
  have hr := ((σ.hang.2.1.2 b (blocks_thread hw.2.1)).mp hw.1).resolve_right (σ.free D prev eq hv)
  exact ⟨b,⟨hw,hv⟩,σ.blocked b hw hr.1⟩

end Stall
end Lachesis.Backward
