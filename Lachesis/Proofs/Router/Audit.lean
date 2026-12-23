import Proofs.Router.Challenge
import Proofs.Router.Suppliers
import Proofs.Router.LocalTrace
import Proofs.Kit.Warp.Visits

/-!
# Checking offers in every live prefix

Audit an admitted execution with all events done, or the done part of a
proposed stall. The path proof only needs reads at live records. A
returned warp wait is backed by live suppliers in every lane, so proving
that a single offer was sent correctly needs the offers of strictly
earlier meetings only.
-/

namespace Lachesis.Router

open Front Flow

variable {ℓ : KLaunch} {d : KDecoded}
  {pre runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {E : Type} {G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E} {D : E → Prop}
  {t : Fin ℓ.nctas × Fin ℓ.nthreads} {i j k m c w p : Nat}
  {r : StepOut Loc} {o : Offer} {ins : Offers} {s : State} {mt : Meet} {x : Nat} {l : Loc}

/-- The same induction on meeting number works with either notion of
completion. A stall admits only a restriction of the execution. The
executed records `runs` are each lane's run `pre` from its start, extended
past a failure by later effects (`Prog.Later`, as in `Prog.Undefined`). -/
structure Audit (ℓ : KLaunch) (d : KDecoded)
    (pre runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc))
    (G : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) E) (D : E → Prop) : Prop where
  hd : decodeKernelText text = .ok d
  hc : Launch ℓ d
  run : ∀ t, ∃ s, Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (pre t) s
  issued : ∀ t, pre t <+: runs t
  later : ∀ t, Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (runs t)
  met : (ℓ.prog d).Met runs
  he : (ℓ.prog d).Executes runs G
  done : (G.Admitted ∧ ∀ e, D e) ∨ G.HangAt D

namespace Audit

variable (a : Audit ℓ d pre runs G D)
include a

theorem get (hi : (pre t)[i]? = some r) : (runs t)[i]? = some r := by
  obtain ⟨tl,htl⟩ := a.issued t
  rw [← htl,List.getElem?_append_left (List.getElem?_eq_some_iff.1 hi).1,hi]

theorem visit (hi : i < (pre t).length) (h : ownAt runs t i k j = some (.meet l o ins)) :
    Warp.Visit (pre t) i l :=
  Warp.visit ((ownAt_prefix a.issued).2 hi h)

/-- A meeting, past a failure too, is at its lane's warp (`Warp.later_meets`). -/
theorem location (h : ownAt runs t i k j = some (.meet (.meet c w m) o ins)) :
    t.1.val = c ∧ t.2.val / 32 = w := by
  obtain ⟨_,_,_,hl⟩ := (Warp.later_meets (a.later t).choose_spec).2 _ _ _ (Warp.meetIn_of_ownAt h)
  simp only [Warp.env_meet,Loc.meet.injEq] at hl
  exact ⟨hl.1.symm,hl.2.1.symm⟩

/-- Read events in stage zero and earlier stores belong to the admitted part. -/
private theorem visible (hl : Live G D t i) :
    ∃ (F : Type) (H : Exec (ids (Fin ℓ.nctas × Fin ℓ.nthreads) Nat Nat Loc) F),
      (ℓ.prog d).ExecutesUpTo runs H ∧ H.Admitted ∧
      ∀ j k x, ownAt runs t j 0 k = some x →
        (j < i ∨ j = i ∧ ∃ fp sem v, x = .acc ⟨fp,.read sem .ret v⟩) →
        ∃ e, H.ev e = .own t (t,j) 0 x := by
  classical
  rcases a.done with ⟨ha,_⟩ | hh
  · exact ⟨_,G,a.he.upTo,ha,fun _ _ _ h _ => a.he.own_event h⟩
  obtain ⟨H,hp,ha,_⟩ := hh.2.2.2.2.2
  refine ⟨_,H,a.he.performs (a.he.before hh) hp,ha,?_⟩
  intro j k x h hj
  obtain ⟨e,he⟩ := a.he.own_event h
  refine ⟨⟨e,Live.done a.he hh hl he ?_⟩,hp.own he⟩
  rcases hj with h | ⟨rfl,_,_,_,rfl⟩
  · exact .inl h
  exact .inr ⟨rfl,rfl,by simp [Exec.blocks,Exec.acc?,he,Op.blocks]⟩

theorem param (z : Tape ((ℓ.prog d).env t) (pre t)) (hl : Live G D t i)
    (hi : (pre t)[i]? = some r) :
    Warp.ParamOk (Warp.paramVal d ℓ) ((ℓ.prog d).env t) (z.st i) r := by
  obtain ⟨_,_,he,ha,cover⟩ := a.visible hl
  obtain ⟨_,_,_,_,⟨_,_,_,_,hn,_⟩,_,_,_,hpw,_⟩ := Decoded.of a.hd
  refine Warp.param_step a.hc.admits hn hpw a.later he ha (a.get hi) (z.step hi) ?_
  exact fun _ _ _ _ _ _ _ _ _ _ h => cover _ _ _ h (.inr ⟨rfl,_,_,_,rfl⟩)

theorem privateRead (hl : Live G D t i) {v : Val}
    (ht : Trace t (wire (ℓ := ℓ) runs t.1 (t.2.val/32)) (pre t) i 14) (hp : p < 8)
    (hi : (pre t)[i]? = some ⟨[[.acc ⟨localWord t p,.read .weak .ret v⟩]],[]⟩) :
    ∃ n ≤ 287, v = .num n ∧ Stored (pre t) i (localWord t p) n := by
  obtain ⟨_,_,he,ha,cover⟩ := a.visible hl
  obtain ⟨e,h⟩ := cover i 0 (.acc ⟨localWord t p,.read .weak .ret v⟩)
    (by simp [ownAt,a.get hi]) (.inr ⟨rfl,_,_,_,rfl⟩)
  exact ht.local_value a.hd a.later he ha (a.issued t) hp hi h
    (fun _ hj _ ho => cover _ _ _ ho (.inl hj))

theorem instanceAt (hi : (pre t)[i]? = some r)
    (hm : Warp.MeetR r (.meet t.1 (t.2.val/32) m) o ins) :
    ins = wire (ℓ := ℓ) runs t.1 (t.2.val/32) m ∧
      wire (ℓ := ℓ) runs t.1 (t.2.val/32) m (((ℓ.prog d).env t).lane) = some o := by
  obtain ⟨k,j,h⟩ := hm
  have ho : ownAt runs t i k j = some (.meet (.meet t.1 (t.2.val/32) m) o ins) := by
    simpa only [ownAt,a.get hi,Option.bind_some] using h
  exact ⟨wire_eq a.met ho,wire_own a.met ho⟩

/-- Both the simple warp operations and the barrier begin with the same
meeting and the same warp wait. -/
theorem sync (hi : (pre t)[i]? = some r) (hcount : s.meets = m)
    (ho : (m ≠ 6 ∧ r.own = syncEvs ((ℓ.prog d).env t) s x false mt) ∨
      (m = 6 ∧ ∃ v w, r.own = syncEvs ((ℓ.prog d).env t) s x false mt ++
        barEvs (Loc.bar t.1 0) (0, none) 0 256 1 true v w)) :
    ownAt runs t i 0 0 = some (.meet (.meet t.1 (t.2.val/32) m) ⟨s.pc,x⟩ mt.1) ∧
    ownAt runs t i 1 0 = some (.acc ⟨[.meet t.1 (t.2.val/32) m],
      .read .weak (.wait (.reached 32)) mt.2.2⟩) := by
  have hw : ℓ.nthreads % 32 = 0 := by rw [a.hc.nthreads]
  rcases ho with ⟨_,h⟩ | ⟨_,_,_,h⟩ <;>
    simp [ownAt,a.get hi,h,syncEvs,meetEv,Warp.env_meet,hcount,Warp.peers (d := d) hw t]

/-- Every offered operand at a returned warp wait has a live supplier. -/
theorem gathered (hl : Live G D t (i+1))
    (ho : ownAt runs t i 0 0 = some (.meet (.meet c w m) o ins)) {v : Val}
    (hw : ownAt runs t i 1 0 = some (.acc ⟨[.meet c w m],.read .weak (.wait (.reached 32)) v⟩))
    (hs : ∀ u i k j o ins, Live G D u i →
      ownAt runs u i k j = some (.meet (.meet c w m) o ins) →
      Sent (wire (ℓ := ℓ) runs c w) w m ((ℓ.prog d).env u).lane o) :
    Gathered (wire (ℓ := ℓ) runs c w) w m := by
  obtain ⟨b,hb⟩ := a.he.own_event hw
  have hm : ℓ.nthreads % 32 = 0 := by rw [a.hc.nthreads]
  unfold Gathered
  rcases a.done with ⟨ha,hD⟩ | hh
  · simpa only [wire_eq a.met ho] using
      suppliers_full (P := Sent (wire (ℓ := ℓ) runs c w) w m) hm a.later a.met a.he ha ho hb
        (fun u i k j o ins => hs u i k j o ins (fun e _ _ _ _ _ _ => hD e))
  simpa only [wire_eq a.met ho] using suppliers_live hm a.later a.met a.he hh ho hb
    (Live.done a.he hh hl hb (.inl (Nat.lt_succ_self _))) hs

/-- If a record of the lane's run already sent a valid operand, a disputed
event at or after it must be strictly later. Within a record the state fixes
the meeting number, and the warp instance fixes that lane's operand. -/
private theorem before {n : Nat} {o' : Offer} {ins' : Offers}
    (ho : ownAt runs t i k j = some (.meet (.meet t.1 (t.2.val/32) m) o ins)) (hi : i < (pre t).length)
    (bad : ¬ Sent (wire (ℓ := ℓ) runs t.1 (t.2.val/32)) (t.2.val/32) m ((ℓ.prog d).env t).lane o)
    (hp : p ≤ i)
    (ho' : ownAt runs t p 0 0 = some (.meet (.meet t.1 (t.2.val/32) n) o' ins'))
    (good : Sent (wire (ℓ := ℓ) runs t.1 (t.2.val/32)) (t.2.val/32) n ((ℓ.prog d).env t).lane o') :
    p < i ∧ n < m := by
  rcases hp.eq_or_lt with rfl | hp
  · obtain ⟨r,hr,h⟩ := Option.bind_eq_some_iff.mp ho
    obtain ⟨s,z,hv⟩ | rfl := Warp.later_at (a.later t) hr
    swap; · simp at h
    obtain ⟨_,_,_,_,hs⟩ := Warp.stepFacts hv
    have h' : (r.own[0]?).bind (·[0]?) =
        some (.meet (.meet t.1 (t.2.val/32) n) o' ins') := by
      simpa only [ownAt,hr,Option.bind_some] using ho'
    have hm := (hs.meet _ _ _ ⟨k,j,h⟩).2.2.1
    have hn := (hs.meet _ _ _ ⟨0,0,h'⟩).2.2.1
    obtain rfl : m = n := (Loc.meet.inj (hm.trans hn.symm)).2.2
    obtain rfl : o = o' := Option.some.inj ((wire_own a.met ho).symm.trans (wire_own a.met ho'))
    exact (bad good).elim
  obtain ⟨_,hrun⟩ := a.run t
  obtain ⟨n',hn,he⟩ := (Warp.earlier (env := (ℓ.prog d).env t)
    (fun a b h => by simpa [Warp.env_meet] using h) hrun (a.visit hi ho)).1 p hp _ (a.visit (by omega) ho')
  obtain rfl : n = n' := (Loc.meet.inj he).2.2
  exact ⟨hp,hn⟩

/-- Every live meeting sent a permitted operand, including a meeting that
has neither returned nor seen a complete set of other lanes, as long as
each meeting of the warp up to this one lies in its lane's run (`hin`). -/
theorem sent (path : ∀ y : Challenge ℓ d, y.t.1.val = c →
    y.active y.rs.length (y.tape.st y.rs.length).meets) (m : Nat)
    (hin : ∀ n ≤ m, ∀ u i k j o ins, ownAt runs u i k j = some (.meet (.meet c w n) o ins) →
      i < (pre u).length) :
    ∀ t i k j o ins, Live G D t i →
      ownAt runs t i k j = some (.meet (.meet c w m) o ins) →
      Sent (wire (ℓ := ℓ) runs c w) w m ((ℓ.prog d).env t).lane o := by
  revert hin
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hin t i k j o ins hl ho
  have hlen := hin m le_rfl t i k j o ins ho
  obtain ⟨rfl,rfl⟩ := a.location ho
  by_contra bad
  obtain ⟨_,hrun⟩ := a.run t
  obtain ⟨z,_⟩ := of_run hrun
  have live {p} (hp : p ≤ i) : Live G D t p :=
    fun e q l x he hq => hl e q l x he (hq.trans_le hp)
  suffices ∃ y : Challenge ℓ d, y.t.1.val = t.1.val ∧ ¬ y.active y.rs.length
      (y.tape.st y.rs.length).meets by
    obtain ⟨y,hc,hy⟩ := this
    exact hy (path y hc)
  refine ⟨{
    hc := a.hc
    hd := a.hd
    t := t
    rs := pre t
    u := wire (ℓ := ℓ) runs t.1 (t.2.val/32)
    tape := z
    active := fun p _ => p ≤ i
    initial := Nat.zero_le _
    more := fun hp _ _ _ _ => hp.trans_lt hlen
    next := ?_
    param := fun hp => a.param z (live hp)
    privateRead := fun hp => a.privateRead (live hp)
    instanceAt := a.instanceAt
    failed := ?_
    returned := ?_ },rfl,?_⟩
  · intro p n r hp hr hn
    rcases hp.eq_or_lt with rfl | hp
    · have he : (r.own[k]?).bind (·[j]?) =
          some (.meet (.meet t.1 (t.2.val/32) m) o ins) := by
        simpa only [ownAt,a.get hr,Option.bind_some] using ho
      obtain ⟨st,hs,hm⟩ := Warp.MeetR.mem ⟨k,j,he⟩
      exact (hn.2 st hs _ _ _ hm).elim
    exact hp
  · intro p n r x ins hp hr hmeet hcount hf _ hs
    have h : ownAt runs t p 0 0 =
        some (.meet (.meet t.1 (t.2.val/32) n) ⟨(z.st p).pc,x⟩ ins) := by
      simp [ownAt,a.get hr,hmeet,meetEv,Warp.env_meet,hcount]
    have hp' := (a.before ho hlen bad hp h hs).1
    exact (Bool.false_ne_true ((z.fault_free (by omega)).symm.trans hf)).elim
  · intro p n r x mt hp hr hcount _ hsync hs
    obtain ⟨h,hw⟩ := a.sync hr hcount hsync
    obtain ⟨hp',hn⟩ := a.before ho hlen bad hp h hs
    exact ⟨a.gathered (live hp') h hw (ih n hn fun n' hn' => hin n' (by omega)),hp'⟩
  · exact fun hp => Nat.not_lt_of_ge hp hlen

#print axioms sent

end Audit

end Lachesis.Router
