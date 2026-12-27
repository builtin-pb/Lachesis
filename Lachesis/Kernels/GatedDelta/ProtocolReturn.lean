import Kernels.FA4Causal.Ring.Plan

/-! # The return of the state, word 328

Both state warps and the product issuer wait on this word. Neither
has a complete sequence of queries. Induct on the requested number of
phases. Once a wait for m phases cannot return too early, neither can
an arrival *in* phase m. Its predecessor wait already sees every seat
below rank 128m, so any such arrival before that rank would precede
its own predecessor.

There are three ways to advance the induction. A consecutive query
uses monotonicity. Each state thread's own last return puts its next
query past that return. The product issuer at a task boundary acquires
all 128 last returns through the wait on 464. Their ranks are distinct,
so they span at least one phase. -/

namespace Lachesis.GatedDelta.Protocol

open Exec Exec.Ring

variable {I : Ids} {E W : Type} {G : Exec I E}

def returnCount : MbCount := ⟨128, by decide⟩

/-- The correspondence with the projection for one block. S's waits
on 320 are consecutive, so their use as `Role` needs no exceptions. -/
structure Returns (G : Exec I E) where
  arrivals : Finset E
  init : E
  fullInit : E
  who : E → Fin 128
  turn : E → Nat
  take : Fin 128 → Nat → E → Prop
  query : Nat → E → Prop
  word : G.MbWord arrivals init returnCount
  role : G.Role arrivals 128 who turn take fullInit 1
  shape : ∀ {m q}, query m q → Acquire G q (.parity (m % 2 == 0)) ∧ G.SameFp q init
  reuse : ∀ a ∈ arrivals, 0 < turn a → ∃ q, query (turn a) q ∧ G.Before q a

namespace Returns

inductive Anchor (R : Returns G) (m : Nat) (q : E) : Prop
  | prior (r : E) (seen : R.query m r) (path : G.BasePath r q)
  | own (a : E) (arr : a ∈ R.arrivals) (now : R.turn a = m) (cause : G.Cause a q)
  | all (j : Nat) (prev : m = j + 1)
      (seats : ∀ lane : Fin 128, ∃ a ∈ R.arrivals,
        R.who a = lane ∧ R.turn a = j ∧ G.Cause a q)

/-- On each new task all S publishers on 464 have just contributed to
the preceding task's final return on 328. At B, the state query follows
the acquire of 464. Only the ordinary S releases on 464 carry this
information. No completion of an MMA has to relay a wait. -/
theorem first_after_464 [I.One] {R : Returns G} {P : Plan W E} {w : W} {n j : Nat} {r q : E}
    (h : G.Admitted) (hw : 128 ≤ (P.mode w).slots)
    (passed : P.Reached G w (n+1) r) (late : G.CausalPo r q)
    (poll : Acquire G r (.parity ((n+1)%2 == 0))) (new : R.query (j+2) q)
    (posted : ∀ (p : Fin 128) b, P.arr w n p.val b →
      G.MorallyStrong b r ∧ G.Writes b ∧
      ∃ a ∈ R.arrivals, R.who a = p ∧ R.turn a = j ∧
        G.CausalPo a b ∧ G.proxy a = .generic) :
    R.Anchor (j+1) q := by
  apply Anchor.all j rfl
  intro p
  obtain ⟨b,hb,_,hs⟩ := passed n (by omega) p.val (p.isLt.trans_le hw)
  obtain ⟨strong,writes,a,ha,seat,turn,po,proxy⟩ := posted p b hb
  obtain ⟨_,_,_,_,_,_,hq⟩ := (R.shape new).1
  exact ⟨a,ha,seat,turn,LemSync.sync_cause h po (hs strong).2
    (LemSync.not_restrictedFence_of_writes writes)
    (LemSync.not_restrictedFence_of_reads (poll.returns h).reads)
    late proxy (proxy_own hq)⟩

/-- The projection supplies one of the three preceding paths whenever
waiting for two or more phases. -/
def Anchored (R : Returns G) : Prop :=
  ∀ {m q}, 0 < m → R.query (m+1) q → R.Anchor m q

variable {R : Returns G}

private theorem observed {a b : E} (ho : G.Obs a b) : G.Before a b := by
  rcases ho with ho | ⟨ho,-⟩
  · exact Relation.TransGen.mono (fun _ _ he => .inr (.inr he.1.1)) _ _ ho
  · exact Relation.TransGen.mono (fun _ _ he => .inr (.inr he.1.1)) _ _ ho

def Enough (R : Returns G) (m : Nat) : Prop :=
  ∀ q, R.query m q → ∃ N, G.rv q = .mbar (MbState.after 128 N) ∧ 128 * m ≤ N

open scoped Classical
variable [I.One]

theorem rank_lower (h : G.Admitted) {m : Nat} (ready : R.Enough m)
    {a : E} (ha : a ∈ R.arrivals) (hm : R.turn a = m) :
    128 * m ≤ G.rank R.arrivals a := by
  by_cases pos : 0 < m
  · obtain ⟨q,hq,before⟩ := R.reuse a ha (hm.symm ▸ pos)
    rw [hm] at hq
    obtain ⟨wait,fp⟩ := R.shape hq
    have ret := wait.returns h
    obtain ⟨N,v,lo⟩ := ready q hq
    obtain ⟨N',v',_,obs,_⟩ := mb_read h R.word ret.reads fp ret.ni
    have he := MbState.after_inj returnCount.2.1 (Val.mbar.inj (v'.symm.trans v))
    apply Nat.le_of_not_lt
    exact fun lt => h.time.1 _ (before.trans (observed (obs a ha (by omega))))
  · omega

/-- One complete set of returns in phase j is enough to force the
phase past j. It need not be known in coherence order. -/
theorem all_lower (h : G.Admitted) {j N : Nat} (ready : R.Enough j)
    (seats : ∀ lane : Fin 128, ∃ a ∈ R.arrivals,
      R.who a = lane ∧ R.turn a = j ∧ G.rank R.arrivals a < N) :
    128 * (j+1) ≤ N := by
  choose a ha seat turn lt using seats
  have lo (p : Fin 128) := rank_lower h ready (ha p) (turn p)
  let f : Fin 128 → Fin (N - 128*j) := fun p =>
    ⟨G.rank R.arrivals (a p) - 128*j, by have := lo p; have := lt p; omega⟩
  have inj : Function.Injective f := by
    intro p q heq
    have he := congrArg Fin.val heq
    change G.rank R.arrivals (a p) - 128*j = G.rank R.arrivals (a q) - 128*j at he
    have hp := lo p
    have hq := lo q
    have he' := R.word.rank_inj h (ha p) (ha q) (by omega)
    exact (seat p).symm.trans ((congrArg _ he').trans (seat q))
  have hc := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin,Fintype.card_fin] at hc
  omega

theorem enough (h : G.Admitted) (anchor : R.Anchored) (m : Nat) : R.Enough m := by
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro q hq
  obtain ⟨wait,fp⟩ := R.shape hq
  have ret := wait.returns h
  obtain ⟨N,v,_,_,cause⟩ := mb_read h R.word ret.reads fp ret.ni
  have ans := ret.answers
  rw [v] at ans
  refine ⟨N,v,wait_floor (by decide : 0 < 128) rfl ans ?_⟩
  cases m with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel]
    by_cases pos : 0 < m
    · have prev := ih m (Nat.lt_succ_self m)
      have lt (a : E) (ha : a ∈ R.arrivals) (hc : G.Cause a q) :
          G.rank R.arrivals a < N :=
        cause a ha hc fun e => ret.readOnly (e ▸ (R.word.arr a ha).2.1)
      cases anchor pos hq with
      | prior r hr hp =>
        obtain ⟨n,v',lo⟩ := prev r hr
        obtain ⟨earlier,same⟩ := R.shape hr
        have acq := (earlier.returns h).acq
        obtain ⟨_,_,_,_,_,_,he⟩ := earlier
        obtain ⟨_,_,_,_,_,_,hq'⟩ := wait
        exact lo.trans (read_mono h R.word R.role.rel he same acq v' hp
          ret.reads fp ret.ni (proxy_own hq') v)
      | own a ha ht hc =>
        exact (rank_lower h prev ha ht).trans (lt a ha hc).le
      | all j step seats =>
        subst m
        apply all_lower h (ih j (by omega))
        intro p
        obtain ⟨a,ha,s,t,c⟩ := seats p
        exact ⟨a,ha,s,t,lt a ha c⟩
    · omega

theorem lower (h : G.Admitted) (anchor : R.Anchored) :
    ∀ a ∈ R.arrivals, returnCount.val * R.turn a ≤ G.rank R.arrivals a :=
  fun _ ha => rank_lower h (enough h anchor _) ha rfl

theorem bounds (h : G.Admitted) (anchor : R.Anchored) {a : E} (ha : a ∈ R.arrivals) :
    128 * R.turn a ≤ G.rank R.arrivals a ∧ G.rank R.arrivals a < 128 * (R.turn a + 1) :=
  ⟨lower h anchor a ha, phase_hi h R.word R.role (lower h anchor) a ha⟩

theorem phase (h : G.Admitted) (anchor : R.Anchored) {a : E} (ha : a ∈ R.arrivals) :
    (G.rv a).phase = R.turn a := by
  rw [(rank_state h R.word a ha).1]
  change G.rank R.arrivals a / 128 = R.turn a
  have := bounds h anchor ha
  omega

/-- The returned query acquires the entire preceding phase and all
earlier phases. The exposure is the same as a regular ring's Reached. -/
theorem heard (h : G.Admitted) (anchor : R.Anchored) {m : Nat} {q : E} (hq : R.query m q)
    (j : Nat) (hj : j < m) (p : Fin 128) :
    ∃ a ∈ R.arrivals, R.who a = p ∧ R.turn a = j ∧
      G.Before a q ∧ G.Obs a q ∧ G.Sync a q := by
  obtain ⟨wait,fp⟩ := R.shape hq
  have ret := wait.returns h
  obtain ⟨N,v,lo⟩ := enough h anchor m q hq
  obtain ⟨N',v',src,obs,_⟩ := mb_read h R.word ret.reads fp ret.ni
  have he := MbState.after_inj returnCount.2.1 (Val.mbar.inj (v'.symm.trans v))
  subst N'
  rcases src with rfl | ⟨b,hb,rank⟩
  · omega
  obtain ⟨a,ha,who,turn⟩ := phase_all h R.word R.role (lower h anchor)
    hb (m := m) (by rw [rank]; exact lo) p j hj
  have seen : G.Obs a q := obs a ha (by have := bounds h anchor ha; omega)
  obtain ⟨_,_,_,_,_,_,ev⟩ := wait
  exact ⟨a,ha,who,turn,observed seen,seen,LemSync.handoff_sync
    (R.word.arr _ ha).2.1 (R.role.rel _ ha) ev ret.acq seen
    (R.word.strong _ ha _ ret.reads fp ret.ni)⟩

/-- D58. A preceding acquisition heard exactly this phase. -/
theorem seen (h : G.Admitted) (anchor : R.Anchored) {a : E} (ha : a ∈ R.arrivals)
    (live : 1 ≤ (G.rv a).phase) :
    ∃ w, (∃ x ∈ G.acc? w, x.2.query ∧ x.2.answers) ∧ G.SameFp w a ∧
      (G.rv w).phase = (G.rv a).phase ∧ G.BaseOrBefore w a ∧
      ¬∃ s l f, G.rf s l w ∧ ¬G.Reads f ∧ G.co s f ∧ G.co f a := by
  rw [phase h anchor ha] at live ⊢
  obtain ⟨q,hq,qb⟩ := R.reuse a ha live
  obtain ⟨wait,fp⟩ := R.shape hq
  have ret := wait.returns h
  refine ⟨q,ret.query _ rfl,fun l => (fp l).trans ((R.word.arr a ha).2.2.2.1 l).symm,
    ?_, .inr qb, ?_⟩
  · obtain ⟨N,v,lo⟩ := enough h anchor (R.turn a) q hq
    obtain ⟨N',v',_,obs,_⟩ := mb_read h R.word ret.reads fp ret.ni
    have he := MbState.after_inj returnCount.2.1 (Val.mbar.inj (v'.symm.trans v))
    have hi : N' ≤ G.rank R.arrivals a := Nat.le_of_not_lt fun lt =>
      h.time.1 _ (qb.trans (observed (obs a ha lt)))
    rw [v]
    change N / 128 = _
    have := bounds h anchor ha
    omega
  · rintro ⟨s,l,f,rf,fr,co,fa⟩
    obtain ⟨wf,_,l',fl',al'⟩ := h.wf.co_wf _ _ fa
    obtain ⟨ws,_,sl,ql⟩ := h.wf.rf_wf _ _ _ rf
    rcases R.word.writes f wf ⟨l',fl',((R.word.arr _ ha).2.2.2.1 l').mp al'⟩
      with fi | rfl | far
    · obtain ⟨_,_,k,sk,fk⟩ := h.wf.co_wf _ _ co
      exact h.co_cycle co (h.wf.co_init f s fi ws ⟨k,fk,sk⟩
        (by rintro rfl; exact h.wf.co_irrefl _ co))
    · rcases R.word.writes s ws ⟨l,sl,(fp l).mp ql⟩ with si | rfl | sar
      · exact h.no_read_init rf si wf ((fp l).mp ql) R.word.init_not_init
          (by intro e; exact R.word.not_reads_init (e.symm ▸ ret.reads))
          (R.word.first q ret.reads fp ret.ni)
      · exact h.wf.co_irrefl _ co
      · exact h.co_cycle co (R.word.init_co h sar)
    · exact fr (R.word.arr f far).1

def Filled (R : Returns G) (j : Nat) : Prop :=
  ∀ p : Fin 128, ∃ a ∈ R.arrivals, R.who a = p ∧ R.turn a = j

theorem complete_iff (h : G.Admitted) (anchor : R.Anchored) (j : Nat) :
    R.Filled j ↔ 128 * (j+1) ≤ R.arrivals.card := by
  constructor
  · intro done
    apply all_lower h (enough h anchor j)
    intro p
    obtain ⟨a,ha,seat,turn⟩ := done p
    exact ⟨a,ha,seat,turn,Exec.MbWord.rank_lt_card ha h⟩
  · intro count p
    have : ∃ a ∈ R.arrivals, 128 * (j+1) ≤ G.rank R.arrivals a + 1 := by
      by_contra! small
      let f : ↥R.arrivals → Fin (128 * (j+1) - 1) := fun a =>
        ⟨G.rank R.arrivals a,by have := small a a.property; omega⟩
      have inj : Function.Injective f := fun a b eq =>
        Subtype.ext (R.word.rank_inj h a.property b.property (congrArg Fin.val eq))
      have hc := Fintype.card_le_of_injective f inj
      rw [Fintype.card_fin,Fintype.card_coe] at hc
      omega
    obtain ⟨a,ha,hi⟩ := this
    exact phase_all h R.word R.role (lower h anchor) ha (m := j+1) hi p j (by omega)

end Returns
end Lachesis.GatedDelta.Protocol
#print axioms Lachesis.GatedDelta.Protocol.Returns.first_after_464
#print axioms Lachesis.GatedDelta.Protocol.Returns.seen
#print axioms Lachesis.GatedDelta.Protocol.Returns.heard
