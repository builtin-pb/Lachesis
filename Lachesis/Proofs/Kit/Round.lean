import Proofs.Kit.Sync

/-!
# Kernel proofs: threads that meet at `bar.sync 0` every round

**The question.** Which facts about a kernel's accesses, per thread and per round, give no race, no hang and each
load's value, for any kernel whose threads meet at `bar.sync 0`?

**A round is a phase of the barrier's one word.** A thread's `m`-th `bar.sync 0` arrives at its CTA's word `env.bar 0`
with its weight and waits there for the phase its arrival read to complete (`Step.barEvs`), so an access's round is the
phase its thread's arrivals read before it, not a tag: the model has no round, no barrier history and no barrier edge
(`Proofs/Kit/Sync.lean`). What follows is proved once, for any execution of any program:
* `BarWord`: the word holds its first phase with no arrival and, from the threads of its CTA, releasing arrivals told
  apart by their index (a thread's `m`-th) and acquiring waits, a thread's arrival after the first following its wait
  for its previous one, the threads' weights summing to the count. **The phase a thread's `m`-th barrier joins** is
  `m` (`BarWord.phase`); **the last arrival of a phase**: a wait for phase `m` that returned read a write past it, and
  every thread of the CTA made its `m`-th arrival before that write (`BarWord.arrived`); **the waits of that phase**:
  an access before a thread's `m`-th arrival is caused before every access after a wait for phase `m` or later
  (`BarWord.publish`, through `Exec.CountedFp.chain` and `Exec.Sync.of_obs`, as `LemSync.bar_sync` for the first phase). One
  induction along the word's coherence order carries them (`BarWord.inv`).
* `Rounds`: a round `ρ` for each access outside the barrier words, its two premises read off a thread's records: an
  access of round `j` precedes its thread's `j`-th arrival and follows its thread's wait for each earlier arrival. Then
  an access of an earlier round is caused before every access of a later one in its CTA (`Rounds.cause`), and the
  **footprint rule**, two threads' accesses of one byte in one round, or in two CTAs, are both reads (or atomic with
  each other), gives no race (`Rounds.no_race`).
* `rf_last`: a read returns, at a byte, the write caused before it that every other write of the byte is caused before
  or after (the read, or that write): each load's last write, for a byte written in a round and read in a later one.
* `no_hang_at`: at events done `D` where a least-ranked waiting event waits on a counted word (a warp instance's:
  arrivals adding one, a wait for no more arrivals than are made) or on a barrier word for a phase every thread
  arrives at, ranked so that a thread blocks before an arrival a wait needs only at a wait of lower rank, no run stops
  for good (`Exec.HangAt`): that event's arrivals are all done, so it answers on its word's last write
  (`BarWord.last`: past the phase once every thread's arrival of it is done).
* `no_hang_least`: the argument itself, with the rank on events and the least waiting event's answer the caller's:
  `no_hang_at`'s, for a counted or barrier word, or another word's (an mbarrier ring's, `Ring.no_hang_full`). The
  execution of the done events reads each event as the run does, units included (`RestrictsTo.agree`), and keeps a
  barrier word's structure (`BarWord.done`). A counted word (`Counted`, a warp instance's) holds a count
  (`Counted.rv_arrived`) and the count of its done arrivals last there (`Counted.last`), on which a wait for no
  more answers (`Counted.answer`, in `no_hang_least`'s form `AnswersLast`); a barrier word's wait answers past its
  phase once each thread's arrival of it is done (`BarWord.answer`).

**What the author of a kernel writes** (t04, `Proofs/Small/T04/Kernel.lean` of the first release): its text and decode, one invariant per line (the
records each run has made, a loop's iterations as a list), the line of each barrier (`site`), a walk of the lines
showing each run phased (`PhasedUpTo`, `Phased.lean`), and its footprint rule: which bytes each thread may touch in
each round (t04's `SlotAcc`), read off its records by a second walk, two threads of one round never meeting on a byte
one writes (`SlotAcc.eq`). Its global accesses (parameters, its inputs and outputs) are its own too. What is proved
once is the barrier: the rounds' order (`Rounds.cause`), no race from the rule (`Rounds.no_race`), no hang
(`no_hang_at`), each read's source (`rf_last`, `rf_not_init`). A kernel not phased this way still uses this file's
no-hang part (`no_hang_least`, `Counted`, `BarWord.answer`) with its own rank, its records' shape stated once
(`EvShape`, `Shape.lean`).

**The strongest alternative**, TensorLean's, tags each access with a round extracted from the program's structure
(`BarSyncLoopDrf`), each round boundary a happens-before edge; tx-verify keeps each barrier's generations in the
execution and puts its edge into causality. Both make the barrier a primitive; here it stays a word whose phase its
arrivals count and the edge is derived, so the round is the phase an arrival read, checked by two premises per access
rather than built into the model.
-/

namespace Lachesis

open Lachesis.Exec

set_option linter.unusedSectionVars false

namespace Exec

variable {I : Ids} {E : Type} {X : Exec I E}

/-! ## The barrier's word -/

/-- Thread `t`'s arrival at the barrier word `l` (`Step.barEvs`' first stage): a releasing read-modify-write adding its
weight `w` toward the count `n`, naming the count `q` (`Upd.bar`). -/
def Arrives (X : Exec I E) (l : I.Loc) (q n w : Nat) (t : I.Th) (a : E) : Prop :=
  ∃ r k u, X.ev a = .own t r k (.acc ⟨[l], .rmw (.strong (.relaxed, .release) .cta) (.bar (q, none) 0 n w) none u⟩)

/-- Thread `t`'s wait at the barrier word `l` for phase `p` to complete (`Step.barEvs`' second stage): an acquiring
blocking read. -/
def WaitsOn (X : Exec I E) (l : I.Loc) (p : Nat) (t : I.Th) (b : E) : Prop :=
  ∃ r k v, X.ev b = .own t r k (.acc ⟨[l], .read (.strong .acquire .cta) (.wait (.past p)) v⟩)

open Classical in
/-- **A CTA barrier's word** `l`, its participants the threads of CTA `c`, `n` their weights `wt` together: its initial
value is the first phase with no arrival, and every other event at it is a thread of `c`'s arrival or wait for some
phase. A thread's arrivals are told apart by their index `ι` (its `ι a`-th barrier, fewer than some bound), and one
after its first follows its wait for its previous one's phase. -/
structure BarWord [Fintype I.Th] (X : Exec I E) (l : I.Loc) (c : I.Cta) (q n : Nat) (wt : I.Th → Nat) (ι : E → Nat) :
    Prop where
  init : ∀ w, X.IsInit w → X.In w l → X.wv w = .bar ⟨[], 0, (0, none), 0⟩
  acc : ∀ e, X.In e l → ¬X.IsInit e → ∃ t, X.cta t = c ∧ (X.Arrives l q n (wt t) t e ∨ ∃ p, X.WaitsOn l p t e)
  bound : ∃ M, ∀ t a, X.Arrives l q n (wt t) t a → ι a < M
  one : ∀ t a a', X.Arrives l q n (wt t) t a → X.Arrives l q n (wt t) t a' → ι a = ι a' → a = a'
  prev : ∀ t a, X.Arrives l q n (wt t) t a → 0 < ι a → ∃ a' b, X.Arrives l q n (wt t) t a' ∧ ι a' + 1 = ι a ∧
    X.WaitsOn l (X.rv a').phase t b ∧ X.po a' b ∧ X.po b a
  pos : ∀ t, X.cta t = c → 0 < wt t
  sum : ∑ t ∈ Finset.univ.filter (X.cta · = c), wt t = n

open Classical in
/-- What an arrival `a` at a barrier word reads (`BarWord.inv`): the phase of its index, holding the weights of the
threads whose arrival of that phase is coherence-before it, at the count named `q` once one has arrived; no arrival
coherence-before it wrote a later phase, and every thread made its arrival of each earlier phase before it. -/
def BarWord.Inv [Fintype I.Th] (X : Exec I E) (l : I.Loc) (c : I.Cta) (q n : Nat) (wt : I.Th → Nat) (ι : E → Nat) (a : E) : Prop :=
  ∃ s : BarState, X.rv a = .bar s ∧ s.phase = ι a ∧
    s.arrived = ∑ t ∈ Finset.univ.filter (fun t => X.cta t = c ∧ ∃ b, X.Arrives l q n (wt t) t b ∧ ι b = s.phase ∧
      X.co b a), wt t ∧
    (s.arrived = 0 ∨ s.form = (q, none)) ∧
    (∀ t b, X.Arrives l q n (wt t) t b → X.co b a → (X.wv b).phase ≤ s.phase) ∧
    ∀ j < s.phase, ∀ t, X.cta t = c → ∃ b, X.Arrives l q n (wt t) t b ∧ ι b = j ∧ X.co b a

namespace BarWord

variable [Fintype I.Th] {l : I.Loc} [lone : I.Lone l] {c : I.Cta} {q n : Nat} {wt : I.Th → Nat} {ι : E → Nat}

theorem arr_ev {w : Nat} {t : I.Th} {a : E} (ha : X.Arrives l q n w t a) :
    X.Reads a ∧ X.Writes a ∧ X.In a l ∧ ¬X.IsInit a := by
  obtain ⟨r, k, u, he⟩ := ha
  exact ⟨by simp [Exec.Reads, Exec.acc?, he, Op.reads], by simp [Exec.Writes, Exec.acc?, he, Op.writes],
    by simp [Exec.In, fp_own he, Ev.fp, lone.byte], not_init_own he⟩

theorem wait_ev {p : Nat} {t : I.Th} {b : E} (hb : X.WaitsOn l p t b) : X.Reads b ∧ X.In b l ∧ ¬X.IsInit b := by
  obtain ⟨r, k, v, he⟩ := hb
  exact ⟨by simp [Exec.Reads, Exec.acc?, he, Op.reads], by simp [Exec.In, fp_own he, Ev.fp, lone.byte], not_init_own he⟩

theorem arr_th {w w' : Nat} {t t' : I.Th} {a : E} (ha : X.Arrives l q n w t a) (ha' : X.Arrives l q n w' t' a) :
    t = t' := by
  obtain ⟨r, k, u, he⟩ := ha; obtain ⟨r', k', u', he'⟩ := ha'; rw [he] at he'
  exact (Event.own.inj he').1

theorem arr_not_wait {w p : Nat} {t t' : I.Th} {a : E} (ha : X.Arrives l q n w t a) (hb : X.WaitsOn l p t' a) :
    False := by
  obtain ⟨r, k, u, he⟩ := ha; obtain ⟨r', k', v, he'⟩ := hb; rw [he] at he'; simp at he'

/-- One location: every event at the word accesses it alone. -/
theorem fp (hw : X.BarWord l c q n wt ι) : ∀ e l', X.In e l → X.In e l' → l' = l := by
  intro e l' h1 h2
  by_cases hi : X.IsInit e
  · obtain ⟨l0, v, he⟩ := hi
    simp only [Exec.In, Exec.fp, he, List.mem_singleton] at h1 h2
    rw [h1, h2]
  · obtain ⟨t, -, ⟨r, k, u, he⟩ | ⟨p, r, k, v, he⟩⟩ := hw.acc e h1 hi <;>
      simpa [Exec.In, fp_own he, Ev.fp, lone.byte] using h2

/-- A participant's arrival is of a thread of the CTA. -/
theorem cta_of (hw : X.BarWord l c q n wt ι) {t : I.Th} {a : E} (ha : X.Arrives l q n (wt t) t a) : X.cta t = c := by
  obtain ⟨t', hc, ha' | ⟨p, hb⟩⟩ := hw.acc a (arr_ev ha).2.2.1 (arr_ev ha).2.2.2
  · rw [arr_th ha ha']; exact hc
  · exact (arr_not_wait ha hb).elim

/-- Every event at the word but its initial value: a thread of the CTA's access, an object step, strong at CTA scope. -/
theorem ev_cases (hw : X.BarWord l c q n wt ι) {e : E} (he : X.In e l) (hi : ¬X.IsInit e) :
    ∃ t r k x, X.cta t = c ∧ X.ev e = .own t r k (.acc ⟨[l], x⟩) ∧ x.obj = true ∧ x.scope? = some .cta := by
  obtain ⟨t, hc, ⟨r, k, u, h⟩ | ⟨p, r, k, v, h⟩⟩ := hw.acc e he hi
  · exact ⟨t, r, k, _, hc, h, by simp [Op.obj, Upd.obj], by simp [Op.scope?]⟩
  · exact ⟨t, r, k, _, hc, h, by simp [Op.obj, Cond.obj], by simp [Op.scope?]⟩

theorem atomic (hw : X.BarWord l c q n wt ι) {a b : E} (ha : X.In a l) (hb : X.In b l) (hia : ¬X.IsInit a)
    (hib : ¬X.IsInit b) : X.AtomicWith a b := by
  obtain ⟨t, r, k, x, -, he, hx, -⟩ := hw.ev_cases ha hia
  obtain ⟨t', r', k', y, -, he', hy, -⟩ := hw.ev_cases hb hib
  exact AtomicWith.of_obj he he' hx hy

theorem strong (hw : X.BarWord l c q n wt ι) {a b : E} (ha : X.In a l) (hb : X.In b l) (hia : ¬X.IsInit a)
    (hib : ¬X.IsInit b) : X.MorallyStrong a b := by
  obtain ⟨t, r, k, x, hc, he, -, hx⟩ := hw.ev_cases ha hia
  obtain ⟨t', r', k', y, hc', he', -, hy⟩ := hw.ev_cases hb hib
  exact MorallyStrong.of_cta he he' (by simp [Exec.ctaOf, Exec.thOf, he, he', hc, hc']) (by simp [hx]) (by simp [hy])

/-- The word's events are sequentially consistent (`ScPerLoc`): no cycle of program order and communication among
them. -/
theorem no_cycle (h : X.Admitted) (hw : X.BarWord l c q n wt ι) (x : {e // X.In e l ∧ ¬X.IsInit e}) :
    ¬Relation.TransGen (fun a b : {e // X.In e l ∧ ¬X.IsInit e} => X.po a b ∨ X.Com a b) x x :=
  h.scPerLoc {e | X.In e l ∧ ¬X.IsInit e} (fun a b =>
    .inl (hw.strong a.property.1 b.property.1 a.property.2 b.property.2)) x

/-- A write at the word: its initial value or an arrival. -/
theorem writes (hw : X.BarWord l c q n wt ι) {w : E} (hww : X.Writes w) (hl : X.In w l) :
    X.IsInit w ∨ ∃ t, X.Arrives l q n (wt t) t w := by
  by_cases hi : X.IsInit w
  · exact .inl hi
  · obtain ⟨t, -, ha | ⟨p, r, k, v, he⟩⟩ := hw.acc w hl hi
    · exact .inr ⟨t, ha⟩
    · simp [Exec.Writes, Exec.acc?, he, Op.writes] at hww

/-- **A read then program order to an arrival is coherence**: an arrival program-ordered after a read of the word (a
wait, or an arrival) is coherence-after the write that read read. -/
theorem co_rf_po (h : X.Admitted) (hw : X.BarWord l c q n wt ι) {t : I.Th} {w b a : E} (hrf : X.rf w l b)
    (hib : ¬X.IsInit b) (hpo : X.po b a) (ha : X.Arrives l q n (wt t) t a) : X.co w a := by
  obtain ⟨hww, -, hlw, hlb⟩ := h.wf.rf_wf w l b hrf
  obtain ⟨-, hwa, hla, hia⟩ := arr_ev ha
  by_cases hwi : X.IsInit w
  · exact h.wf.co_init w a hwi hwa ⟨l, hlw, hla⟩ (fun e => hia (e ▸ hwi))
  by_cases he : w = a
  · subst w
    exact (hw.no_cycle h ⟨b, hlb, hib⟩ (.tail (b := ⟨a, hla, hia⟩)
      (.single (.inl hpo)) (.inr (.inl ⟨l, hrf⟩)))).elim
  rcases h.wf.co_total w a hww hwa ⟨l, hlw, hla⟩ he with hco | hco
  · exact hco
  · exact (hw.no_cycle h ⟨b, hlb, hib⟩ (.tail (b := ⟨w, hlw, hwi⟩)
      (.tail (b := ⟨a, hla, hia⟩) (.single (.inl hpo)) (.inr (.inr (.inl hco)))) (.inr (.inl ⟨l, hrf⟩)))).elim

/-- The arrivals as a finite set. -/
theorem finset (hw : X.BarWord l c q n wt ι) : ∃ A : Finset E, ∀ a, a ∈ A ↔ ∃ t, X.Arrives l q n (wt t) t a := by
  obtain ⟨M, hM⟩ := hw.bound
  obtain ⟨A, hA, -⟩ := arrivals (Th := I.Th × Fin M) (fun p a => X.Arrives l q n (wt p.1) p.1 a ∧ ι a = p.2.val)
    fun p e e' h1 h2 => hw.one p.1 e e' h1.1 h2.1 (h1.2.trans h2.2.symm)
  refine ⟨A, fun a => ⟨fun ha => ?_, fun ⟨t, ht⟩ => (hA a).2 ⟨(t, ⟨ι a, hM t a ht⟩), ht, rfl⟩⟩⟩
  obtain ⟨p, hp, -⟩ := (hA a).1 ha
  exact ⟨p.1, hp⟩

/-- An arrival's write: the next phase with no arrival where its weight completes the count, else its weight added. -/
theorem wv_cases {w : Nat} {t : I.Th} {a : E} (ha : X.Arrives l q n w t a) {s : BarState} (hs : X.rv a = .bar s)
    (hc : s.arrived = 0 ∨ s.form = (q, none)) :
    (n ≤ s.arrived + w ∧ X.wv a = .bar ⟨s.done ++ [0], 0, (0, none), 0⟩) ∨ (s.arrived + w < n ∧ X.wv a = .bar ⟨s.done, s.arrived + w, (q, none), 0⟩) := by
  obtain ⟨r, k, u, he⟩ := ha
  have hwv : X.wv a = ((Upd.bar (q, none) 0 n w).eval (X.rv a)).getD (X.rv a) := by simp [Exec.wv, Exec.rv, he, Op.rv?, Exec.acc?]
  rw [hwv, hs]
  simp only [Upd.eval, BarState.arrive, ite_eq_left_of_eq_true _ _ (eq_true hc), Option.elim_none, ite_self, Option.map_some,
    Option.getD_some]
  by_cases hle : n ≤ s.arrived + w
  · exact .inl ⟨hle, by rw [ite_eq_left_of_eq_true _ _ (eq_true hle)]⟩
  · exact .inr ⟨by omega, by rw [ite_eq_right_of_eq_false _ _ (eq_false hle)]⟩

/-- A wait that returned read a phase past the one it waits for. -/
theorem wait_src (h : X.Admitted) (hw : X.BarWord l c q n wt ι) {p : Nat} {t : I.Th} {b : E} (hb : X.WaitsOn l p t b) :
    ∃ w, X.rf w l b ∧ ∀ s, X.wv w = .bar s → p < s.phase := by
  obtain ⟨hrd, hbl, hbi⟩ := wait_ev hb
  obtain ⟨r, k, v, hbe⟩ := hb
  obtain ⟨w, hrf⟩ := h.wf.rf_total b l hrd hbl
  refine ⟨w, hrf, fun s hs => ?_⟩
  have hans := h.blocks_answers hbe (by simp [Op.blocks])
  have hrv : X.rv b = X.wv w := h.rv_one hw.fp hrf (by simp [hs, Val.obj])
  have hrv0 : X.rv b = v := by simp [Exec.rv, hbe, Op.rv?, Exec.acc?]
  simp only [Exec.acc?, hbe, Option.map_some, Option.getD_some, Op.answers, beq_iff_eq, Op.mapR] at hans
  rw [← hrv0, hrv, hs] at hans
  simpa [Cond.eval] using hans

/-- **The arrivals of each completed phase are done**: below the phase an arrival `w` wrote, every thread of the CTA
made its arrival of that index at `w` or coherence-before it. Where `w` completes its phase, the threads whose
arrivals of it are coherence-before `w`, with `w`'s own, weigh the count; each weighs more than none and all weigh `n`,
so none is missing. -/
theorem out (h : X.Admitted) (hw : X.BarWord l c q n wt ι) {t : I.Th} {w : E} (hwa : X.Arrives l q n (wt t) t w)
    (hi : Inv X l c q n wt ι w) : ∀ j < (X.wv w).phase, ∀ t', X.cta t' = c →
      ∃ b, X.Arrives l q n (wt t') t' b ∧ ι b = j ∧ (b = w ∨ X.co b w) := by
  classical
  obtain ⟨s, hs, hph, hsum, hc, -, hlow⟩ := hi
  have low : ∀ j < s.phase, ∀ t', X.cta t' = c → ∃ b, X.Arrives l q n (wt t') t' b ∧ ι b = j ∧ (b = w ∨ X.co b w) :=
    fun j hj t' ht' => by obtain ⟨b, hb, hbj, hco⟩ := hlow j hj t' ht'; exact ⟨b, hb, hbj, .inr hco⟩
  rcases wv_cases hwa hs hc with ⟨hfull, hv⟩ | ⟨-, hv⟩
  · rw [hv]
    intro j hj t' ht'
    simp only [Val.phase, BarState.phase_next] at hj
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
    · exact low j hj t' ht'
    by_contra hno
    push Not at hno
    have htT : t ∉ Finset.univ.filter (fun t => X.cta t = c ∧ ∃ b, X.Arrives l q n (wt t) t b ∧ ι b = s.phase ∧
        X.co b w) := fun ht => by
      obtain ⟨-, b, hb, hbj, hco⟩ := (Finset.mem_filter.1 ht).2
      obtain rfl := hw.one t b w hb hwa (hbj.trans hph)
      exact h.wf.co_irrefl b hco
    have hsub : insert t (Finset.univ.filter (fun t => X.cta t = c ∧ ∃ b, X.Arrives l q n (wt t) t b ∧
        ι b = s.phase ∧ X.co b w)) ⊆ (Finset.univ.filter (X.cta · = c)).erase t' := by
      intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · refine Finset.mem_erase.2 ⟨fun e => ?_, Finset.mem_filter.2 ⟨Finset.mem_univ _, hw.cta_of hwa⟩⟩
        subst e
        exact (hno w hwa hph.symm).1 rfl
      · obtain ⟨hxc, b, hb, hbj, hco⟩ := (Finset.mem_filter.1 hx).2
        refine Finset.mem_erase.2 ⟨fun e => ?_, Finset.mem_filter.2 ⟨Finset.mem_univ _, hxc⟩⟩
        subst e
        exact (hno b hb hbj).2 hco
    have h1 := Finset.sum_le_sum_of_subset (f := wt) hsub
    rw [Finset.sum_insert htT, ← hsum] at h1
    have h2 := Finset.sum_erase_add (Finset.univ.filter (X.cta · = c)) wt
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, ht'⟩)
    rw [hw.sum] at h2
    have := hw.pos t' ht'
    omega
  · rw [hv]; exact low

/-- **What each arrival reads** (`Inv`), by induction on the arrivals coherence-before it: an arrival reads the write
immediately coherence-before it (Atomicity), the initial value or an arrival; its phase is no less than its index, the
thread's previous wait having read a later phase written coherence-before it, and no more, since a later phase would
need its own arrival of its index coherence-before it (`out`). -/
theorem inv (h : X.Admitted) (hw : X.BarWord l c q n wt ι) : ∀ t a, X.Arrives l q n (wt t) t a → Inv X l c q n wt ι a := by
  classical
  obtain ⟨A, hA⟩ := hw.finset
  suffices H : ∀ N t a, X.Arrives l q n (wt t) t a → (A.filter (X.co · a)).card = N → Inv X l c q n wt ι a from
    fun t a ha => H _ t a ha rfl
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro t a ha hN
  obtain ⟨hrd, hwr, hla, hia⟩ := arr_ev ha
  have IH : ∀ t' b, X.Arrives l q n (wt t') t' b → X.co b a → Inv X l c q n wt ι b := by
    intro t' b hb hco
    refine ih _ (hN ▸ Finset.card_lt_card ((Finset.ssubset_iff_of_subset fun x hx => ?_).2
      ⟨b, Finset.mem_filter.2 ⟨(hA b).2 ⟨t', hb⟩, hco⟩, fun hm => h.wf.co_irrefl b (Finset.mem_filter.1 hm).2⟩))
      t' b hb rfl
    obtain ⟨hxA, hxb⟩ := Finset.mem_filter.1 hx
    obtain ⟨tx, hx'⟩ := (hA x).1 hxA
    exact Finset.mem_filter.2 ⟨hxA, h.wf.co_trans x b a hxb hco ⟨l, (arr_ev hx').2.2.1, hla⟩⟩
  obtain ⟨w, hrf⟩ := h.wf.rf_total a l hrd hla
  obtain ⟨hww, -, hlw, -⟩ := h.wf.rf_wf w l a hrf
  obtain ⟨hcowa, hatm⟩ := h.rmw_source hrf hwr
  -- an arrival coherence-before `a` is `w` or coherence-before it
  have hbtw : ∀ t' b, X.Arrives l q n (wt t') t' b → X.co b a → b = w ∨ X.co b w := by
    intro t' b hb hco
    obtain ⟨-, hbw, hbl, hbi⟩ := arr_ev hb
    by_cases he : b = w
    · exact .inl he
    rcases h.wf.co_total b w hbw hww ⟨l, hbl, hlw⟩ he with h1 | h1
    · exact .inr h1
    · exact (hatm b (hw.atomic hbl hla hbi hia)
        ⟨h1, hco⟩).elim
  -- its phase is at least its index: the thread's previous wait read a later phase, written coherence-before `a`
  have hlo : ∀ s : BarState, X.rv a = .bar s →
      (∀ t' b, X.Arrives l q n (wt t') t' b → X.co b a → (X.wv b).phase ≤ s.phase) → ι a ≤ s.phase := by
    intro s hs hvi
    rcases Nat.eq_zero_or_pos (ι a) with h0 | hpos
    · omega
    obtain ⟨a', b, ha', hidx, hb, hab, hba⟩ := hw.prev t a ha hpos
    obtain ⟨-, ha'w, ha'l, ha'i⟩ := arr_ev ha'
    obtain ⟨-, hbl, hbi⟩ := wait_ev hb
    have hco' : X.co a' a := by
      have hne : a' ≠ a := fun e => by subst e; omega
      rcases h.wf.co_total a' a ha'w hwr ⟨l, ha'l, hla⟩ hne with h1 | h1
      · exact h1
      · exact (hw.no_cycle h ⟨a', ha'l, ha'i⟩ (.tail (b := ⟨a, hla, hia⟩)
          (.tail (b := ⟨b, hbl, hbi⟩) (.single (.inl hab)) (.inl hba)) (.inr (.inr (.inl h1))))).elim
    obtain ⟨s', hs', hph', -⟩ := IH t a' ha' hco'
    obtain ⟨w', hrf', hans⟩ := hw.wait_src h hb
    obtain ⟨hw'w, -, hw'l, -⟩ := h.wf.rf_wf w' l b hrf'
    rcases hw.writes hw'w hw'l with hw'i | ⟨t'', hw'a⟩
    · have := hans _ (hw.init w' hw'i hw'l); simp at this
    · have hco'' := hw.co_rf_po h hrf' hbi hba ha
      obtain ⟨s'', hs'', -, -, hc'', -, -⟩ := IH t'' w' hw'a hco''
      have h2 := hvi t'' w' hw'a hco''
      rw [hs'] at hans
      rcases wv_cases hw'a hs'' hc'' with ⟨-, hv⟩ | ⟨-, hv⟩ <;>
      · have h1 := hans _ hv
        rw [hv] at h2
        simp only [Val.phase] at h1 h2
        omega
  rcases hw.writes hww hlw with hwi | ⟨tw, hwa⟩
  · -- `a` reads the initial value: no arrival is coherence-before it
    have hrv : X.rv a = .bar ⟨[], 0, (0, none), 0⟩ := by
      rw [h.rv_one hw.fp hrf (by simp [hw.init w hwi hlw, Val.obj]), hw.init w hwi hlw]
    have hnone : ∀ t' b, X.Arrives l q n (wt t') t' b → ¬X.co b a := by
      intro t' b hb hco
      obtain ⟨-, hbw, hbl, hbi⟩ := arr_ev hb
      rcases hbtw t' b hb hco with rfl | h1
      · exact hbi hwi
      · exact h.co_cycle h1 (h.wf.co_init w b hwi hbw ⟨l, hlw, hbl⟩ (fun e => hbi (e ▸ hwi)))
    have hvi : ∀ t' b, X.Arrives l q n (wt t') t' b → X.co b a → (X.wv b).phase ≤ (⟨[], 0, (0, none), 0⟩ : BarState).phase :=
      fun t' b hb hco => (hnone t' b hb hco).elim
    refine ⟨⟨[], 0, (0, none), 0⟩, hrv, (Nat.le_zero.1 (hlo _ hrv hvi)).symm, ?_, .inl rfl, hvi,
      fun j hj => absurd hj (Nat.not_lt_zero j)⟩
    symm
    apply Finset.sum_eq_zero
    intro x hx
    obtain ⟨-, b, hb, -, hco⟩ := (Finset.mem_filter.1 hx).2
    exact (hnone x b hb hco).elim
  · -- `a` reads `w`'s write
    obtain ⟨sw, hsw, hphw, hsumw, hcw, hviw, hloww⟩ := IH tw w hwa hcowa
    have hout := hw.out h hwa ⟨sw, hsw, hphw, hsumw, hcw, hviw, hloww⟩
    have hrvw : ∀ s, X.wv w = .bar s → X.rv a = .bar s := fun s hs => by
      rw [h.rv_one hw.fp hrf (by simp [hs, Val.obj]), hs]
    have hvi : ∀ t' b, X.Arrives l q n (wt t') t' b → X.co b a → (X.wv b).phase ≤ (X.wv w).phase := by
      intro t' b hb hco
      rcases hbtw t' b hb hco with rfl | h1
      · exact le_rfl
      · have := hviw t' b hb h1
        rcases wv_cases hwa hsw hcw with ⟨-, hv⟩ | ⟨-, hv⟩ <;> rw [hv] <;> exact this.trans (by simp [Val.phase])
    have hvii : ∀ j < (X.wv w).phase, ∀ t', X.cta t' = c →
        ∃ b, X.Arrives l q n (wt t') t' b ∧ ι b = j ∧ X.co b a := by
      intro j hj t' ht'
      obtain ⟨b, hb, hbj, rfl | h1⟩ := hout j hj t' ht'
      · exact ⟨b, hb, hbj, hcowa⟩
      · exact ⟨b, hb, hbj, h.wf.co_trans b w a h1 hcowa ⟨l, (arr_ev hb).2.2.1, hla⟩⟩
    -- its phase is its index
    have hidx : ∀ s, X.rv a = .bar s → X.wv w = .bar s → s.phase = ι a := by
      intro s hs hs'
      have hle := hlo s hs (fun t' b hb hco => by have := hvi t' b hb hco; rw [hs'] at this; exact this)
      by_contra hne
      obtain ⟨b, hb, hbj, hco⟩ := hvii (ι a) (by rw [hs']; simp only [Val.phase]; omega) t (hw.cta_of ha)
      obtain rfl := hw.one t b a hb ha hbj
      exact h.wf.co_irrefl b hco
    rcases wv_cases hwa hsw hcw with ⟨-, hv⟩ | ⟨-, hv⟩
    · -- `w` completed its phase: no arrival before `a` is of the next
      have hrva := hrvw _ hv
      refine ⟨_, hrva, hidx _ hrva hv, ?_, .inl rfl,
        fun t' b hb hco => by have := hvi t' b hb hco; rw [hv] at this; exact this,
        fun j hj => hvii j (by rw [hv]; exact hj)⟩
      symm
      apply Finset.sum_eq_zero
      intro x hx
      obtain ⟨-, b, hb, hbj, hco⟩ := (Finset.mem_filter.1 hx).2
      exfalso
      rcases hbtw x b hb hco with rfl | h1
      · simp only [BarState.phase_next] at hbj; omega
      · obtain ⟨sb, hsb, hphb, -, hcb, -, -⟩ := IH x b hb hco
        have h2 := hviw x b hb h1
        simp only [BarState.phase_next] at hbj
        rcases wv_cases hb hsb hcb with ⟨-, hvb⟩ | ⟨-, hvb⟩ <;> rw [hvb] at h2 <;> simp only [Val.phase, BarState.phase_next, BarState.phase_same] at h2 <;>
          omega
    · -- `w` added its weight: the threads before `a` in the phase are `w`'s and those before `w`
      have hrva := hrvw _ hv
      refine ⟨_, hrva, hidx _ hrva hv, ?_, .inr rfl,
        fun t' b hb hco => by have := hvi t' b hb hco; rw [hv] at this; exact this,
        fun j hj => hvii j (by rw [hv]; exact hj)⟩
      have htw : tw ∉ Finset.univ.filter (fun t => X.cta t = c ∧ ∃ b, X.Arrives l q n (wt t) t b ∧ ι b = sw.phase ∧
          X.co b w) := by
        intro hm
        obtain ⟨-, b, hb, hbj, hco⟩ := (Finset.mem_filter.1 hm).2
        obtain rfl := hw.one tw b w hb hwa (hbj.trans hphw)
        exact h.wf.co_irrefl b hco
      have heq : Finset.univ.filter (fun t => X.cta t = c ∧ ∃ b, X.Arrives l q n (wt t) t b ∧ ι b = sw.phase ∧
          X.co b a) = insert tw (Finset.univ.filter (fun t => X.cta t = c ∧ ∃ b, X.Arrives l q n (wt t) t b ∧
          ι b = sw.phase ∧ X.co b w)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hxc, b, hb, hbj, hco⟩
          rcases hbtw x b hb hco with rfl | h1
          · exact .inl (arr_th hb hwa)
          · exact .inr ⟨hxc, b, hb, hbj, h1⟩
        · rintro (rfl | ⟨hxc, b, hb, hbj, h1⟩)
          · exact ⟨hw.cta_of hwa, w, hwa, hphw.symm, hcowa⟩
          · exact ⟨hxc, b, hb, hbj, h.wf.co_trans b w a h1 hcowa ⟨l, (arr_ev hb).2.2.1, hla⟩⟩
      show sw.arrived + wt tw = ∑ t ∈ Finset.univ.filter (fun t => X.cta t = c ∧ ∃ b, X.Arrives l q n (wt t) t b ∧
        ι b = sw.phase ∧ X.co b a), wt t
      rw [heq, Finset.sum_insert htw, ← hsumw]
      omega

/-- **A write of the word holds a state an arrival is defined on**: the initial one, or one an arrival wrote. -/
theorem wv_bar (h : X.Admitted) (hw : X.BarWord l c q n wt ι) {w : E} (hww : X.Writes w) (hlw : X.In w l) :
    ∃ s : BarState, X.wv w = .bar s ∧ (s.arrived = 0 ∨ s.form = (q, none)) := by
  rcases hw.writes hww hlw with hwi | ⟨t, hwa⟩
  · exact ⟨_, hw.init w hwi hlw, .inl rfl⟩
  · obtain ⟨s, hs, -, -, hc, -, -⟩ := hw.inv h t w hwa
    rcases wv_cases hwa hs hc with ⟨-, hv⟩ | ⟨-, hv⟩
    · exact ⟨_, hv, .inl rfl⟩
    · exact ⟨_, hv, .inr rfl⟩

/-- **A read of the word returns a state an arrival is defined on** (`wv_bar`). -/
theorem rv_bar (h : X.Admitted) (hw : X.BarWord l c q n wt ι) {b : E} (hb : X.Reads b)
    (hl : X.In b l) : ∃ s : BarState, X.rv b = .bar s ∧ (s.arrived = 0 ∨ s.form = (q, none)) := by
  obtain ⟨w, hrf⟩ := h.wf.rf_total b l hb hl
  obtain ⟨hww, -, hlw, -⟩ := h.wf.rf_wf w l b hrf
  obtain ⟨s, hs, hc⟩ := hw.wv_bar h hww hlw
  exact ⟨s, by rw [h.rv_one hw.fp hrf (by simp [hs, Val.obj]), hs], hc⟩

/-- **The phase a thread's `m`-th barrier joins** is `m`. -/
theorem phase (h : X.Admitted) (hw : X.BarWord l c q n wt ι) {t : I.Th} {a : E} (ha : X.Arrives l q n (wt t) t a) :
    (X.rv a).phase = ι a := by
  obtain ⟨s, hs, hph, -⟩ := hw.inv h t a ha
  rw [hs]; exact hph

/-- A wait that returned read an arrival's write past the phase it waits for. -/
theorem wait_arr (h : X.Admitted) (hw : X.BarWord l c q n wt ι) {p : Nat} {t : I.Th} {b : E} (hb : X.WaitsOn l p t b) :
    ∃ tw w, X.Arrives l q n (wt tw) tw w ∧ X.rf w l b ∧ p < (X.wv w).phase := by
  obtain ⟨w, hrf, hans⟩ := hw.wait_src h hb
  obtain ⟨hww, -, hlw, -⟩ := h.wf.rf_wf w l b hrf
  rcases hw.writes hww hlw with hwi | ⟨tw, hwa⟩
  · have := hans _ (hw.init w hwi hlw); simp at this
  · obtain ⟨s, hs, -, -, hc, -, -⟩ := hw.inv h tw w hwa
    refine ⟨tw, w, hwa, hrf, ?_⟩
    rcases wv_cases hwa hs hc with ⟨-, hv⟩ | ⟨-, hv⟩ <;> rw [hv] <;> exact hans _ hv

/-- **The last arrival of a phase**: a wait for phase `p` that returned means every thread of the CTA made its `p`-th
arrival. -/
theorem arrived (h : X.Admitted) (hw : X.BarWord l c q n wt ι) {p : Nat} {t' : I.Th} {b : E} (hb : X.WaitsOn l p t' b)
    (t : I.Th) (ht : X.cta t = c) : ∃ a, X.Arrives l q n (wt t) t a ∧ ι a = p := by
  obtain ⟨tw, w, hwa, -, hp⟩ := hw.wait_arr h hb
  obtain ⟨a, ha, hap, -⟩ := hw.out h hwa (hw.inv h tw w hwa) p hp t ht
  exact ⟨a, ha, hap⟩

/-- **A wait synchronizes with the arrivals of its phase**: a wait for phase `p ≥ m` synchronizes with a thread's
`m`-th arrival: the wait read an arrival's write past `p`, which the `m`-th arrival is or is coherence-before (`inv`),
so it is in the wait's history (`Exec.CountedFp.chain`, `Exec.Sync.of_obs`). -/
theorem sync (h : X.Admitted) (hw : X.BarWord l c q n wt ι) {t t' : I.Th} {p : Nat} {a b : E}
    (ha : X.Arrives l q n (wt t) t a) (hb : X.WaitsOn l p t' b) (hp : ι a ≤ p) : X.Sync a b := by
  classical
  obtain ⟨tw, w, hwa, hrf, hpw⟩ := hw.wait_arr h hb
  obtain ⟨hrd, hbl, hbi⟩ := wait_ev hb
  obtain ⟨-, haw, hal, hai⟩ := arr_ev ha
  obtain ⟨-, hww, hwl, hwi⟩ := arr_ev hwa
  have haw' : a = w ∨ X.co a w := by
    by_cases he : a = w
    · exact .inl he
    rcases h.wf.co_total a w haw hww ⟨l, hal, hwl⟩ he with h1 | h1
    · exact .inr h1
    · obtain ⟨s, hs, hph, -, -, hvi, -⟩ := hw.inv h t a ha
      have := hvi tw w hwa h1
      omega
  obtain ⟨A, hA⟩ := hw.finset
  have hc : X.CountedFp [l] A := CountedFp.of_word h
    (fun w hw' hl => (hw.writes hw' hl).imp_right fun ⟨t, ht⟩ => (hA w).2 ⟨t, ht⟩) fun a ha =>
      let ⟨_, _, _, u, he⟩ := (hA a).1 ha; ⟨_, _, _, _, _, u, he, rfl, fun v => by cases v <;> simp [Upd.eval]⟩
  have hhop : X.ReadsFrom w b ∧ X.AtomicWith w b := ⟨.of_lone hrf fun l' hl' => by
    obtain ⟨r', k', v, he⟩ := hb; simpa [Exec.In, fp_own he, Ev.fp, lone.byte] using hl', hw.atomic hwl hbl hwi hbi⟩
  have hobs : Relation.TransGen (fun a b => X.ReadsFrom a b ∧ X.AtomicWith a b) a b := by
    rcases haw' with rfl | h1
    · exact .single hhop
    · exact .tail (hc.chain h a ((hA a).2 ⟨t, ha⟩) w ((hA w).2 ⟨tw, hwa⟩) h1) hhop
  have hms := hw.strong hal hbl hai hbi
  obtain ⟨r, k, u, he⟩ := ha
  obtain ⟨r', k', v, hbe⟩ := hb
  exact Sync.of_obs (.inr ⟨hobs, hms⟩) (by simp [Exec.rel, he, Op.rel, Exec.acc?])
    (heads_own hbe (by simp [Op.readOp]) (by simp [Op.query])) (by simp [Exec.acq, hbe, Op.acq, Exec.acc?]) hms
    (fun e => by subst e; rw [he] at hbe; simp at hbe)

/-- **The waits of a phase**: an access before a thread's `m`-th arrival is caused before every access after a wait
for phase `p ≥ m` (`sync`). -/
theorem publish (h : X.Admitted) (hw : X.BarWord l c q n wt ι) {t t' : I.Th} {p : Nat} {a b x y : E}
    (ha : X.Arrives l q n (wt t) t a) (hb : X.WaitsOn l p t' b) (hp : ι a ≤ p) (hx : X.CausalPo x a) (hy : X.CausalPo b y)
    (px : X.proxy x = .generic) (py : X.proxy y = .generic) (ad : X.address x = X.address y := by simp) : X.Cause x y := by
  obtain ⟨r, k, u, he⟩ := ha
  obtain ⟨r', k', v, hb'⟩ := hb
  exact LemSync.sync_cause h hx (hw.sync h ⟨r, k, u, he⟩ ⟨r', k', v, hb'⟩ hp) (not_restrictedFence_acc he)
    (not_restrictedFence_acc hb') hy px py ad

/-- **A phase every thread arrives at is past at the word's last write**: where every thread of the CTA made its
`p`-th arrival, a coherence-last write of the word wrote a phase past `p`. It is an arrival (one is coherence-after the
initial value); a phase below `p` read would have its own thread's `p`-th arrival coherence-before it (`inv`), and at
phase `p` the arrivals of every other thread are coherence-before it, so with its own weight they make the count. -/
theorem last (h : X.Admitted) (hw : X.BarWord l c q n wt ι) {p : Nat}
    (hall : ∀ t, X.cta t = c → ∃ a, X.Arrives l q n (wt t) t a ∧ ι a = p) {t0 : I.Th} (ht0 : X.cta t0 = c) {L : E}
    (hLw : X.Writes L) (hLl : X.In L l) (hlast : ∀ w', X.Writes w' → X.In w' l → ¬X.co L w') :
    p < (X.wv L).phase := by
  classical
  have hbef : ∀ t a, X.Arrives l q n (wt t) t a → a = L ∨ X.co a L := fun t a ha => by
    obtain ⟨-, haw, hal, -⟩ := arr_ev ha
    by_cases he : a = L
    · exact .inl he
    · rcases h.wf.co_total a L haw hLw ⟨l, hal, hLl⟩ he with h1 | h1
      · exact .inr h1
      · exact (hlast a haw hal h1).elim
  have hge : ∀ t a (s : BarState), X.Arrives l q n (wt t) t a → X.rv a = .bar s → (s.arrived = 0 ∨ s.form = (q, none)) →
      s.phase ≤ (X.wv a).phase := fun t a s ha hs hc => by
    rcases wv_cases ha hs hc with ⟨-, hv⟩ | ⟨-, hv⟩ <;> rw [hv] <;> simp [Val.phase]
  obtain ⟨a0, ha0, -⟩ := hall t0 ht0
  rcases hw.writes hLw hLl with hLi | ⟨tL, hLa⟩
  · obtain ⟨-, ha0w, ha0l, ha0i⟩ := arr_ev ha0
    exact (hlast a0 ha0w ha0l (h.wf.co_init L a0 hLi ha0w ⟨l, hLl, ha0l⟩ fun e => ha0i (e ▸ hLi))).elim
  obtain ⟨s, hs, hph, hsum, hc, hvi, -⟩ := hw.inv h tL L hLa
  rcases lt_trichotomy s.phase p with hlt | heq | hgt
  · obtain ⟨aL, haL, haLp⟩ := hall tL (hw.cta_of hLa)
    rcases hbef tL aL haL with rfl | hco
    · omega
    · obtain ⟨sa, hsa, hpha, -, hca, -, -⟩ := hw.inv h tL aL haL
      have h1 := hvi tL aL haL hco
      have h2 := hge tL aL sa haL hsa hca
      omega
  · have hsub : (Finset.univ.filter (X.cta · = c)).erase tL ⊆ Finset.univ.filter (fun t => X.cta t = c ∧
        ∃ b, X.Arrives l q n (wt t) t b ∧ ι b = s.phase ∧ X.co b L) := by
      intro t ht
      obtain ⟨hne, htc⟩ := Finset.mem_erase.1 ht
      have htc' := (Finset.mem_filter.1 htc).2
      obtain ⟨a, ha, hap⟩ := hall t htc'
      refine Finset.mem_filter.2 ⟨Finset.mem_univ _, htc', a, ha, hap.trans heq.symm, ?_⟩
      rcases hbef t a ha with rfl | hco
      · exact (hne (arr_th ha hLa)).elim
      · exact hco
    have h1 := Finset.sum_le_sum_of_subset (f := wt) hsub
    rw [← hsum] at h1
    have h2 := Finset.sum_erase_add (Finset.univ.filter (X.cta · = c)) wt
      (Finset.mem_filter.2 ⟨Finset.mem_univ _, hw.cta_of hLa⟩)
    rw [hw.sum] at h2
    rcases wv_cases hLa hs hc with ⟨-, hv⟩ | ⟨hlt, -⟩
    · rw [hv]; simp only [Val.phase, BarState.phase_next]; omega
    · omega
  · exact lt_of_lt_of_le hgt (hge tL L s hLa hs hc)

end BarWord

/-! ## Rounds -/

/-- An access outside the barrier words `W` of the threads' CTAs. -/
def OffWords (X : Exec I E) (W : I.Cta → I.Loc) (x : E) : Prop := ∀ t, ¬X.In x (W (X.cta t))

/-- **The rounds of an execution's accesses**: `W c` is the barrier word of CTA `c` (one of a thread's), its count `N c` named `Q c`, a thread's weight
`wt` and an arrival's index `ι`; `ρ x` is the round of each thread's access `x` outside the barrier words: it precedes
its thread's arrival of index `ρ x`, and follows a wait of its thread for each of its earlier arrivals. Read off a
thread's records: its `m`-th `bar.sync` arrives with index `m` (`Step.barEvs`), and an access between its `j`-th and
`(j + 1)`-th is of round `j`. -/
structure Rounds [Fintype I.Th] (X : Exec I E) (W : I.Cta → I.Loc) (Q N : I.Cta → Nat) (wt : I.Th → Nat)
    (ι ρ : E → Nat) : Prop where
  word : ∀ t, X.BarWord (W (X.cta t)) (X.cta t) (Q (X.cta t)) (N (X.cta t)) wt ι
  after : ∀ x t r k y a, X.ev x = .own t r k y → X.IsMemOp x → X.OffWords W x →
    X.Arrives (W (X.cta t)) (Q (X.cta t)) (N (X.cta t)) (wt t) t a → ι a = ρ x → X.CausalPo x a
  before : ∀ y t r k z m, X.ev y = .own t r k z → X.IsMemOp y → X.OffWords W y → m < ρ y →
    ∃ a b, X.Arrives (W (X.cta t)) (Q (X.cta t)) (N (X.cta t)) (wt t) t a ∧ ι a = m ∧
      X.WaitsOn (W (X.cta t)) (X.rv a).phase t b ∧ X.CausalPo b y

namespace Rounds

variable [Fintype I.Th] {W : I.Cta → I.Loc} [∀ c, I.Lone (W c)] {Q N : I.Cta → Nat} {wt : I.Th → Nat} {ι ρ : E → Nat}

/-- **An earlier round's access is caused before a later round's**, in one CTA: the later access's thread waited for
the earlier round's phase, which every thread of the CTA arrived at (`BarWord.arrived`), the earlier access's thread
after it (`BarWord.publish`). -/
theorem cause (h : X.Admitted) (hR : X.Rounds W Q N wt ι ρ) {x y : E} {t t' : I.Th} {r r' : I.Rec} {k k' : Nat}
    {u v : Ev I.Loc} (hx : X.ev x = .own t r k u) (hy : X.ev y = .own t' r' k' v) (hmx : X.IsMemOp x) (hmy : X.IsMemOp y)
    (hox : X.OffWords W x) (hoy : X.OffWords W y) (hc : X.cta t = X.cta t') (hlt : ρ x < ρ y)
    (px : X.proxy x = .generic) (py : X.proxy y = .generic) (ad : X.address x = X.address y := by simp) : X.Cause x y := by
  obtain ⟨a', b, ha', hia', hb, hby⟩ := hR.before y t' r' k' v (ρ x) hy hmy hoy hlt
  rw [← hc] at ha' hb
  have hw := hR.word t
  rw [hw.phase h ha', hia'] at hb
  obtain ⟨a, ha, hia⟩ := hw.arrived h hb t rfl
  exact hw.publish h ha hb hia.le (hR.after x t r k u a hx hmx hox ha hia) hby px py ad

/-- **No race from the footprint rule**: where every access is a thread's, a thread's own overlapping accesses are
ordered (program order), and two threads' accesses of one byte, one a write, outside the barrier words, are atomic
with each other or of two rounds of one CTA (two threads' accesses of one round, or of two CTAs, both reads), and no
write touches an `ld.global.nc` read's byte (`hnc`). -/
theorem no_race (h : X.Admitted) (hR : X.Rounds W Q N wt ι ρ)
    (hthr : ∀ e, X.IsMemOp e → ¬X.IsInit e → ∃ t r k y, X.ev e = .own t r k y)
    (hnc : ∀ {i w : E} {t r k fp v}, X.ev i = .own t r k (.acc ⟨fp, .nc v⟩) → X.Writes w → ¬X.IsInit w → ¬X.Overlap w i)
    (hpo : ∀ a b t r r' k k' y y', X.ev a = .own t r k y → X.ev b = .own t r' k' y' → X.IsMemOp a → X.IsMemOp b → a ≠ b →
      X.proxy a = .generic → X.proxy b = .generic → X.Cause a b ∨ X.Cause b a)
    (hrule : ∀ a b t t' r r' k k' y y', X.ev a = .own t r k y → X.ev b = .own t' r' k' y' → t ≠ t' → X.IsMemOp a →
      X.IsMemOp b → X.Overlap a b → (X.Writes a ∨ X.Writes b) → X.OffWords W a → X.OffWords W b →
      X.AtomicWith a b ∨ (X.cta t = X.cta t' ∧ ρ a ≠ ρ b))
    (had : ∀ a b, ¬X.IsInit a → ¬X.IsInit b → X.Overlap a b → X.address a = X.address b := by simp) : ¬X.Race := by
  rintro ⟨l, a, b, hwr, mb, ia, ib, la, lb, hu, hat, hab, hba, -⟩
  have hne := Exec.ne_of_conflict hwr ia hu hat
  have ma : X.IsMemOp a := .inr hwr
  by_cases hoa : X.OffWords W a
  · by_cases hob : X.OffWords W b
    · obtain ⟨t, r, k, y, ha⟩ := hthr a ma ia
      obtain ⟨t', r', k', y', hb⟩ := hthr b mb ib
      have pa := proxy_own ha (by rintro fp v rfl; exact hnc ha hwr ia ⟨l, la, la⟩)
      have pb := proxy_own hb (by rintro fp v rfl; exact hnc hb hwr ia ⟨l, la, lb⟩)
      by_cases ht : t = t'
      · subst ht
        rcases hpo a b t r r' k k' y y' ha hb ma mb hne pa pb with h' | h'
        · exact hab h'
        · exact hba h'
      · rcases hrule a b t t' r r' k k' y y' ha hb ht ma mb ⟨l, la, lb⟩ (.inl hwr) hoa hob with h' | ⟨hc, hρ⟩
        · exact hat h'
        · rcases Nat.lt_or_gt_of_ne hρ with hlt | hlt
          · exact hab (hR.cause h ha hb ma mb hoa hob hc hlt pa pb (had a b ia ib ⟨l, la, lb⟩))
          · exact hba (hR.cause h hb ha mb ma hob hoa hc.symm hlt pb pa (had b a ib ia ⟨l, lb, la⟩))
    · simp only [OffWords, not_forall, not_not] at hob
      obtain ⟨c, hbw⟩ := hob
      obtain rfl := (hR.word c).fp b l hbw lb
      exact hat ((hR.word c).atomic la hbw ia ib)
  · simp only [OffWords, not_forall, not_not] at hoa
    obtain ⟨c, haw⟩ := hoa
    obtain rfl := (hR.word c).fp a l haw la
    exact hat ((hR.word c).atomic haw lb ia ib)

end Rounds

/-! ## Each load's last write -/

/-- **A read returns the write caused last before it**: in an admitted execution, a read of byte
`l` caused after the write `w0` of `l`, where every other write of `l` is the initial value, caused before `w0` or
caused after the read, reads `l` from `w0`. -/
theorem rf_last (h : X.Admitted) {w0 y : E} {l : I.Loc} (hw0 : X.Writes w0) (hl0 : X.In w0 l) (hi0 : ¬X.IsInit w0)
    (hc : X.Cause w0 y) (hy : ¬X.IsInit y) (hne : w0 ≠ y)
    (hall : ∀ w, X.Writes w → X.In w l → w ≠ w0 → X.IsInit w ∨ X.Cause w w0 ∨ X.Cause y w) {w : E}
    (hrf : X.rf w l y) : w = w0 := by
  by_contra hww
  obtain ⟨hww', -, hwl, -⟩ := h.wf.rf_wf w l y hrf
  have h1 : X.co w0 w := h.co_of_cause_rf hrf hw0 hl0 (Ne.symm hww) hne hc
  rcases hall w hww' hwl hww with hi | hc' | hc'
  · exact h.co_cycle h1 (h.wf.co_init w w0 hi hw0 ⟨l, hwl, hl0⟩ hww)
  · exact h.co_cycle h1 (h.co_of_cause hww' hw0 ⟨l, hwl, hl0⟩ hww hc')
  · exact h.not_cause_rf hrf hc'

/-- **A read caused before every non-initial write of its byte reads its initial value.** -/
theorem rf_first (h : X.Admitted) {y : E} {l : I.Loc} (hy : ¬X.IsInit y)
    (hall : ∀ w, X.Writes w → X.In w l → X.IsInit w ∨ X.Cause y w) {w : E} (hrf : X.rf w l y) : X.IsInit w := by
  obtain ⟨hww, -, hwl, -⟩ := h.wf.rf_wf w l y hrf
  exact (hall w hww hwl).resolve_right (h.not_cause_rf hrf)

/-- **A read caused after a non-initial write of its byte does not read the initial value.** -/
theorem rf_not_init (h : X.Admitted) {w0 y : E} {l : I.Loc} (hw0 : X.Writes w0) (hl0 : X.In w0 l) (hi0 : ¬X.IsInit w0)
    (hc : X.Cause w0 y) (hy : ¬X.IsInit y) (hne : w0 ≠ y) {w : E} (hrf : X.rf w l y) :
    ¬X.IsInit w := by
  intro hi
  obtain ⟨hww', -, hwl, -⟩ := h.wf.rf_wf w l y hrf
  have hww : w ≠ w0 := fun e => hi0 (e ▸ hi)
  exact h.co_cycle (h.co_of_cause_rf hrf hw0 hl0 (Ne.symm hww) hne hc)
    (h.wf.co_init w w0 hi hw0 ⟨l, hwl, hl0⟩ hww)

/-! ## No hang -/

/-- An arrival at the counted word `l`: a thread's read-modify-write adding one, of any strength (a warp instance's is
weak). -/
def Arrival (X : Exec I E) (l : I.Loc) (a : E) : Prop :=
  ∃ t r k s u, X.ev a = .own t r k (.acc ⟨[l], .rmw s .rendezvousArrive none u⟩)

/-- **A counted word** `l` (`Step.syncEvs`' words): its initial value counts no arrival, and every other event at it
is a thread's arrival, meeting or wait for some count, at it alone. -/
structure Counted (X : Exec I E) (l : I.Loc) : Prop where
  init : ∀ w, X.IsInit w → X.In w l → X.wv w = .arrived 0
  acc : ∀ e, X.In e l → ¬X.IsInit e → X.Arrival l e ∨ (∃ t r k o i, X.ev e = .own t r k (.meet l o i)) ∨
    ∃ t r k s n v, X.ev e = .own t r k (.acc ⟨[l], .read s (.wait (.reached n)) v⟩)

/-- A counted word's events are at it alone. -/
theorem Counted.one {l : I.Loc} [lone : I.Lone l] (hC : X.Counted l) {e : E} {l' : I.Loc} (h1 : X.In e l) (h2 : X.In e l') : l' = l := by
  by_cases hi : X.IsInit e
  · obtain ⟨l0, v0, he⟩ := hi
    simp only [Exec.In, Exec.fp, he, List.mem_singleton] at h1 h2
    rw [h1, h2]
  · rcases hC.acc e h1 hi with ⟨t, r, k, s, u, he⟩ | ⟨t, r, k, o, i, he⟩ | ⟨t, r, k, s, n, v, he⟩ <;>
      simpa [Exec.In, fp_own he, Ev.fp, lone.byte] using h2

/-- A counted word's writes are its initial values and its arrivals. -/
theorem Counted.writes {l : I.Loc} (hC : X.Counted l) {w : E} (hw : X.Writes w) (hl : X.In w l) :
    X.IsInit w ∨ X.Arrival l w := by
  by_cases hi : X.IsInit w
  · exact .inl hi
  · rcases hC.acc w hl hi with ha | ⟨t, r, k, o, i, he⟩ | ⟨t, r, k, s, n, v, he⟩
    · exact .inr ha
    all_goals simp [Exec.Writes, Exec.acc?, he, Op.writes] at hw

open Classical in
/-- **A counted word holds a count**: where its arrivals are finitely many (`A`; `arrivals` gives them where each
thread arrives at most once), every read of it returns a count, reading the initial value or an arrival
(`bar_count`). -/
theorem Counted.rv_arrived (h : X.Admitted) {l : I.Loc} [I.Lone l] (hC : X.Counted l) {A : Finset E}
    (hA : ∀ a, a ∈ A ↔ X.Arrival l a) {b : E} (hb : X.Reads b) (hbl : X.In b l) :
    ∃ k, X.rv b = .arrived k := by
  obtain ⟨w, hrf⟩ := h.wf.rf_total b l hb hbl
  obtain ⟨hww, -, hlw, -⟩ := h.wf.rf_wf w l b hrf
  have hrv := h.rv_one (fun e l' h1 h2 => hC.one h1 h2) hrf
  rcases hC.writes hww hlw with hwi | hwA
  · exact ⟨0, by rw [hrv (by simp [hC.init w hwi hlw, Val.obj]), hC.init w hwi hlw]⟩
  · have hwv := bar_count (A := A) h (fun e l' h1 h2 => hC.one h1 h2)
      (fun w hw hl => (hC.writes hw hl).imp_right (hA w).2) (fun a ha => (hA a).1 ha) hC.init w ((hA w).2 hwA)
    exact ⟨_, by rw [hrv (by simp [hwv, Val.obj]), hwv]⟩

/-- **A wait answers on its word's last write** in an execution `H` of some of `X`'s events (where a stall's wait fails,
`Exec.HangAt`): some value `v`, an object's state, that every coherence-last write in `H` of a byte the wait reads
holds, some such write existing, on which the wait answers. -/
def AnswersLast (X : Exec I E) {D : E → Prop} (H : Exec I {e // D e}) (b : E) : Prop :=
  ∃ v : Val, v.obj = true ∧
    (∃ w l, X.In b l ∧ H.Writes w ∧ H.In w l ∧ ∀ w', H.Writes w' → H.In w' l → ¬H.co w w') ∧
    (∀ w l, X.In b l → H.Writes w → H.In w l → (∀ w', H.Writes w' → H.In w' l → ¬H.co w w') → H.wv w = v) ∧
    ((X.acc? b).map fun a => (a.2.withVal v).answers) = some true

section RestrictsTo

variable {D : E → Prop} {H : Exec I {e // D e}}

theorem RestrictsTo.own_iff (hp : X.RestrictsTo D H) {x : {e // D e}} {t : I.Th} {r : I.Rec} {k : Nat} {y : Ev I.Loc} :
    H.ev x = .own t r k y ↔ X.ev x.1 = .own t r k y := by
  classical
  refine ⟨fun h => ?_, hp.own⟩
  have := hp.1 x
  rw [h] at this
  exact this.symm

/-- **An execution of some events reads each as `X` does** (`Exec.RestrictsTo`): its footprint, whether it reads, writes or
is an initial value, the value it read and the value it wrote (`Event.mapE` changes only a unit's issue and a copy's
source). -/
theorem RestrictsTo.agree (hp : X.RestrictsTo D H) (x : {e // D e}) :
    H.fp x = X.fp x.1 ∧ (H.Reads x ↔ X.Reads x.1) ∧ (H.Writes x ↔ X.Writes x.1) ∧ (H.IsInit x ↔ X.IsInit x.1) ∧
      H.rv x = X.rv x.1 ∧ H.wv x = X.wv x.1 := by
  have h := hp.1 x
  cases hH : H.ev x with
  | init l v =>
    rw [hH] at h
    simp only [Event.mapE] at h
    simp [Exec.fp, Exec.Reads, Exec.acc?, Exec.Writes, Exec.IsInit, Exec.rv, Exec.wv, hH, ← h]
  | own t r k y =>
    rw [hH] at h
    simp only [Event.mapE] at h
    cases y with
    | acc a =>
      obtain ⟨fp, a⟩ := a
      cases a <;> simp [Exec.fp, Exec.Reads, Exec.acc?, Exec.Writes, Exec.IsInit, Exec.rv, Exec.wv, hH, ← h, Op.reads,
        Op.writes, Op.rv?]
    | _ => simp [Exec.fp, Exec.Reads, Exec.acc?, Exec.Writes, Exec.IsInit, Exec.rv, Exec.wv, hH, ← h]
  | unit i b =>
    rw [hH] at h
    simp only [Event.mapE] at h
    obtain ⟨fp', b⟩ := b
    cases b with
    | copy src' =>
      -- a copy writes what its source read, which `X` reads alike
      have h2 := hp.1 src'
      simp [Exec.fp, Exec.Reads, Exec.acc?, Exec.Writes, Exec.IsInit, Exec.rv, Exec.wv, hH, ← h,
        Op.mapR]
      rw [← h2]
      cases H.ev src' with
      | init l v => simp [Event.mapE, Op.reads, Op.writes, Op.rv?]
      | own t r k y =>
        cases y with
        | acc a => obtain ⟨fp, a⟩ := a; cases a <;> simp [Event.mapE, Op.reads, Op.writes, Op.rv?]
        | _ => simp [Event.mapE, Op.reads, Op.writes, Op.rv?]
      | unit j b => obtain ⟨fp, b⟩ := b; cases b <;> simp [Event.mapE, Op.mapR, Op.reads, Op.writes, Op.rv?]
    | _ => simp [Exec.fp, Exec.Reads, Exec.acc?, Exec.Writes, Exec.IsInit, Exec.rv, Exec.wv, hH, ← h,
      Op.mapR, Op.reads, Op.writes, Op.rv?]

theorem RestrictsTo.In (hp : X.RestrictsTo D H) (x : {e // D e}) (l : I.Loc) : H.In x l ↔ X.In x.1 l := by
  simp only [Exec.In, (hp.agree x).1]

theorem RestrictsTo.Writes (hp : X.RestrictsTo D H) (x : {e // D e}) : H.Writes x ↔ X.Writes x.1 := (hp.agree x).2.2.1

theorem RestrictsTo.IsInit (hp : X.RestrictsTo D H) (x : {e // D e}) : H.IsInit x ↔ X.IsInit x.1 := (hp.agree x).2.2.2.1

theorem RestrictsTo.wv (hp : X.RestrictsTo D H) (x : {e // D e}) : H.wv x = X.wv x.1 := (hp.agree x).2.2.2.2.2

theorem RestrictsTo.rv (hp : X.RestrictsTo D H) (x : {e // D e}) : H.rv x = X.rv x.1 := (hp.agree x).2.2.2.2.1

theorem RestrictsTo.po (hp : X.RestrictsTo D H) {x y : {e // D e}} : H.po x y ↔ X.po x.1 y.1 := by
  classical
  unfold Exec.po
  rw [hp.2.1]
  constructor
  · rintro ⟨t, r, r', k, k', u, v, h1, h2, ho⟩; exact ⟨t, r, r', k, k', u, v, hp.own_iff.1 h1, hp.own_iff.1 h2, ho⟩
  · rintro ⟨t, r, r', k, k', u, v, h1, h2, ho⟩; exact ⟨t, r, r', k, k', u, v, hp.own h1, hp.own h2, ho⟩

theorem RestrictsTo.arrives (hp : X.RestrictsTo D H) {l : I.Loc} {n w : Nat} {t : I.Th} {a : {e // D e}} :
    H.Arrives l q n w t a ↔ X.Arrives l q n w t a.1 := by
  simp only [Exec.Arrives, hp.own_iff]

theorem RestrictsTo.waitsOn (hp : X.RestrictsTo D H) {l : I.Loc} {p : Nat} {t : I.Th} {b : {e // D e}} :
    H.WaitsOn l p t b ↔ X.WaitsOn l p t b.1 := by
  simp only [Exec.WaitsOn, hp.own_iff]

/-- **A barrier word in the execution of its done events**: where every done event at the word has its thread's
earlier events done, the done events keep the word's structure. -/
theorem BarWord.done [Fintype I.Th] {l : I.Loc} [I.Lone l] {c : I.Cta} {q n : Nat} {wt : I.Th → Nat} {ι : E → Nat}
    (hp : X.RestrictsTo D H) (hw : X.BarWord l c q n wt ι)
    (hcl : ∀ a x, D a → X.In a l → ¬X.IsInit a → X.po x a → D x) : H.BarWord l c q n wt (fun x => ι x.1) where
  init w hi hl := by
    rw [hp.wv]; exact hw.init w.1 ((hp.IsInit w).1 hi) ((hp.In w l).1 hl)
  acc e he hi := by
    obtain ⟨t, hc, ha | ⟨p, hb⟩⟩ := hw.acc e.1 ((hp.In e l).1 he) fun h => hi ((hp.IsInit e).2 h)
    · exact ⟨t, by rw [hp.2.2.1]; exact hc, .inl (hp.arrives.2 ha)⟩
    · exact ⟨t, by rw [hp.2.2.1]; exact hc, .inr ⟨p, hp.waitsOn.2 hb⟩⟩
  bound := let ⟨M, hM⟩ := hw.bound; ⟨M, fun t a ha => hM t a.1 (hp.arrives.1 ha)⟩
  one t a a' ha ha' he := Subtype.ext (hw.one t a.1 a'.1 (hp.arrives.1 ha) (hp.arrives.1 ha') he)
  prev t a ha hi := by
    obtain ⟨a', b, ha', hi', hb, h1, h2⟩ := hw.prev t a.1 (hp.arrives.1 ha) hi
    have hbD : D b := hcl a.1 b a.2 (BarWord.arr_ev (hp.arrives.1 ha)).2.2.1 (BarWord.arr_ev (hp.arrives.1 ha)).2.2.2 h2
    have ha'D : D a' := hcl b a' hbD (BarWord.wait_ev hb).2.1 (BarWord.wait_ev hb).2.2 h1
    refine ⟨⟨a', ha'D⟩, ⟨b, hbD⟩, hp.arrives.2 ha', hi', ?_, hp.po.2 h1, hp.po.2 h2⟩
    rw [hp.rv]; exact hp.waitsOn.2 hb
  pos t ht := hw.pos t (by rw [← hp.2.2.1]; exact ht)
  sum := by rw [hp.2.2.1]; exact hw.sum

/-- **A counted word holds the count of its done arrivals last** in the execution `H` of the done events `D`: some
write of it is coherence-last there (`last_write`), and every such write counts the done arrivals, the initial value
where there are none, else an arrival every other is coherence-before (`bar_count`). -/
theorem Counted.last {l : I.Loc} [lone : I.Lone l] (hC : X.Counted l) (hp : X.RestrictsTo D H) (hH : H.Admitted) {w0 : E}
    (hw0 : X.IsInit w0) (hl0 : X.In w0 l) (hD0 : D w0) {A : Finset E} (hA : ∀ a, a ∈ A ↔ X.Arrival l a ∧ D a) :
    (∃ w, H.Writes w ∧ H.In w l ∧ ∀ w', H.Writes w' → H.In w' l → ¬H.co w w') ∧
      ∀ w, H.Writes w → H.In w l → (∀ w', H.Writes w' → H.In w' l → ¬H.co w w') → H.wv w = .arrived A.card := by
  classical
  have hAH : ∀ x, x ∈ A.subtype D ↔ x.1 ∈ A := fun x => Finset.mem_subtype
  rw [← Finset.filter_true_of_mem fun a ha => ((hA a).1 ha).2, ← Finset.card_subtype]
  -- in `H` the word's writes are its initial value and the done arrivals
  have hw : ∀ x, H.Writes x → H.In x l → H.IsInit x ∨ x ∈ A.subtype D := fun x hx hl =>
    (hC.writes ((hp.Writes x).1 hx) ((hp.In x l).1 hl)).imp (hp.IsInit x).2 fun ha => (hAH x).2 ((hA x.1).2 ⟨ha, x.2⟩)
  have harr : ∀ x ∈ A.subtype D, ∃ t r k s u, H.ev x = .own t r k (.acc ⟨[l], .rmw s .rendezvousArrive none u⟩) :=
    fun x hx => let ⟨t, r, k, s, u, he⟩ := ((hA x.1).1 ((hAH x).1 hx)).1; ⟨t, r, k, s, u, hp.own he⟩
  have hinit : ∀ x, H.IsInit x → H.In x l → H.wv x = .arrived 0 := fun x hi hl => by
    rw [hp.wv]; exact hC.init x.1 ((hp.IsInit x).1 hi) ((hp.In x l).1 hl)
  have hcnt := bar_count hH (fun x l' h1 h2 => hC.one ((hp.In x l).1 h1) ((hp.In x l').1 h2)) hw harr hinit
  have hev : ∀ x ∈ A.subtype D, H.Writes x ∧ H.In x l ∧ ¬H.IsInit x := fun x hx => by
    obtain ⟨t, r, k, s, u, he⟩ := harr x hx
    exact ⟨by simp [Exec.Writes, Exec.acc?, he, Op.writes], by simp [Exec.In, fp_own he, Ev.fp, lone.byte], not_init_own he⟩
  refine ⟨last_write hH hw (fun x hx => ⟨(hev x hx).1, (hev x hx).2.1⟩) ((hp.IsInit ⟨w0, hD0⟩).2 hw0)
    ((hp.In _ l).2 hl0), fun w hww hwl hlast => ?_⟩
  rcases hw w hww hwl with hi | ha
  · -- no arrival is done: each would be coherence-after the initial value
    have hA0 : A.subtype D = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun x hx => by
      obtain ⟨hwx, hlx, hix⟩ := hev x hx
      exact hlast x hwx hlx (hH.wf.co_init w x hi hwx ⟨l, hwl, hlx⟩ fun e => by subst e; exact hix hi)
    rw [hA0, hinit w hi hwl]; rfl
  · -- `w` is an arrival every other one is coherence-before
    rw [hcnt w ha]
    have hf : (A.subtype D).filter (H.co · w) = (A.subtype D).erase w := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_erase]
      constructor
      · rintro ⟨hx, hco⟩; exact ⟨fun e => by subst e; exact hH.wf.co_irrefl _ hco, hx⟩
      · rintro ⟨hne, hx⟩
        obtain ⟨hwx, hlx, -⟩ := hev x hx
        refine ⟨hx, ?_⟩
        rcases hH.wf.co_total x w hwx hww ⟨l, hlx, hwl⟩ hne with hco | hco
        · exact hco
        · exact absurd hco (hlast x hwx hlx)
    rw [hf, Finset.card_erase_of_mem ha]
    have := Finset.card_pos.2 ⟨w, ha⟩
    congr 1
    omega

/-- **A wait at a counted word whose arrivals are all done answers** on its last write in the execution `H` of the done
events: that write counts every arrival (`Counted.last`), at least the count the wait waits for. -/
theorem Counted.answer {l : I.Loc} [lone : I.Lone l] (hC : X.Counted l) (hp : X.RestrictsTo D H) (hH : H.Admitted) {w0 : E}
    (hw0 : X.IsInit w0) (hl0 : X.In w0 l) (hD0 : D w0) {A : Finset E} (hA : ∀ a, a ∈ A ↔ X.Arrival l a)
    (hall : ∀ a ∈ A, D a) {b : E} {t : I.Th} {r : I.Rec} {k n : Nat} {s : Strength Rd} {v : Val}
    (hbe : X.ev b = .own t r k (.acc ⟨[l], .read s (.wait (.reached n)) v⟩)) (hle : n ≤ A.card) : X.AnswersLast H b := by
  obtain ⟨⟨wl, hwl1, hwl2, hwl3⟩, hval⟩ := hC.last hp hH hw0 hl0 hD0 (A := A)
    fun a => ⟨fun h => ⟨(hA a).1 h, hall a h⟩, fun h => (hA a).2 h.1⟩
  refine ⟨.arrived A.card, rfl, ⟨wl, l, by simp [Exec.In, fp_own hbe, Ev.fp, lone.byte], hwl1, hwl2, hwl3⟩,
    fun w' l' hbl' hw'1 hw'2 hw'3 => ?_, by simp [Exec.acc?, hbe, Op.withVal, Op.answers, Cond.eval, hle]⟩
  obtain rfl : l' = l := by simpa [Exec.In, fp_own hbe, Ev.fp, lone.byte] using hbl'
  exact hval w' hw'1 hw'2 hw'3

/-- **A wait at a barrier word for its arrival's phase answers** at a stall (`Exec.HangAt`) where each thread of the
CTA has a done arrival of that phase's index, on the word's last write in the stall's execution `H`: the word's done
events keep its structure (`BarWord.done`, as a blocking event before a done event at the word waits for it), the
wait's arrival read the phase of its index (`BarWord.phase`), and the last write is past it (`BarWord.last`), the word's
one coherence-last write. -/
theorem BarWord.answer [Fintype I.Th] {R : I.Clu → Prop} (hh : X.HangAt D R) (hpo : ∀ a b e, X.po a b → X.po b e → X.po a e)
    (hp : X.RestrictsTo D H) (hH : H.Admitted) {l : I.Loc} [lone : I.Lone l] {c : I.Cta} {q n : Nat} {wt : I.Th → Nat} {ι : E → Nat}
    (hw : X.BarWord l c q n wt ι) {w1 : E} (hw1i : X.IsInit w1) (hw1l : X.In w1 l) {t : I.Th} {a b : E}
    (hb : X.WaitsAt D b) (ha : X.Arrives l q n (wt t) t a) (hbw : X.WaitsOn l (X.rv a).phase t b) (hab : X.po a b)
    (hall : ∀ t', X.cta t' = c → ∃ a', X.Arrives l q n (wt t') t' a' ∧ ι a' = ι a ∧ D a') : X.AnswersLast H b := by
  classical
  have hDi := hh.1
  have hDc := hh.before hpo
  obtain ⟨r, k, v0, hbe⟩ := hbw
  have hbl : X.In b l := by simp [Exec.In, fp_own hbe, Ev.fp, lone.byte]
  obtain ⟨t0, ht0, -⟩ := hw.acc b hbl (not_init_own hbe)
  have hH' := hw.done hp fun a x hDa _ _ hxa => hDc x a hDa hxa
  have hph : (X.rv a).phase = ι a := by
    rw [← hp.rv ⟨a, hb.2.2 a hab⟩]; exact hH'.phase hH (hp.arrives.2 ha)
  rw [hph] at hbe
  have hall' : ∀ t', H.cta t' = c → ∃ a', H.Arrives l q n (wt t') t' a' ∧ (fun x : {e // D e} => ι x.1) a' = ι a :=
    fun t' ht' => by
      rw [hp.2.2.1] at ht'
      obtain ⟨a', ha', hap, hD⟩ := hall t' ht'
      exact ⟨⟨a', hD⟩, hp.arrives.2 ha', hap⟩
  obtain ⟨AH, hAH⟩ := hH'.finset
  let x1 : {e // D e} := ⟨w1, hDi w1 hw1i⟩
  obtain ⟨wl, hwl1, hwl2, hwl3⟩ := last_write (G := H) (A := AH) (l := l) hH
    (fun x hx hl => (hH'.writes hx hl).imp_right fun ⟨t, ht⟩ => (hAH x).2 ⟨t, ht⟩)
    (fun x hx => let ⟨_, ht⟩ := (hAH x).1 hx; ⟨(BarWord.arr_ev ht).2.1, (BarWord.arr_ev ht).2.2.1⟩)
    (w0 := x1) ((hp.IsInit x1).2 hw1i) ((hp.In x1 l).2 hw1l)
  obtain ⟨sl, hsl, -⟩ := hH'.wv_bar hH hwl1 hwl2
  have hlast := hH'.last hH hall' (t0 := t0) (by rw [hp.2.2.1]; exact ht0) hwl1 hwl2 hwl3
  rw [hsl] at hlast
  refine ⟨.bar sl, rfl, ⟨wl, l, hbl, hwl1, hwl2, hwl3⟩, fun w' l' hbl' hw'1 hw'2 hw'3 => ?_, ?_⟩
  · obtain rfl : l' = l := by simpa [Exec.In, fp_own hbe, Ev.fp, lone.byte] using hbl'
    by_cases he : w' = wl
    · rw [he, hsl]
    rcases hH.wf.co_total w' wl hw'1 hwl1 ⟨l', hw'2, hwl2⟩ he with h | h
    · exact (hw'3 wl hwl1 hwl2 h).elim
    · exact (hwl3 w' hw'1 hw'2 h).elim
  · simp [Exec.acc?, hbe, Op.withVal, Op.answers, Cond.eval, Val.phase] at hlast ⊢
    omega

end RestrictsTo

/-- A waiting access with an answer on the last writes cannot be blocked at that cut. -/
theorem AnswersLast.not_blocked {D : E → Prop} {H : Exec I {e // D e}} {b : E}
    (h : X.AnswersLast H b) : ¬X.Blocked D H b := by
  rintro ⟨-, v', hret, hfail⟩
  obtain ⟨v, hvo, ⟨w, l, hbl, hw, hwl, hlast⟩, hval, hans⟩ := h
  obtain ⟨w', l', ⟨hbl', hw', hwl', hlast'⟩, rfl⟩ :=
    hret.object_source (hret.obj_of (w := w) ⟨hbl, hw, hwl, hlast⟩ (by rw [hval w l hbl hw hwl hlast]; exact hvo))
  rw [hval w' l' hbl' hw' hwl' hlast', hans] at hfail
  cases hfail

/-- **Only other launches keep a thread back where a least-ranked waiting event answers** (`no_hang_least`, with the
clusters `R` held): every event not done is so because a launch has not ended (`Exec.KeptBack`). -/
theorem HangAt.kept (rk : E → Nat) {D : E → Prop} {R : I.Clu → Prop} (hh : X.HangAt D R)
    (hans : ∀ H : Exec I {e // D e}, X.RestrictsTo D H → H.Admitted → ∀ b, X.WaitsAt D b → R (X.cluOf b) →
      (∀ b', X.WaitsAt D b' → R (X.cluOf b') → rk b ≤ rk b') → X.AnswersLast H b) :
    ∀ e, X.IsThread e → ¬D e → X.KeptBack D R e := by
  classical
  intro e he hn
  refine ((hh.2.1.2 e he).1 hn).resolve_left fun ⟨hr, b0, hb0, hbe⟩ => ?_
  have hr0 : R (X.cluOf b0) := by
    rcases hbe with rfl | ⟨t, r, r', k, k', x, y, h1, h2, -⟩
    · exact hr
    · simpa [Exec.cluOf, Exec.ctaOf, Exec.thOf, h1, h2] using hr
  obtain ⟨-, -, -, -, H, hperf, hHadm, hwait⟩ := hh
  have hex : ∃ m b, (X.WaitsAt D b ∧ R (X.cluOf b)) ∧ rk b = m := ⟨_, b0, ⟨hb0, hr0⟩, rfl⟩
  obtain ⟨b, hb, hm⟩ := Nat.find_spec hex
  exact (hans H hperf hHadm b hb.1 hb.2 fun b' hb' hr' => hm ▸ Nat.find_min' hex ⟨b', ⟨hb', hr'⟩, rfl⟩).not_blocked
    (hwait b hb.1 hb.2)

/-- **Launches do not keep each other back for good**: where a launch waits for earlier ones alone (`hlt`) and a thread
that has not ended has an event not done (`hend`), some event not done is kept back by no launch. -/
theorem HangAt.not_kept {D : E → Prop} {R : I.Clu → Prop} (hh : X.HangAt D R)
    (hlt : ∀ k, ∀ p ∈ I.host.prereqs k ++ I.host.inFlight k, p < k)
    (hend : ∀ t, ¬X.Ended D t → ∃ e, X.IsThread e ∧ X.thOf e = some t ∧ ¬D e) :
    ¬∀ e, X.IsThread e → ¬D e → X.KeptBack D R e := by
  intro hk
  -- every thread of a launch that holds its devices has ended
  have held : ∀ n t, X.launchOf t = n → R (X.clu (X.cta t)) → X.Ended D t := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro t ht hr
    by_contra hn
    obtain ⟨e, he, het, hd⟩ := hend t hn
    obtain ⟨t', het', ⟨-, w, u, ⟨tw, htw, hw⟩, hu, hwe⟩ | ⟨hr', -⟩⟩ := hk e he hd
    · obtain rfl : t = t' := Option.some.inj (het.symm.trans het')
      obtain rfl : tw = t := by
        have h1 : X.thOf w = X.thOf e := by
          rcases hwe with rfl | ⟨t, r, r', k, k', x, y, h1, h2, -⟩
          · rfl
          · simp [Exec.thOf, h1, h2]
        exact Option.some.inj (htw.symm.trans (h1.trans het))
      rcases hw with ⟨-, hp⟩ | ⟨-, hp⟩
      · exact hu ((hh.2.1.1.2 _ _ hr).1 hp)
      · refine hu (((hh.2.1.1.2 _ _ hr).2 hp).elim (fun ⟨g, hd, ⟨_, _, _, hg⟩, hc⟩ => ?_) (·.1))
        have h := hh.2.1.1.1 g ⟨_, _, _, _, hg⟩ hd
        rw [Exec.cluOf, hc] at h
        exact ih _ (ht ▸ hlt _ _ (List.mem_append_right _ hp)) u rfl h
    · obtain rfl : t = t' := Option.some.inj (het.symm.trans het')
      exact hr' hr
  have ended : ∀ n t, X.launchOf t = n → X.Ended D t := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
    intro t ht
    by_contra hn
    obtain ⟨e, he, het, hd⟩ := hend t hn
    obtain ⟨t', het', ⟨hr, -⟩ | ⟨-, ⟨u, hp, hu⟩ | ⟨u, hr, hu, -⟩⟩⟩ := hk e he hd <;>
      obtain rfl : t = t' := Option.some.inj (het.symm.trans het')
    · exact hn (held _ t rfl hr)
    · exact hu (ih _ (ht ▸ hlt _ _ (List.mem_append.2 hp)) u rfl)
    · exact hu (held _ u rfl hr)
  obtain ⟨e, he, hd⟩ := hh.2.2.2.1
  obtain ⟨t, -, ⟨-, _, u, -, hu, -⟩ | ⟨-, ⟨u, -, hu⟩ | ⟨u, -, hu, -⟩⟩⟩ := hk e he hd <;> exact hu (ended _ u rfl)

/-- **No stall at `D` where a least-ranked waiting event answers**: where at the events done `D` (`Exec.HangAt`) and in
every execution `H` of them a waiting event of least rank `rk` answers on its word's last write (`AnswersLast`), no run
stops for good at `D`, admitted or not: that event is an access, which waits only for its thread's earlier events, all
done (`Exec.WaitsAt`). The kernel's part is the waiting event of least rank: its word's
arrivals are done (a counted word's, `no_hang_at`; a ring's, `Ring.no_hang_full`), which it shows of the stall's own
`D` (`Prog.Hangs`: each thread whose events are all done has exited). -/
theorem no_hang_least [I.One] (rk : E → Nat) {D : E → Prop}
    (hans : ∀ H : Exec I {e // D e}, X.RestrictsTo D H → H.Admitted →
      ∀ b, X.WaitsAt D b → (∀ b', X.WaitsAt D b' → rk b ≤ rk b') → X.AnswersLast H b) :
    ¬X.HangAt D := fun hh =>
  let ⟨e, he, hn⟩ := hh.2.2.2.1
  KeptBack.none e (hh.kept rk (fun H hp hH b hb _ hm => hans H hp hH b hb fun b' hb' => hm b' hb' trivial) e he hn)

/-- **No stall where a least-ranked wait is ranked on what it waits for**: in an execution with a transitive program
order, at events done `D` where every waiting event of least rank waits at a counted word for no more than the
word's arrivals, or at a CTA's barrier word for a phase every thread of the CTA arrives at, a thread blocking before an
arrival the wait needs only at a wait of lower rank, no run stops for good with a thread not ended (`Exec.HangAt`),
admitted or not. Take a waiting event of least rank (`no_hang_least`): every arrival it needs is done (an arrival not
done lies after a waiting event, of lower rank), so in the stall's execution its word's last write counts them all
(`Counted.answer`) or is past its phase (`BarWord.answer`), and the wait answers on it. -/
theorem no_hang_at [I.One] [Fintype I.Th] (rk : E → Nat)
    (hpo : ∀ a b e, X.po a b → X.po b e → X.po a e) {D : E → Prop}
    (hblk : ∀ b, X.WaitsAt D b → (∀ b', X.WaitsAt D b' → rk b ≤ rk b') →
      (∃ t r k l s n v, X.Counted l ∧ (∃ w, X.IsInit w ∧ X.In w l) ∧
        X.ev b = .own t r k (.acc ⟨[l], .read s (.wait (.reached n)) v⟩) ∧
        (∃ A : Finset E, (∀ a, a ∈ A ↔ X.Arrival l a) ∧ n ≤ A.card) ∧
        ∀ a b', X.Arrival l a → X.blocks b' → X.po b' a → rk b' < rk b) ∨
      ∃ l c q n wt ι t a, X.BarWord l c q n wt ι ∧ (∃ w, X.IsInit w ∧ X.In w l) ∧ X.Arrives l q n (wt t) t a ∧
        X.WaitsOn l (X.rv a).phase t b ∧ X.po a b ∧
        (∀ t', X.cta t' = c → ∃ a', X.Arrives l q n (wt t') t' a' ∧ ι a' = ι a) ∧
        ∀ t' a' b', X.Arrives l q n (wt t') t' a' → ι a' = ι a → X.blocks b' → X.po b' a' → rk b' < rk b) :
    ¬X.HangAt D := by
  classical
  intro hh
  have hDi := hh.1
  have hDt := hh.held
  refine no_hang_least rk (fun H hperf hHadm b hb hmin => ?_) hh
  -- an arrival before which its thread blocks only at a lower rank is done
  have hdone : ∀ a, X.IsThread a → ¬X.blocks a → (∀ b', X.blocks b' → X.po b' a → rk b' < rk b) → D a := by
    intro a hta hna' hlt
    by_contra hna
    obtain ⟨b', hb', hb'a⟩ := hDt a hta hna
    rcases hb'a with rfl | hpo'
    · exact hna' hb'.2.1
    · exact absurd (hmin b' hb') (Nat.not_le.2 (hlt b' hb'.2.1 hpo'))
  rcases hblk b hb hmin with ⟨t, r, k, l, s, n, v0, hC, ⟨w1, hw1i, hw1l⟩, hbe, ⟨A, hA, hle⟩, hrk⟩ |
    ⟨l, c, q, n, wt, ι, t, a, hw, ⟨w1, hw1i, hw1l⟩, ha, hbw, hab, hall, hrk⟩
  · -- a counted word: every arrival is done, so its last write counts them all
    have hall : ∀ a, X.Arrival l a → D a := fun a ha => by
      obtain ⟨t', r', k', s', u', hae⟩ := ha
      exact hdone a ⟨_, _, _, _, hae⟩ (by simp [Exec.blocks, hae, Op.blocks, Exec.acc?])
        fun b' hb' hpo' => hrk a b' ⟨_, _, _, _, _, hae⟩ hb' hpo'
    exact hC.answer hperf hHadm hw1i hw1l (hDi w1 hw1i) hA (fun a ha => hall a ((hA a).1 ha)) hbe hle
  · -- a barrier word: every thread's arrival of the wait's phase is done
    refine BarWord.answer hh hpo hperf hHadm hw hw1i hw1l hb ha hbw hab fun t' ht' => ?_
    obtain ⟨a', ⟨ra, ka, ua, hae⟩, hap⟩ := hall t' ht'
    exact ⟨a', ⟨_, _, _, hae⟩, hap, hdone a' ⟨_, _, _, _, hae⟩ (by simp [Exec.blocks, hae, Op.blocks, Exec.acc?])
      fun b' hb' hpo' => hrk t' a' b' ⟨_, _, _, hae⟩ hap hb' hpo'⟩

end Exec

end Lachesis
