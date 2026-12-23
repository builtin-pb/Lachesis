import Proofs.Kit.Kit
import Proofs.Kit.LemSync
import Mathlib.Data.Finset.Max

/-!
# Kernel proofs: threads that synchronize

k1, k2 and k4 never wait; most production kernels studied do. A proof of a kernel whose threads synchronize needs one
thing the kit lacked: an order between two threads, read off a rendezvous or an mbarrier the model states as a word.

**How the model states it, and how tx-verify and TensorLean do.** tx-verify keeps each CTA barrier's history in the
execution (generations of arrivals, `CtaBarHistoryOk`) and puts its edge into causality by definition: `CtaBarSync e f`
holds when `e` precedes an arrival of a generation and `f` follows a `bar.sync` of the same one, so "the barrier
completed" is a field of the execution and "the load sees the store" is coherence over that edge. TensorLean runs a CTA
step that blocks until every warp arrived, and its proofs extract each `bar.sync 0` site's round number from the
program's structure (`BarSyncLoopDrf`) to tag accesses with rounds, each round boundary a happens-before edge. Lachesis
has neither a history nor a round tag: a warp's rendezvous is a word its participants' arrivals count (`Step.syncEvs`)
and its wait a blocking read answering once the count reaches them (`Cond.reached`, `WaitsSatisfied`); a CTA barrier's word
holds its phase and its arrivals' weights (`Step.barEvs`, `BarState`), and its wait is a blocking read answering once
the phase its arrival joined completed (`Cond.past`). The edge is the model's: a releasing arrival synchronizes with an
acquiring wait that has it in its word's history (`Exec.Sync`, `Exec.bar_obs`), so program order on both sides carries
into causality (`LemSync.bar_publish`). "The barrier completed", which a proof needs where a returned wait must say every thread
arrived, is a value the wait read: the arrivals coherence-before it weigh the count (`Exec.bar_state`; at every phase,
`Exec.BarWord.arrived`, `Round.lean`).

**The general lemmas** (each for any program and execution, none naming a kernel):
* `Exec.bar_count` (`Facts.lean`): on a one-location word whose writes are its initial no-arrival value and threads'
  arrivals adding one (`Upd.rendezvousArrive`, of any strength), an arrival holds one more than the arrivals coherence-before
  it, the word read as a counted footprint (`Exec.CountedFp.count`, through which a CTA barrier's word, `Exec.bar_state`,
  and a counter, `Counter.lean`, are read too). One lemma for a cluster barrier round's word and the warp instance word
  of `bar.sync`, `bar.warp.sync` and every warp collective. An mbarrier counts with another update (`Upd.mbStep`) over
  an eight-byte object whose first write is its `mbarrier.init`, not an initial value, so `LemSync.mb_count` is its own
  instance of the same induction.
* `Exec.Counted` (`Round.lean`), a warp word's events stated once: every read of it returns a count
  (`Counted.rv_arrived`, its arrivals a finite set, over `bar_count`: no access of it is undefined). With `arrivals` (a participant's arrival, at
  most one each, as a finite set) and `all_arrived`, every participant arrived, in a prefix of the runs too: what "no
  fault at any point of a run" needs, since a stopped thread's store is caused before another's load only when its
  arrival is in the execution. On a hang's execution of the events done (`Exec.HangAt`, `Exec.RestrictsTo.own`), the word
  has a coherence-last write (`Exec.last_write`) and every such write holds the count of its done arrivals
  (`Counted.last`), so a wait whose word's arrivals are all done answers there (`Counted.answer`): the step of "every
  fair run ends".
* `Exec.bar_state` (`Facts.lean`; `bar_phase` its corollary): on a CTA barrier's word whose arrivals weigh at most its
  count, each arrival reads the first phase holding the weights of the arrivals coherence-before it. A word across
  phases, what its reads return, what a returned wait says and where its last write is, are `Exec.BarWord`'s
  (`Round.lean`); `Exec.last_write`: a location's last write.
* `Exec.bar_obs`, `Exec.CountedFp.chain`: a wait for the first phase that returned has every arrival in its word's
  history, an arrival every arrival coherence-before it. `LemSync.bar_publish`: an access before a releasing arrival of the first
  phase is caused before every access after an acquiring wait for it.
* `Valid.fault` and `Prog.Met.all`: a meeting's failed checks leave a state with no step, which an annotation may hold
  (the kit's `KAnn` cannot); under `Met` a meeting at a word where every offer has one line and one argument reads an
  instance of them alone, so it never fails there.
* For the facts on memory: `Param.rv_of_inits` (a read of bytes only their initial write wrote returns them) and
  coherence over the published edge (a read caused after a store covering its bytes reads none of their initial
  values).
* Realizability: an execution of runs from a rank that respects program order and what waits for what, its waits
  ranked after the arrivals they count: `Real.X` at any rank, admitted where the rank puts the initial values first,
  tells overlapping events apart, follows program order and a CTA barrier's synchronization and every blocking read
  answers (`Real.admitted`); a waiting
  kernel ranks its threads' records aligned at the rendezvous (`Finish.rank`, the round order).

**What the author of a kernel writes**: the text and its decode (one `native_decide`); the records and one invariant
per line (`Annot`, with a measure: the bound), the rendezvous line holding its failed meeting; then, per fact, which
records hold the arrivals of each word the proof reads, and which accesses each published edge joins. The five facts
are separate theorems; none composes them. A kernel whose runs are not phased (`Phased.lean`) states its records' shape
once (`EvShape`, `Shape.lean`), what each event of a run is following from it; joins its fault arms by
`Exec.not_faulty` (`Facts.lean`; `Race` and `ReadsLeftover` from a table of orders, `Faults.lean`); and refutes a stall by
`Exec.no_hang_least` (`Round.lean`) with its own rank (below).

**Progress.** A kernel proves its program does not hang (`¬Prog.Hangs`, over runs stopped anywhere) by ruling out
each stall (`Exec.HangAt`) of every execution of such runs, admitted or not: pick a waiting event of least rank; each
thread whose events are all done has exited, so made all its arrivals, and each other waits at no lower rank, so made
the arrivals before its wait; so every arrival the event's word needs is done, and `Exec.Counted.last` (a counted word's,
`Exec.Counted.answer`) or `Exec.BarWord.last` (a CTA barrier's, `Exec.BarWord.answer`, `Round.lean`) make it answer
(`Exec.no_hang_least`: through `Round.no_hang_at` and `Phased.not_hangs`, the CTA-barrier hand-off's and t04's `ends`;
the mbarrier hand-off's `MbHandoff.hang_free`, the copy hand-off's `CopyHandoff.hang_free` and the ring's
`RingKernel.not_hangs`, each with its own rank). Not over admitted
executions alone: a stall's runs have none (its waits never answer, `WaitsSatisfied`), so that form holds of the stalling twin
too.
-/

namespace Lachesis

open Lachesis.Exec

set_option linter.unusedSectionVars false

/-! ## A thread -/

section Thread

variable {R L : Type} [DecidableEq R]

/-- **A thread whose meeting failed has no step** (`step`'s first check): its state, the failed meeting's, is where its
runs stop. -/
theorem Valid.fault {env : Env R L} {s s' : TState R} {r : StepOut L} (h : Valid env s r s') : s.fault = false := by
  unfold Valid at h
  split at h
  · obtain ⟨c, hc⟩ := h
    cases hf : s.fault
    · rfl
    · simp [step, hf] at hc
  · exact h.elim

end Thread

/-! ## Meetings -/

section Met

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L] [Inhabited Cta]
  [Inhabited Clu] [Inhabited L] {P : Prog Th Cta Clu L R} {runs : Th → List (StepOut L)}

/-- **A meeting reads its word's offers**: under `Met`, where every meeting at the word `l` offers what `p` accepts,
the instance any of them reads holds such offers alone (so `MeetOk`'s and `ArgOk`'s checks hold there when every
meeting at `l` offers one line and one argument). -/
theorem Prog.Met.all (hm : P.Met runs) {t : Th} {i k j : Nat} {l : L} {x : Offer} {ins : Offers}
    (h : ownAt runs t i k j = some (.meet l x ins)) {p : Offer → Bool}
    (hc : ∀ t' i' k' j' o y, ownAt runs t' i' k' j' = some (.meet l o y) → p o = true) :
    ins.all p = true := by
  simp only [Offers.all, List.all_eq_true]
  intro q _
  cases hq : ins q with
  | none => rfl
  | some o =>
    obtain ⟨t', i', k', j', y, h', -⟩ := (hm t i k j l x ins h q o).1 hq
    simp [hc _ _ _ _ _ _ h']

end Met

/-! ## A location's last write; an execution of some events -/

namespace Exec

variable {I : Ids} [I.One] {E : Type} {G : Exec I E} [DecidableEq E] {l : I.Loc} {A : Finset E}

/-- **A location's last write**: where its writes are its initial value and the finite set `A`, some write of it is
coherence-last. -/
theorem last_write (h : G.Admitted) (hw : ∀ w, G.Writes w → G.In w l → G.IsInit w ∨ w ∈ A)
    (hA : ∀ a ∈ A, G.Writes a ∧ G.In a l) {w0 : E} (hw0 : G.IsInit w0) (hl0 : G.In w0 l) :
    ∃ w, G.Writes w ∧ G.In w l ∧ ∀ w', G.Writes w' → G.In w' l → ¬G.co w w' := by
  classical
  have hwi0 : G.Writes w0 := by obtain ⟨l', v', h0⟩ := hw0; simp [Exec.Writes, Exec.acc?, h0]
  -- an initial value is coherence-before every other write of the location
  have hfirst : ∀ w x, G.IsInit w → G.Writes w → G.Writes x → G.In w l → G.In x l → w ≠ x → G.co w x :=
    fun w x hi hw' hx hl hl' hne => h.wf.co_init w x hi hx ⟨l, hl, hl'⟩ hne
  by_cases hne : A.Nonempty
  · obtain ⟨a, ha, hmax⟩ := A.exists_max_image (fun a => (A.filter (G.co · a)).card) hne
    obtain ⟨hwa, hla⟩ := hA a ha
    refine ⟨a, hwa, hla, fun w' hw' hl' hco => ?_⟩
    rcases hw w' hw' hl' with hi' | ha'
    · exact h.co_cycle hco (hfirst w' a hi' hw' hwa hl' hla (fun e => by subst e; exact h.wf.co_irrefl _ hco))
    · have hsub : A.filter (G.co · a) ⊂ A.filter (G.co · w') := by
        refine ⟨fun x hx => ?_, fun hsup => ?_⟩
        · obtain ⟨hxA, hxa⟩ := Finset.mem_filter.1 hx
          exact Finset.mem_filter.2 ⟨hxA, h.wf.co_trans x a w' hxa hco ⟨l, (hA x hxA).2, hl'⟩⟩
        · exact h.wf.co_irrefl a (Finset.mem_filter.1 (hsup (Finset.mem_filter.2 ⟨ha, hco⟩))).2
      have := Finset.card_lt_card hsub
      have := hmax w' ha'
      omega
  · refine ⟨w0, hwi0, hl0, fun w' hw' hl' hco => ?_⟩
    rcases hw w' hw' hl' with hi' | ha'
    · exact h.co_cycle hco (hfirst w' w0 hi' hw' hwi0 hl' hl0 (fun e => by subst e; exact h.wf.co_irrefl _ hco))
    · exact hne ⟨w', ha'⟩

/-- An execution of some events (`Exec.RestrictsTo`) has the same thread events. -/
theorem RestrictsTo.own {D : E → Prop} {H : Exec I {e // D e}} (hp : G.RestrictsTo D H) {x : {e // D e}} {t : I.Th}
    {r : I.Rec} {k : Nat} {y : Ev I.Loc} (h : G.ev x.1 = .own t r k y) : H.ev x = .own t r k y := by
  have := hp.1 x
  rw [h] at this
  cases hH : H.ev x with
  | init l v => simp [hH, Event.mapE] at this
  | own t' r' k' y' =>
    simp only [hH, Event.mapE, Event.own.injEq] at this
    obtain ⟨rfl, rfl, rfl, rfl⟩ := this; rfl
  | unit i b => simp [hH, Event.mapE] at this

/-- An execution of some events (`Exec.RestrictsTo`) has the same initial values. -/
theorem RestrictsTo.init {D : E → Prop} {H : Exec I {e // D e}} (hp : G.RestrictsTo D H) {x : {e // D e}} {l : I.Loc}
    {v : Val} (h : G.ev x.1 = .init l v) : H.ev x = .init l v := by
  have := hp.1 x
  rw [h] at this
  cases hH : H.ev x with
  | init l' v' =>
    simp only [hH, Event.mapE, Event.init.injEq] at this
    obtain ⟨rfl, rfl⟩ := this; rfl
  | own t' r' k' y' => simp [hH, Event.mapE] at this
  | unit i b => simp [hH, Event.mapE] at this

end Exec

/-! ## A barrier's word -/

/-- An arrival weighs something: a warp's first lane at most 32 less its present lanes, every other one. -/
theorem weight_pos {R L : Type} (env : Env R L) : 0 < weight env := by
  unfold weight
  split
  · have : env.peers ≤ 32 := by
      unfold Env.peers; exact (List.length_filter_le _ _).trans (by simp)
    omega
  · omega

open Classical in
/-- **A word's arrivals, one per participant**, as a finite set: where each participant `t` has at most one arrival
(`P t`), the arrivals are a set of at most as many events as the participants that arrived. -/
theorem arrivals {E Th : Type} [Fintype Th] (P : Th → E → Prop) (huniq : ∀ t e e', P t e → P t e' → e = e') :
    ∃ A : Finset E, (∀ a, a ∈ A ↔ ∃ t, P t a) ∧ A.card ≤ (Finset.univ.filter fun t => ∃ e, P t e).card := by
  let S : Finset Th := Finset.univ.filter fun t => ∃ e, P t e
  have hS : ∀ t ∈ S, ∃ e, P t e := fun t ht => (Finset.mem_filter.1 ht).2
  let f : S → E := fun t => Classical.choose (hS t.1 t.2)
  refine ⟨S.attach.image f, fun a => ⟨?_, ?_⟩, Finset.card_image_le.trans (by simp [S])⟩
  · intro ha
    obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 ha
    exact ⟨t.1, Classical.choose_spec (hS t.1 t.2)⟩
  · rintro ⟨t, ht⟩
    have htS : t ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, a, ht⟩
    exact Finset.mem_image.2 ⟨⟨t, htS⟩, Finset.mem_attach _ _, huniq t _ _ (Classical.choose_spec (hS t htS)) ht⟩

open Classical in
/-- **Every participant arrived** where the arrivals number at least the participants (`arrivals`' set). -/
theorem all_arrived {Th : Type} [Fintype Th] {P : Th → Prop} {n : Nat}
    (hn : Fintype.card Th ≤ n) (hc : n ≤ (Finset.univ.filter P).card) (t : Th) : P t := by
  have hu := Finset.eq_univ_of_card _ (le_antisymm (Finset.card_le_univ _) (hn.trans hc))
  have : t ∈ Finset.univ.filter P := by rw [hu]; exact Finset.mem_univ t
  exact (Finset.mem_filter.1 this).2

#print axioms Valid.fault
#print axioms Prog.Met.all
#print axioms arrivals
#print axioms all_arrived
#print axioms Exec.last_write

end Lachesis
