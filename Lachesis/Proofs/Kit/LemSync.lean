import Proofs.Kit.Facts
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-! # Protocol lemmas (a check §3, I3), over `Model.lean`'s relations

`LemSync.lean` restated over the one event type. Two patterns the toy proofs use, each general in
the threads, the locations and the events:

* **mbarrier phase hand-off** (`handoff_sync`, `handoff`): a releasing write (an `mbarrier.arrive`'s) observed by an
  acquiring `mbarrier.try_wait`/`test_wait` loop that returns (its blocking read of condition `.parity`, `Step.lean`'s
  `waitLoop`; S:29935–29947, S:7265–7280) synchronizes with it, so the
  arriving thread's accesses before the arrive are causally before the waiting thread's accesses after the wait, given
  the observation.
* **`bar.sync` publication** (`bar_sync`, `bar_publish`): on a CTA barrier's one-location word whose non-initial
  writes are the arrivals `A`, weighing the count at most, every arrival joins the first phase (`Exec.bar_phase`,
  `Facts.lean`) and a wait for it that answers has every arrival in its history (`Exec.bar_obs`), so each releasing
  arrival synchronizes with the acquiring wait (S:7273–7274, S:26712–26716), and every access before any arrival is
  causally before every access after the wait.

Both end in `sync_cause`: synchronization carries program order on both sides into causality. Only the generic proxy
is covered here (`Admitted.base_cause`); a pattern crossing proxies needs a proxy fence on its path (`ProxyPreserved.cross`).

How statements read on the model. a check named an event's operation (`G.op e`) and its source (`(G.info e).src`); the model
names an event by its shape (`G.ev e = .own t r k (.acc ⟨fp, a⟩)`), which also decides that it is not an initial write, so
`¬G.IsInit` premises on such events follow from the shape. `(G.info e).sem.rel`/`.acq` are the model's
`G.rel e`/`G.acq e`; `G.op s ≠ .fenceInit` is `¬G.IsRestrictedFence s`. wait `.mbWait p` is a blocking
read with condition `.parity odd`; its `.barWait n` a CTA barrier's wait, a blocking read with condition `.past p` for the
phase `p` its thread's arrival joined. The handoff lemmas need
of the arrive only what synchronization reads of it (a non-initial releasing write), so they are stated with those
premises rather than `G.op a = .mbArrive tx`, which implies them. A barrier's arrival is stated by its event (a
read-modify-write of the word alone adding its weight at the count, `Upd.bar`), which `G.op a = .rendezvousArrive`
became when the barrier's word took its phases; unlike a check, `bar_sync` assumes each arrival touches the
word.

All ten of theorems are restated; none is left out. The proofs also use
`not_restrictedFence_of_writes`, `MorallyStrong.symm`, `mb_step` (one update's step on a first-phase state) and `arrival` (a concrete `mbarrier.arrive` meets the
arrival premise of the first-phase family). -/

namespace Lachesis.LemSync

open Lachesis Lachesis.Exec

set_option linter.unusedSectionVars false

variable {I : Ids} {E : Type} {G : Exec I E} {a b q s x y : E}

/-- Synchronization carries program order on both sides into causality. -/
theorem sync_cause (h : G.Admitted) (hx : G.CausalPo x s) (hs : G.Sync s q) (hf : ¬G.IsRestrictedFence s)
    (hg : ¬G.IsRestrictedFence q) (hy : G.CausalPo q y) (px : G.proxy x = .generic) (py : G.proxy y = .generic)
    (ad : G.address x = G.address y := by simp) : G.Cause x y :=
  h.base_cause ((CausalPo.base hx).trans ((Sync.base hs hf hg).trans (CausalPo.base hy))) px py ad

/-- A write is no restricted fence. -/
theorem not_restrictedFence_of_writes (hw : G.Writes a) : ¬G.IsRestrictedFence a := by
  rintro ⟨t, r, k, c, e⟩; simp [Exec.Writes, Exec.acc?, e] at hw

/-- A read is no restricted fence. -/
theorem not_restrictedFence_of_reads (hr : G.Reads a) : ¬G.IsRestrictedFence a := by
  rintro ⟨t, r, k, c, e⟩; simp [Exec.Reads, Exec.acc?, e] at hr

/-! ## mbarrier phase hand-off -/

/-- A releasing arrive observed by an acquiring wait synchronizes with it. -/
theorem handoff_sync {t : I.Th} {r : I.Rec} {k : Nat} {fp : List I.Loc} {sq : Strength Rd}
    {odd : Bool} {v : Val} (hwa : G.Writes a) (hrel : G.rel a = true)
    (hq : G.ev q = .own t r k (.acc ⟨fp, .read sq (.wait (.parity odd)) v⟩)) (hacq : G.acq q = true)
    (hobs : G.Obs a q) (hs : G.MorallyStrong a q) : G.Sync a q := by
  refine Sync.of_obs hobs hrel
    (heads_own hq (by simp [Op.readOp]) fun _ => rfl) hacq hs ?_
  rintro rfl; simp [Exec.Writes, Exec.acc?, hq, Op.writes] at hwa

/-- **The mbarrier hand-off.** An access program-ordered before a releasing arrive is causally before an access
program-ordered after an acquiring wait that observes the arrive. -/
theorem handoff (h : G.Admitted) {t : I.Th} {r : I.Rec} {k : Nat} {fp : List I.Loc} {sq : Strength Rd}
    {odd : Bool} {v : Val} (hwa : G.Writes a) (hrel : G.rel a = true)
    (hq : G.ev q = .own t r k (.acc ⟨fp, .read sq (.wait (.parity odd)) v⟩)) (hacq : G.acq q = true)
    (hobs : G.Obs a q) (hs : G.MorallyStrong a q) (hx : G.CausalPo x a) (hy : G.CausalPo q y) (px : G.proxy x = .generic)
    (py : G.proxy y = .generic) (ad : G.address x = G.address y := by simp) : G.Cause x y :=
  sync_cause h hx (handoff_sync hwa hrel hq hacq hobs hs) (not_restrictedFence_of_writes hwa) (not_restrictedFence_acc hq)
    hy px py ad

/-- What an `mbarrier.init` is: a write, no read, writing a fresh object of its count. -/
theorem mb_init {i0 : E} {t : I.Th} {r : I.Rec} {k : Nat} {fp : List I.Loc} {c : MbCount}
    (hi0 : G.ev i0 = .own t r k (.acc ⟨fp, .fresh c⟩)) : G.Writes i0 ∧ ¬G.Reads i0 ∧ G.wv i0 = .mbar (.fresh c.1) := by
  simp [Exec.Writes, Exec.acc?, Exec.Reads, Exec.wv, hi0, Op.writes, Op.reads]

/-! ### The phase a wait observes

Which updates a returning wait observes is the phase's count. For the first phase (parity 0) of an mbarrier object, the
footprint of its `mbarrier.init` `i0` of count `c` (S:28760–28775), whose non-initial writes are `i0` and updates `A` of
its footprint, each `a` of `da a` arrivals and `dt a` transactions (an `mbarrier.arrive` of count 1: 1 and 0; with
`.expect_tx` of `tx`: 1 and `tx`; a copy's complete-tx of `k` bytes, S:28996–29003: 0 and `-k`), in any order, with `i0`
causally before every read of the object: each read of the object returns every byte from one write (`mb_src`, by
single-copy atomicity), an update reads the state the updates coherence-before it leave, having observed each
(`mb_count`), and where no proper subset of `A` completes the phase (`hlast`) and every subset is legal (`hok`, the
arrivals pending, the tx-count in range and passing zero from above nowhere), a wait returning on parity 0 observes every update (`mb_obs_all`). Later
phases are not covered.

An update is stated by what it is to these lemmas, as `Facts.lean` states a CTA barrier's arrival (`bar_phase`): a
non-initial read-modify-write of the object's footprint that writes its step on what it read (`Upd.mbStep (da a) (dt a)`,
which is `Upd.eval` of `mbarrier.arrive` and of `cp.async.mbarrier.arrive.noinc`).
`(G.info a).src = none` has no counterpart here: a thread's access has no source. -/

section Mb

variable [DecidableEq E] {A : Finset E} {i0 : E} {t0 : I.Th} {r0 : I.Rec} {k0 : Nat} {fp0 : List I.Loc}
  {c : MbCount} {da : E → Nat} {dt : E → Int}

/-- An `mbarrier.arrive` of count 1 and no transactions on the object's footprint is an arrival of the lemmas below. -/
theorem arrival {a : E} {t : I.Th} {r : I.Rec} {k : Nat} {fp : List I.Loc} {sa : Strength (Rd × Wr)}
    {bk : Option (Use .thread)} {v : Val} (ha : G.ev a = .own t r k (.acc ⟨fp, .rmw sa (.mb 1 0) bk v⟩))
    (hl : G.SameFp a i0) :
    G.Reads a ∧ G.Writes a ∧ ¬G.IsInit a ∧ G.SameFp a i0 ∧ G.wv a = (Upd.mbStep 1 0 (G.rv a)).getD (G.rv a) := by
  refine ⟨by simp [Exec.Reads, Exec.acc?, ha, Op.reads], by simp [Exec.Writes, Exec.acc?, ha, Op.writes],
    not_init_own ha, hl, ?_⟩
  simp [Exec.wv, Exec.rv, ha, Op.rv?, Upd.eval, Exec.acc?]

/-- **A read of an mbarrier object returns it whole**: a non-initial read of the object's footprint, not
`ld.global.nc`, returns every byte from `i0`, or every byte from one update (single-copy atomicity, D-C1). -/
theorem mb_src (h : G.Admitted) (hw : ∀ w, G.Writes w → G.Overlap w i0 → G.IsInit w ∨ w = i0 ∨ w ∈ A)
    (hi0 : G.ev i0 = .own t0 r0 k0 (.acc ⟨fp0, .fresh c⟩))
    (hci : ∀ b, G.Reads b → G.SameFp b i0 → ¬G.IsInit b → G.Cause i0 b)
    (harr : ∀ a ∈ A, G.Reads a ∧ G.Writes a ∧ ¬G.IsInit a ∧ G.SameFp a i0)
    (hs : ∀ a ∈ A, ∀ b, G.Reads b → G.SameFp b i0 → ¬G.IsInit b → G.MorallyStrong a b)
    {b : E} (hrd : G.Reads b) (hbl : G.SameFp b i0) (hbi : ¬G.IsInit b) :
    (∀ l, G.In b l → G.rf i0 l b) ∨ ∃ w ∈ A, ∃ l, G.rf w l b ∧ ∀ l', G.In b l' → G.rf w l' b := by
  classical
  obtain ⟨hi0w, hi0r, -⟩ := mb_init hi0
  have hi0i := not_init_own hi0
  have hsrc : ∀ w l, G.rf w l b → w = i0 ∨ w ∈ A := fun w l hrf => by
    obtain ⟨hww, -, hwl, hbl'⟩ := h.wf.rf_wf w l b hrf
    have hb0 : i0 ≠ b := by rintro rfl; exact hi0r hrd
    rcases hw w hww ⟨l, hwl, (hbl l).1 hbl'⟩ with hwi | e | e
    · exact (h.no_read_init hrf hwi hi0w ((hbl l).1 hbl') hi0i hb0 (hci b hrd hbl hbi)).elim
    · exact .inl e
    · exact .inr e
  by_cases hall : ∀ l, G.In b l → G.rf i0 l b
  · exact .inl hall
  · push Not at hall
    obtain ⟨l, hl, hnrf⟩ := hall
    obtain ⟨w, hrf⟩ := h.wf.rf_total b l hrd hl
    rcases hsrc w l hrf with rfl | hwA
    · exact (hnrf hrf).elim
    · obtain ⟨hwr, hww, hwi, hwl⟩ := harr w hwA
      have hat : ∀ w' ∈ A, G.AtomicWith b w' := fun w' hw' =>
        .inl (hs w' hw' b hrd hbl hbi).symm
      have hwlI : G.In w l := (hwl l).2 ((hbl l).1 hl)
      refine .inr ⟨w, hwA, l, hrf, fun l' hl' => ?_⟩
      obtain ⟨w', hrf'⟩ := h.wf.rf_total b l' hrd hl'
      suffices hww' : w' = w from hww' ▸ hrf'
      by_contra hne
      rcases hsrc w' l' hrf' with e | hw'A
      · subst w'
        exact h.atomic hrf' (hat w hwA) (.inr ⟨l,hrf⟩)
          (h.co_of_cause hi0w hww ⟨l, (hbl l).1 hl, hwlI⟩ hne (hci w hwr hwl hwi))
      · have hw'l : G.In w' l := ((harr w' hw'A).2.2.2 l).2 ((hbl l).1 hl)
        rcases h.wf.co_total w w' hww (harr w' hw'A).2.1 ⟨l, hwlI, hw'l⟩ (Ne.symm hne) with hco | hco
        · exact h.atomic hrf (hat w' hw'A) (.inr ⟨l',hrf'⟩) hco
        · exact h.atomic hrf' (hat w hwA) (.inr ⟨l,hrf⟩) hco

/-- **No update passes zero from above** (`Upd.mbStep`, D-TXP): where the updates `insert w S` sum to at least zero or
each is at most zero, `S` leaves the tx-count at most zero or `w` keeps it at least zero. -/
theorem no_cross {S : Finset E} {w : E} {dt : E → Int} (hwS : w ∉ S)
    (h : 0 ≤ (insert w S).sum dt ∨ ∀ x ∈ insert w S, dt x ≤ 0) : S.sum dt ≤ 0 ∨ 0 ≤ S.sum dt + dt w := by
  rw [Finset.sum_insert hwS] at h
  rcases h with h | h
  · exact .inr (by linarith)
  · exact .inl (Finset.sum_nonpos fun x hx => h x (Finset.mem_insert_of_mem hx))

/-- **One update of the first phase**: on the state the updates `S` leave, update `w` leaves `insert w S`'s, or
completes the phase, `insert w S` then every update. -/
theorem mb_step (hok : ∀ S ⊆ A, S.sum da ≤ c.1 ∧ MbState.txOk (S.sum dt) = true ∧ (0 ≤ S.sum dt ∨ ∀ x ∈ S, dt x ≤ 0))
    (hlast : ∀ S ⊆ A, S.sum da = c.1 → S.sum dt = 0 → S = A) {S : Finset E} {w : E} (hS : S ⊆ A) (hw : w ∈ A)
    (hwS : w ∉ S) :
    (Upd.mbStep (da w) (dt w) (.mbar ⟨c.1, 0, c.1 - S.sum da, S.sum dt⟩)).getD (.mbar ⟨c.1, 0, c.1 - S.sum da, S.sum dt⟩)
      = .mbar ⟨c.1, 0, c.1 - (insert w S).sum da, (insert w S).sum dt⟩ ∨
    (insert w S = A ∧ (Upd.mbStep (da w) (dt w) (.mbar ⟨c.1, 0, c.1 - S.sum da, S.sum dt⟩)).getD
      (.mbar ⟨c.1, 0, c.1 - S.sum da, S.sum dt⟩) = .mbar ⟨c.1, 1, c.1, 0⟩) := by
  have hT := Finset.insert_subset hw hS
  obtain ⟨h1, h2, h3⟩ := hok _ hT
  have hlast' := hlast _ hT
  have e1 : (insert w S).sum da = da w + S.sum da := Finset.sum_insert hwS
  have e2 : (insert w S).sum dt = dt w + S.sum dt := Finset.sum_insert hwS
  rw [e1] at h1 hlast'
  rw [e2] at h2 hlast'
  rw [e1, e2]
  have hle : da w ≤ c.1 - S.sum da := by omega
  have hdw : MbState.txOk (dt w) = true := by simpa using (hok {w} (Finset.singleton_subset_iff.2 hw)).2.1
  have htx : MbState.txOk (S.sum dt + dt w) = true := by rwa [add_comm]
  have hx := (no_cross hwS h3).imp_right (Or.inl (b := da w < c.1 - S.sum da))
  simp only [Upd.mbStep, hle, hdw, htx, hx, and_self, ite_true, Option.getD_some, MbState.step]
  by_cases hz : c.1 - S.sum da - da w = 0 ∧ S.sum dt + dt w = 0
  · right
    refine ⟨hlast' (by omega) (by omega), ?_⟩
    simp [hz.1, hz.2]
  · left
    simp only [beq_iff_eq, Bool.and_eq_true, hz, ite_false, Val.mbar.injEq, MbState.mk.injEq, true_and]
    constructor
    · omega
    · ring

/-- **The first phase counts its updates**: an update `a` that reads an mbarrier state reads the state some set `S` of
other updates leaves, each of them coherence-before `a` and observed by it (`S` need not be all the updates
coherence-before `a`; `mb_obs_all` needs no more). -/
theorem mb_count (h : G.Admitted) (hw : ∀ w, G.Writes w → G.Overlap w i0 → G.IsInit w ∨ w = i0 ∨ w ∈ A)
    (hi0 : G.ev i0 = .own t0 r0 k0 (.acc ⟨fp0, .fresh c⟩))
    (hci : ∀ b, G.Reads b → G.SameFp b i0 → ¬G.IsInit b → G.Cause i0 b)
    (harr : ∀ a ∈ A, G.Reads a ∧ G.Writes a ∧ ¬G.IsInit a ∧ G.SameFp a i0 ∧
      G.wv a = (Upd.mbStep (da a) (dt a) (G.rv a)).getD (G.rv a))
    (hs : ∀ a ∈ A, ∀ b, G.Reads b → G.SameFp b i0 → ¬G.IsInit b → G.MorallyStrong a b)
    (hok : ∀ S ⊆ A, S.sum da ≤ c.1 ∧ MbState.txOk (S.sum dt) = true ∧ (0 ≤ S.sum dt ∨ ∀ x ∈ S, dt x ≤ 0))
    (hlast : ∀ S ⊆ A, S.sum da = c.1 → S.sum dt = 0 → S = A) :
    ∀ a ∈ A, ∀ s, G.rv a = .mbar s → ∃ S ⊆ A, a ∉ S ∧ s = ⟨c.1, 0, c.1 - S.sum da, S.sum dt⟩ ∧
      ∀ b ∈ S, Relation.TransGen G.Hop b a ∧ G.co b a := by
  classical
  have harr' : ∀ a ∈ A, G.Reads a ∧ G.Writes a ∧ ¬G.IsInit a ∧ G.SameFp a i0 := fun a ha =>
    let ⟨h1, h2, h3, h4, _⟩ := harr a ha; ⟨h1, h2, h3, h4⟩
  suffices H : ∀ m, ∀ a ∈ A, (A.filter (G.co · a)).card = m → ∀ s, G.rv a = .mbar s →
      ∃ S ⊆ A, a ∉ S ∧ s = ⟨c.1, 0, c.1 - S.sum da, S.sum dt⟩ ∧ ∀ b ∈ S, Relation.TransGen G.Hop b a ∧ G.co b a from
    fun a ha => H _ a ha rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro a ha hm s hs'
  obtain ⟨hrd, hwa, hai, hal, -⟩ := harr a ha
  rcases mb_src h hw hi0 hci harr' hs hrd hal hai with hall | ⟨w, hwA, l, hrf, hall⟩
  · have hrv : G.rv a = G.wv i0 := h.rv_obj hrd hall (by rw [hs']; rfl)
    rw [hs', (mb_init hi0).2.2] at hrv; cases hrv
    exact ⟨∅, Finset.empty_subset _, Finset.notMem_empty _, by simp [MbState.fresh], by simp⟩
  · have hal' : G.In a l := (h.wf.rf_wf w l a hrf).2.2.2
    obtain ⟨-, -, hwi, hwl, hwv⟩ := harr w hwA
    have hrv : G.rv a = G.wv w := h.rv_obj hrd hall (by rw [hs']; rfl)
    rw [hs'] at hrv
    have hwa' : w ≠ a := by rintro rfl; exact h.rf_self hrf hai
    have hco : G.co w a := (h.rmw_source hrf hwa).1
    have hinA : ∀ x ∈ A, G.In x l := fun x hx => ((harr x hx).2.2.2.1 l).2 ((hal l).1 hal')
    cases hrw : G.rv w with
    | mbar s'' =>
      have hlt : (A.filter (G.co · w)).card < m := by
        rw [← hm]
        refine Finset.card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
        · simp only [Finset.mem_filter] at hx ⊢
          exact ⟨hx.1, h.wf.co_trans _ _ _ hx.2 hco ⟨l, hinA x hx.1, hal'⟩⟩
        · exact h.wf.co_irrefl w (Finset.mem_filter.1 (hsub (Finset.mem_filter.2 ⟨hwA, hco⟩))).2
      obtain ⟨S, hS, hwS, rfl, hobs⟩ := ih _ hlt w hwA rfl s'' hrw
      have haS : a ∉ insert w S := by
        intro hm'
        rcases Finset.mem_insert.1 hm' with e | e
        · exact hwa' e.symm
        · exact h.co_cycle (hobs a e).2 hco
      refine ⟨insert w S, Finset.insert_subset hwA hS, haS, ?_, fun x hx => ?_⟩
      · rw [hwv, hrw] at hrv
        rcases mb_step hok hlast hS hwA hwS with e | ⟨hA, -⟩
        · rw [e] at hrv; exact Val.mbar.inj hrv
        · exact absurd (hA ▸ ha) haS
      · have hop' : G.Hop w a := ⟨⟨⟨l, hrf⟩, hall⟩, hs w hwA a hrd hal hai⟩
        rcases Finset.mem_insert.1 hx with rfl | hxS
        · exact ⟨.single hop', hco⟩
        · exact ⟨.tail (hobs x hxS).1 hop',
            h.wf.co_trans _ _ _ (hobs x hxS).2 hco ⟨l, hinA x (hS hxS), hal'⟩⟩
    | num _ | leftover | arrived _ | bar _ | tmem _ | wg _ _ | unheld => rw [hwv, hrw] at hrv; simp [Upd.mbStep] at hrv

/-- **A first-phase wait observes every update**: a wait of parity 0 that returns observes each (`mb_count`: it read
the update completing the phase, which observed the rest). -/
theorem mb_obs_all (h : G.Admitted) (hw : ∀ w, G.Writes w → G.Overlap w i0 → G.IsInit w ∨ w = i0 ∨ w ∈ A)
    (hi0 : G.ev i0 = .own t0 r0 k0 (.acc ⟨fp0, .fresh c⟩))
    (hci : ∀ b, G.Reads b → G.SameFp b i0 → ¬G.IsInit b → G.Cause i0 b)
    (harr : ∀ a ∈ A, G.Reads a ∧ G.Writes a ∧ ¬G.IsInit a ∧ G.SameFp a i0 ∧
      G.wv a = (Upd.mbStep (da a) (dt a) (G.rv a)).getD (G.rv a))
    (hs : ∀ a ∈ A, ∀ b, G.Reads b → G.SameFp b i0 → ¬G.IsInit b → G.MorallyStrong a b)
    (hok : ∀ S ⊆ A, S.sum da ≤ c.1 ∧ MbState.txOk (S.sum dt) = true ∧ (0 ≤ S.sum dt ∨ ∀ x ∈ S, dt x ≤ 0))
    (hlast : ∀ S ⊆ A, S.sum da = c.1 → S.sum dt = 0 → S = A)
    {q : E} {t : I.Th} {r : I.Rec} {k : Nat} {fp : List I.Loc} {sq : Strength Rd} {v : Val}
    (hq : G.ev q = .own t r k (.acc ⟨fp, .read sq (.wait (.parity false)) v⟩)) (hql : G.SameFp q i0) :
    ∀ a ∈ A, G.Obs a q := by
  classical
  intro a ha
  have harr' : ∀ a ∈ A, G.Reads a ∧ G.Writes a ∧ ¬G.IsInit a ∧ G.SameFp a i0 := fun a ha =>
    let ⟨h1, h2, h3, h4, _⟩ := harr a ha; ⟨h1, h2, h3, h4⟩
  have hrd : G.Reads q := by simp [Exec.Reads, Exec.acc?, hq, Op.reads]
  have hqi := not_init_own hq
  have hans := h.blocks_answers hq (by simp [Op.blocks])
  have hrv0 : G.rv q = v := by simp [Exec.rv, hq, Op.rv?, Exec.acc?]
  simp only [Exec.acc?, hq, Option.map_some, Option.getD_some, Op.answers, beq_iff_eq, Op.mapR] at hans
  have hob : (G.rv q).obj = true := by
    rw [hrv0]; cases v <;> simp_all [Cond.eval, Val.obj]
  rcases mb_src h hw hi0 hci harr' hs hrd hql hqi with hall | ⟨w, hwA, l, hrf, hall⟩
  · have hrv : G.rv q = G.wv i0 := h.rv_obj hrd hall hob
    rw [hrv0, (mb_init hi0).2.2] at hrv
    rw [hrv] at hans
    simp [Cond.eval, MbState.fresh] at hans
  · obtain ⟨-, -, hwi, hwl, hwv⟩ := harr w hwA
    have hrv : G.rv q = G.wv w := h.rv_obj hrd hall hob
    rw [hrv0] at hrv
    rw [hrv, hwv] at hans
    cases hrw : G.rv w with
    | mbar s'' =>
      obtain ⟨S, hS, hwS, rfl, hobs⟩ := mb_count h hw hi0 hci harr hs hok hlast w hwA s'' hrw
      rw [hrw] at hans
      rcases mb_step hok hlast hS hwA hwS with e | ⟨hA, -⟩
      · rw [e] at hans; simp [Cond.eval] at hans
      · have hhop : G.Hop w q := ⟨⟨⟨l, hrf⟩, hall⟩, hs w hwA q hrd hql hqi⟩
        rw [← hA] at ha
        rcases Finset.mem_insert.1 ha with rfl | haS
        · exact .inl (.single hhop)
        · exact .inl (.tail (hobs a haS).1 hhop)
    | num _ | leftover | arrived _ | bar _ | tmem _ | wg _ _ | unheld => rw [hrw] at hans; simp [Upd.mbStep, Cond.eval] at hans

/-- **The mbarrier hand-off, from the object's writes** (S:29956–29960). An access program-ordered before any releasing
arrival of the first phase is causally before an access program-ordered after an acquiring wait of parity 0 that
returns. -/
theorem mb_handoff (h : G.Admitted) (hw : ∀ w, G.Writes w → G.Overlap w i0 → G.IsInit w ∨ w = i0 ∨ w ∈ A)
    (hi0 : G.ev i0 = .own t0 r0 k0 (.acc ⟨fp0, .fresh c⟩))
    (hci : ∀ b, G.Reads b → G.SameFp b i0 → ¬G.IsInit b → G.Cause i0 b)
    (harr : ∀ a ∈ A, G.Reads a ∧ G.Writes a ∧ ¬G.IsInit a ∧ G.SameFp a i0 ∧
      G.wv a = (Upd.mbStep 1 0 (G.rv a)).getD (G.rv a))
    (hs : ∀ a ∈ A, ∀ b, G.Reads b → G.SameFp b i0 → ¬G.IsInit b → G.MorallyStrong a b) (hc : A.card ≤ c.1)
    (hrel : ∀ a ∈ A, G.rel a = true) {t : I.Th} {r : I.Rec} {k : Nat} {fp : List I.Loc} {sq : Strength Rd}
    {v : Val} (hq : G.ev q = .own t r k (.acc ⟨fp, .read sq (.wait (.parity false)) v⟩)) (hql : G.SameFp q i0)
    (hacq : G.acq q = true) (ha : a ∈ A) (hx : G.CausalPo x a) (hy : G.CausalPo q y) (px : G.proxy x = .generic)
    (py : G.proxy y = .generic) (ad : G.address x = G.address y := by simp) : G.Cause x y :=
  handoff h (harr a ha).2.1 (hrel a ha) hq hacq
    (mb_obs_all (da := fun _ => 1) (dt := fun _ => 0) h hw hi0 hci harr hs
      (fun S hS => ⟨by simpa using (Finset.card_le_card hS).trans hc, by simp [MbState.txOk], .inl (by simp)⟩)
      (fun S hS h1 _ => Finset.eq_of_subset_of_card_le hS (by simp at h1; omega)) hq hql a ha)
    (hs a ha q (by simp [Exec.Reads, Exec.acc?, hq, Op.reads]) hql (not_init_own hq)) hx hy px py ad

end Mb

/-! ## `bar.sync` publication -/

section Bar

variable [DecidableEq E] {l : I.Loc} {A : Finset E}

/-- A releasing arrival at a CTA barrier synchronizes with an acquiring wait, of its CTA, for the phase an arrival `a'`
joined: on `bar_phase`'s word (`Facts.lean`), where the arrivals weigh the count at most, every arrival joins the first
phase, a wait for it that answers has every arrival in its history (`Exec.bar_obs`), and the two, of one CTA, are
morally strong whatever the arrival's scope (`Step.barEvs`, S:7273–7274, S:26712–26716; D-OBJ). -/
theorem bar_sync [I.Lone l] (h : G.Admitted) (hone : ∀ e l', G.In e l → G.In e l' → l' = l)
    (hw : ∀ w, G.Writes w → G.In w l → G.IsInit w ∨ w ∈ A) {q n : Nat} {wt : E → Nat}
    (harr : ∀ a ∈ A, ∃ t r k s u, G.ev a = .own t r k (.acc ⟨[l], .rmw s (.bar (q, none) 0 n (wt a)) none u⟩))
    (hinit : ∀ w, G.IsInit w → G.In w l → G.wv w = .bar ⟨[], 0, (0, none), 0⟩)
    (hsum : ∑ b ∈ A, wt b ≤ n) (hpos : ∀ a ∈ A, 0 < wt a) {a' : E} {t : I.Th} {r : I.Rec} {k : Nat} {v : Val}
    (hb : G.ev b = .own t r k (.acc ⟨[l], .read (.strong .acquire .cta) (.wait (.past (G.rv a').phase)) v⟩))
    (ha' : a' ∈ A) (hcta : G.ctaOf a = G.ctaOf b) (ha : a ∈ A) (hrel : G.rel a = true) : G.Sync a b := by
  have hb0 := hb
  rw [bar_phase h hone hw harr hinit hsum hpos a' ha'] at hb0
  obtain ⟨t', r', k', s', u', he⟩ := harr a ha
  have hrd : G.Reads b := by simp [Exec.Reads, Exec.acc?, hb, Op.reads]
  obtain ⟨o, sc, rfl⟩ : ∃ o sc, s' = .strong (o, .release) sc := by
    rcases s' with _ | ⟨⟨o, _ | _⟩, sc⟩ <;> simp [Exec.rel, he, Op.rel, Exec.acc?] at hrel ⊢
  have hms : G.MorallyStrong a b :=
    MorallyStrong.of_cta he hb hcta rfl rfl
  refine Sync.of_obs (.inr ⟨bar_obs h hone hw harr hinit hsum hpos hb0 a ha, hms⟩) hrel
    (heads_own hb (by simp [Op.readOp]) (by simp [Op.query]))
    (by simp [Exec.acq, hb, Op.acq, Exec.acc?]) hms ?_
  rintro rfl; rw [he] at hb; cases hb

/-- **`bar.sync` publication.** An access program-ordered before a releasing arrival of the first phase is causally
before every access program-ordered after an acquiring wait for that phase. -/
theorem bar_publish [I.Lone l] (h : G.Admitted) (hone : ∀ e l', G.In e l → G.In e l' → l' = l)
    (hw : ∀ w, G.Writes w → G.In w l → G.IsInit w ∨ w ∈ A) {q n : Nat} {wt : E → Nat}
    (harr : ∀ a ∈ A, ∃ t r k s u, G.ev a = .own t r k (.acc ⟨[l], .rmw s (.bar (q, none) 0 n (wt a)) none u⟩))
    (hinit : ∀ w, G.IsInit w → G.In w l → G.wv w = .bar ⟨[], 0, (0, none), 0⟩)
    (hsum : ∑ b ∈ A, wt b ≤ n) (hpos : ∀ a ∈ A, 0 < wt a) {a' : E} {t : I.Th} {r : I.Rec} {k : Nat} {v : Val}
    (hb : G.ev b = .own t r k (.acc ⟨[l], .read (.strong .acquire .cta) (.wait (.past (G.rv a').phase)) v⟩))
    (ha' : a' ∈ A) (hcta : G.ctaOf a = G.ctaOf b) (ha : a ∈ A) (hrel : G.rel a = true) (hx : G.CausalPo x a)
    (hy : G.CausalPo b y) (px : G.proxy x = .generic) (py : G.proxy y = .generic)
    (ad : G.address x = G.address y := by simp) : G.Cause x y := by
  obtain ⟨t', r', k', s', u', he⟩ := harr a ha
  exact sync_cause h hx (bar_sync h hone hw harr hinit hsum hpos hb ha' hcta ha hrel) (not_restrictedFence_acc he)
    (not_restrictedFence_acc hb) hy px py ad

end Bar

#print axioms sync_cause
#print axioms not_restrictedFence_of_writes
#print axioms handoff_sync
#print axioms handoff
#print axioms mb_init
#print axioms MorallyStrong.symm
#print axioms mb_step
#print axioms arrival
#print axioms mb_src
#print axioms mb_count
#print axioms mb_obs_all
#print axioms mb_handoff
#print axioms bar_sync
#print axioms bar_publish

end Lachesis.LemSync
