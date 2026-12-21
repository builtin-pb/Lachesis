import Proofs.Kit.Sync
import Mathlib.Data.Finset.Prod
import Mathlib.Algebra.BigOperators.Group.Finset.Defs

/-!
# Kernel proofs: an mbarrier past its first phase, and the ring

`LemSync.mb_count` counts an mbarrier's first phase only. The ring (`Proofs/Small/RingKernel/`), the
pattern under warp-specialized kernels, reuses two mbarriers per slot every round: producers wait on `empty`,
fill the slot and arrive on `full`; consumers wait on `full`, read and arrive on `empty`; a wait names its phase by
one parity bit. Each lemma below is stated for any mbarrier, any program and any admitted execution.

**The word after any number of arrivals.** The model's state counts phases without bound (`MbState.phase`), and an
arrival steps it (`Upd.mbStep 1 0`). On the footprint of one `mbarrier.init` of count `c` whose other writes are
arrivals (`MbWord`: `mb_count`'s premises without its bound `A.card ≤ c`), an arrival with `n` arrivals
coherence-before it (its `rank`) reads `MbState.after c n`, phase `n / c` with `c - n % c` pending, and observes each
of the `n` (`mb_rank`, by Atomicity: an arrival reads the one immediately before it). So the step is always defined
(`c - n % c ≥ 1`): an initialized word never faults, however many rounds. Any other read of the word reads
`after c N` for some count `N`, observes every arrival ranked below `N`, and counts every arrival causally before it
(`mb_read`).

**What a parity wait says.** A wait for parity `p` that returned read `after c N` with `(N / c) % 2 ≠ p`: some phase
of parity `p` is complete, but parity cannot tell phase `m - 1` from `m + 1`, or `m` from `m - 2`. The premise that
removes the confusion is a floor: if the wait's `N` is known to be at least `c·(m - 1)`, a wait for "phase `m - 1`
complete" (parity `(m + 1) % 2`) read at least `c·m` (`wait_floor`). The floor comes from the thread's own previous
wait on the same object: an acquiring wait that read `N'` observes the arrivals ranked below `N'`, which therefore
lie causally before every later event of the thread, so a later read of the word counts them (`read_mono`). By
induction on a thread's uses, its wait of use `u` reads at least `c·(u + d)`, where `d` is how many phases the wait
of use 0 needs (`Role.floor`: `d = 0` for the producer's `empty` wait, `d = 1` for the consumer's `full` wait). No
ceiling on what a wait reads is needed: a later round's data is excluded by causality, not by the phase.

**How the ring supplies the rest, without circularity.** An arrival of use `u` must land in phase `u`:
`c·u ≤ rank < c·(u + 1)` (`Ring.phase`). The lower half is pigeonhole and one causal cycle. If a producer's arrival
of use `i` had rank below `cF·i`, its own `empty` wait of use `i` observed at least `cE·i` arrivals; at most
`cE·(i - 1)` consumer arrivals have uses below `i - 1`, so it observed a consumer arrival of use `u ≥ i - 1`, made
after that consumer's `full` wait of use `u`, whose floor `cF·(u + 1) ≥ cF·i` exceeds the producer arrival's rank: the
consumer observed it. Release–acquire on both hops closes `arrival → wait → arrival → wait → arrival` in base
causality, which `BaseAcyclic` forbids. The consumer side is the same with the offsets swapped (`phase_lo`, one lemma for
both). The upper half is counting: arrivals ranked below `c·(u + 1)` all have uses at most `u` by the lower half,
and only `c·(u + 1)` such arrivals exist (`phase_hi`). Nothing is assumed about one round to prove the next: the
floors need only each thread's own earlier waits, and the cycle needs only the floors.

**The order lemmas.** A producer's accesses before its arrival of use `u` are base-causally before a consumer's
accesses after its wait of use `u` (`Ring.fill`), and a consumer's before its arrival of use `u` before the producer's
after its wait of use `u + 1` (`Ring.free`); between thread events base causality is causality
(`Admitted.base_cause`). Round `r` is use `r / 2` of slot `r % 2`'s ring. A slot's read of round `r` therefore returns
the producer's store of round `r`, the earlier store being coherence-before it and the later causally after the read
(`read_between`).

**What "no fault" needs of the words.** The model faults an arrival that opens a phase no wait saw (`Exec.UnwaitedPhase`,
D58), so the ceiling matters there: each wait reads exactly its phase (`Ring.exact`; reading two phases ahead would
mean it observed the other role's arrivals of the next use, one of which needed this thread's next arrival: a cycle),
and so every arrival past the first phase has a wait of the same phase before it (`Ring.seen`): no `UnwaitedPhase` fault where
the ring's arrivals are the execution's only mbarrier updates (`Ring.no_window`). Every thread's arrival
for each phase a count covers exists (`phase_all`), which the ceiling and the window need, and an initialized word's
steps and waits are always defined (`after_succ`, `mb_read`). Read from one wait: a wait of use `u` follows every
arrival of every use up to `u` on the other word (`Ring.arrived_full`, `Ring.arrived_empty`), the arrival a kernel's
proof names to order a slot's store before a load of its round (`Ring.fill`) or after a load of an earlier one
(`Ring.free`).

**No hang.** In a hang's execution of the events done (`Exec.HangAt`) a word's coherence-last write holds the state
after all its arrivals (`MbWord.last`). Take a blocked wait of least rank: every arrival of the uses before it is done
(an arrival not done lies after a wait of lower rank), and no arrival of a later use is (it would need this wait's
thread's next arrival, `Ring.arrived_full`, `Ring.arrived_empty`, `Role.down`), so its word counts exactly `c·(u + d)`
(`Ring.no_hang_full`, `Ring.no_hang_empty`) and its parity answers the wait (`parity_after`).

**What the broken copies break.** Each drops a premise above. A parity wait on a fresh word answers exactly when it
waits for the odd phase, the one before phase 0 (`parity_fresh`): the ring's producers pass their first `empty` wait
at once, as they must; `.neg-phase`'s consumers, waiting for parity 1 on a fresh `full`, pass theirs with no arrival
(the offset `d = 1` of `Role.floor` fails), so a load of the slot is unordered with its store; `.neg-deadlock`'s
producers wait for parity 0 on a fresh `empty`, a phase only consumers complete, after `full` waits that need the
producers: with both offsets 1, no wait of either role returns in an admitted execution (`no_wait`), so the runs
hang. `.neg-init` drops the `bar.sync` by which the `init` causes every read of its word
(`MbObj.first`): a read of the word in another thread that the `init` does not cause races with it (`init_race`).
No copy's bad execution is built here.

**tx-verify and TensorLean at the same points.** Both keep an unbounded phase, as the model does. TensorLean's proofs
run on an abstract object with a ghost round number per event (`SyncPlan.num`); the floor is a premise of the plan
(`WellNumbered.parity`: an earlier wait of the same thread numbered at least `n - 1`), the ceiling another
(`NoLapping`), both proved per kernel, and the link to the semantics is an assumed structure (`SyncBridge`).
tx-verify counts a poller's successful polls as its ghost round, bounds the phase by them, and in its ring proof
excludes two unobserved phases by a budget from the acyclicity of its dependency order, by well-founded induction
along that order (`MbarRingRound`). Here the round of an event is its use index, a premise read off the program, the
floor is proved from coherence on the thread's own waits, and acyclicity is used once, in one cycle, with no
induction along causality.

**Transactions, by rounds** (`TxWord`). With `expect_tx` and byte counts the state is no function of the arrival
count (a phase ends when both the pending arrivals and the tx-count reach zero), so the word is counted by rounds: each
step `a` (an `mbarrier.arrive.expect_tx` of 1 arrival and `tx` transactions, a copy's complete-tx of 0 and `-k`, any
`Upd.mbStep (da a) (dt a)`) belongs to round `rd a`, a premise read off the program as a use is; each round's steps,
in any order, keep every partial sum legal and complete the phase only all together (`LemSync.mb_count`'s `hok` and
`hlast`), every round below a step's completes, and the rounds follow one another in coherence. Then a step of round
`u` reads phase `u` with its round's steps coherence-before it counted (`earlier`) and observes every step before it
(`TxWord.state`: its immediate coherence predecessor, by Atomicity, left that state, the round below's last completing
it, and no round is skipped); a read that read a phase past `u` observed every step of round `u` (`TxWord.obs`), so a
wait for parity `u % 2` that returned past its floor `u` did (`TxWord.wait_obs`; the floor as for `wait_floor`), and an
access before a releasing step of round `u` is base-causally before what follows such an acquiring wait
(`TxWord.handoff`). A copy's accesses reach that wait through their completion instead: `wait_obs` and `MbObj.strong`
give `bulk_publishes` its observation and moral strength.

**Not covered.** The rounds' coherence order from a kernel's waits (a round's steps after a wait that observed the
round below complete, so coherence-after its steps), which `Ring` derives for arrivals alone by pigeonhole and one
causal cycle: no ring of `TxWord`s is built. Proved of a phase a bulk copy completes: the copy's accesses are caused
before every generic access after a wait that observed its completion (`bulk_publishes`). Also not covered: a kernel's
events by shape, which instantiate `Ring` for each slot, and the ranking of its waits.
-/

namespace Lachesis

open Lachesis.Exec

set_option linter.unusedSectionVars false

/-! ## The word after any number of arrivals -/

/-- The state of an mbarrier of count `c` after `n` arrivals and no transactions: phase `n / c`, `c - n % c`
pending. -/
def MbState.after (c n : Nat) : MbState := ⟨c, n / c, c - n % c, 0⟩

theorem MbState.after_zero (c : Nat) : MbState.after c 0 = MbState.fresh c := by
  simp [MbState.after, MbState.fresh]

/-- **An arrival steps the count**: on `after c n`, one arrival (always defined: `c - n % c ≥ 1`) leaves
`after c (n + 1)`. -/
theorem MbState.after_succ {c : Nat} (hc : 0 < c) (n : Nat) :
    Upd.mbStep 1 0 (.mbar (MbState.after c n)) = some (.mbar (MbState.after c (n + 1))) := by
  have hlt : n % c < c := Nat.mod_lt n hc
  have hdm := Nat.div_add_mod n c
  have hpend : 1 ≤ c - n % c := by omega
  simp only [Upd.mbStep, MbState.after, hpend, MbState.txOk, true_and, add_zero, Int.natAbs_zero]
  simp only [MbState.step]
  by_cases he : n % c + 1 = c
  · have hn : n + 1 = c * (n / c + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      generalize c * (n / c) = q at hdm ⊢
      generalize n % c = m at hdm he ⊢
      omega
    have h0 : c - n % c - 1 = 0 := by omega
    rw [hn, Nat.mul_div_cancel_left _ hc, Nat.mul_mod_right]
    simp [h0]
  · have hlt' : n % c + 1 < c := by omega
    have hn : n + 1 = (n % c + 1) + c * (n / c) := by
      generalize c * (n / c) = q at hdm ⊢
      generalize n % c = m at hdm hlt' ⊢
      omega
    have h0 : c - n % c - 1 ≠ 0 := by omega
    rw [hn, Nat.add_mul_div_left _ _ hc, Nat.div_eq_of_lt hlt', Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt']
    simp [h0]
    omega

namespace Exec

variable {I : Ids} {E : Type} {G : Exec I E} [DecidableEq E]

open Classical in
/-- An arrival's rank among the arrivals `A`: how many of them coherence orders before it. -/
noncomputable def rank (G : Exec I E) (A : Finset E) (a : E) : Nat := (A.filter (G.co · a)).card

/-- An observation followed by a hop is an observation: a chain of hops grows by the hop; a word's history grows by
it too (a hop's two events are morally strong, so atomic with each other), given its ends are morally strong. -/
theorem Obs.hop {a b c : E} (h1 : G.Obs a b) (h2 : G.Hop b c) (hs : G.MorallyStrong a c) : G.Obs a c := by
  rcases h1 with h1 | ⟨h1, -⟩
  · exact .inl (h1.tail h2)
  · exact .inr ⟨h1.tail ⟨h2.1, .inl h2.2⟩, hs⟩

/-- **An mbarrier object from its `init`**: the footprint, not empty, of `mbarrier.init` `i0` of count `c`
(S:28760–28775), whose writes are memory's initial ones, `i0` and the steps `A`; `i0` causally before every read of
it (what `fence.mbarrier_init` and a barrier after it give); every step morally strong with every read of it (D-C1
grants a step that is not, such as another CTA's `.cta` arrival, its count and its place in the word's order, but no
synchronization). What `MbWord` and `TxWord` share. -/
structure MbObj (G : Exec I E) (A : Finset E) (i0 : E) (c : MbCount) : Prop where
  writes : ∀ w, G.Writes w → G.Overlap w i0 → G.IsInit w ∨ w = i0 ∨ w ∈ A
  init : ∃ t r k fp, G.ev i0 = .own t r k (.acc ⟨fp, .fresh c⟩)
  byte : ∃ l, G.In i0 l
  first : ∀ b, G.Reads b → G.SameFp b i0 → ¬G.IsInit b → G.Cause i0 b
  strong : ∀ a ∈ A, ∀ b, G.Reads b → G.SameFp b i0 → ¬G.IsInit b → G.MorallyStrong a b

/-- **An mbarrier word counted from its `init`**: an `MbObj` each of whose steps is a non-initial read-modify-write of
the footprint making one arrival and no transaction on what it read (`Upd.mbStep 1 0`: `mbarrier.arrive` of count 1,
an arrive-on). `LemSync.mb_count`'s premises, less its bound `A.card ≤ c`. -/
structure MbWord (G : Exec I E) (A : Finset E) (i0 : E) (c : MbCount) : Prop extends MbObj G A i0 c where
  arr : ∀ a ∈ A, G.Reads a ∧ G.Writes a ∧ ¬G.IsInit a ∧ G.SameFp a i0 ∧
    G.wv a = (Upd.mbStep 1 0 (G.rv a)).getD (G.rv a)

/-- A read that returns every byte of its footprint, not empty, from one write of an object's state returns that
state. -/
theorem Admitted.rv_src (h : G.Admitted) {r w : E} {l : I.Loc} (hr : G.Reads r)
    (hall : ∀ l, G.In r l → G.rf w l r) (hl : G.In r l) (ho : (G.wv w).obj = true) : G.rv r = G.wv w := by
  exact h.rv_obj hr hall ((h.wf.rv_wf r hr).obj_of (hall l hl) ho)

namespace MbWord

variable {A : Finset E} {i0 : E} {c : MbCount}

theorem not_reads_init (hm : MbWord G A i0 c) : ¬G.Reads i0 := by
  obtain ⟨t, r, k, fp, hi⟩ := hm.init
  exact (LemSync.mb_init hi).2.1

theorem init_not_init (hm : MbWord G A i0 c) : ¬G.IsInit i0 := by
  obtain ⟨t, r, k, fp, hi⟩ := hm.init
  exact not_init_own hi

theorem wv_init (hm : MbWord G A i0 c) : G.wv i0 = .mbar (MbState.after c.1 0) := by
  obtain ⟨t, r, k, fp, hi⟩ := hm.init
  rw [(LemSync.mb_init hi).2.2, MbState.after_zero]

/-- Every arrival touches every byte of the object. -/
theorem inA (hm : MbWord G A i0 c) {l : I.Loc} (hl : G.In i0 l) : ∀ x ∈ A, G.In x l :=
  fun x hx => ((hm.arr x hx).2.2.2.1 l).2 hl

/-- `i0` precedes every arrival in coherence. -/
theorem init_co (h : G.Admitted) (hm : MbWord G A i0 c) {b : E} (hb : b ∈ A) : G.co i0 b := by
  obtain ⟨l, hl⟩ := hm.byte
  obtain ⟨hrd, hwb, hbi, hbl, -⟩ := hm.arr b hb
  have hne : i0 ≠ b := by rintro rfl; exact hm.not_reads_init hrd
  obtain ⟨t, r, k, fp, hi⟩ := hm.init
  exact h.co_of_cause (LemSync.mb_init hi).1 hwb ⟨l, hl, hm.inA hl b hb⟩ hne (hm.first b hrd hbl hbi)

/-- An arrival coherence-before another ranks below it. -/
theorem rank_lt (h : G.Admitted) (hm : MbWord G A i0 c) {a b : E} (ha : a ∈ A) (hb : b ∈ A) (hco : G.co a b) :
    G.rank A a < G.rank A b := by
  classical
  obtain ⟨l, hl⟩ := hm.byte
  unfold Exec.rank
  refine Finset.card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
  · simp only [Finset.mem_filter] at hx ⊢
    exact ⟨hx.1, h.wf.co_trans _ _ _ hx.2 hco ⟨l, hm.inA hl x hx.1, hm.inA hl b hb⟩⟩
  · exact h.wf.co_irrefl a (Finset.mem_filter.1 (hsub (Finset.mem_filter.2 ⟨ha, hco⟩))).2

/-- Two arrivals of equal rank are one. -/
theorem rank_inj (h : G.Admitted) (hm : MbWord G A i0 c) {a b : E} (ha : a ∈ A) (hb : b ∈ A)
    (he : G.rank A a = G.rank A b) : a = b := by
  by_contra hne
  obtain ⟨l, hl⟩ := hm.byte
  rcases h.wf.co_total a b (hm.arr a ha).2.1 (hm.arr b hb).2.1 ⟨l, hm.inA hl a ha, hm.inA hl b hb⟩ hne with
    hco | hco
  · exact absurd he (Nat.ne_of_lt (hm.rank_lt h ha hb hco))
  · exact absurd he.symm (Nat.ne_of_lt (hm.rank_lt h hb ha hco))

/-- An arrival ranks below the number of arrivals. -/
theorem rank_lt_card {a : E} (ha : a ∈ A) (h : G.Admitted) : G.rank A a < A.card := by
  classical
  unfold Exec.rank
  refine Finset.card_lt_card ⟨Finset.filter_subset _ _, fun hsub => ?_⟩
  exact h.wf.co_irrefl a (Finset.mem_filter.1 (hsub ha)).2

end MbWord

variable {A : Finset E} {i0 : E} {c : MbCount}

/-- **An arrival reads the state its earlier arrivals leave.** On a counted word, an arrival of rank `n` reads
`after c n` and observes every arrival coherence-before it; past the first, it read the arrival ranked `n - 1`
(Atomicity: nothing lies between). -/
theorem rank_state (h : G.Admitted) (hm : MbWord G A i0 c) :
    ∀ a ∈ A, G.rv a = .mbar (MbState.after c.1 (G.rank A a)) ∧ (∀ b ∈ A, G.co b a → G.Obs b a) ∧
      (G.rank A a = 0 ∨ ∃ w ∈ A, G.rank A w + 1 = G.rank A a) := by
  classical
  obtain ⟨t0, r0, k0, fp0, hi0⟩ := hm.init
  obtain ⟨l0, hl0⟩ := hm.byte
  suffices H : ∀ m, ∀ a ∈ A, G.rank A a = m → G.rv a = .mbar (MbState.after c.1 m) ∧
      (∀ b ∈ A, G.co b a → G.Obs b a) ∧ (m = 0 ∨ ∃ w ∈ A, G.rank A w + 1 = m) by
    intro a ha
    exact H _ a ha rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro a ha hm'
  obtain ⟨hrd, hwa, hai, hal, -⟩ := hm.arr a ha
  have hla : G.In a l0 := (hal l0).2 hl0
  rcases LemSync.mb_src h hm.writes hi0 hm.first (fun a ha => (hm.arr a ha).imp_right fun h => h.imp_right fun h => h.imp_right And.left) hm.strong hrd hal hai (not_nc_writes hwa) with
    hall | ⟨w, hwA, l, hrf, hall⟩
  · obtain ⟨-, hat⟩ := h.rmw_source (hall l0 hla) hwa
    have hnone : ∀ b ∈ A, ¬G.co b a := by
      intro b hb hba
      exact hat b (hm.strong b hb a hrd hal hai).atomic
        ⟨hm.init_co h hb, hba⟩
    have h0 : G.rank A a = 0 := by
      unfold Exec.rank
      exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun b hb => hnone b hb)
    rw [← hm', h0]
    refine ⟨?_, fun b hb hba => (hnone b hb hba).elim, .inl rfl⟩
    rw [h.rv_src hrd hall hla (by rw [hm.wv_init]; rfl), hm.wv_init]
  · have hal' : G.In a l := (h.wf.rf_wf w l a hrf).2.2.2
    have hinA := hm.inA ((hal l).1 hal')
    obtain ⟨hco, hat⟩ := h.rmw_source hrf hwa
    have hbelow : ∀ b ∈ A, G.co b a → b ≠ w → G.co b w := by
      intro b hb hba hbw
      rcases h.wf.co_total b w (hm.arr b hb).2.1 (hm.arr w hwA).2.1 ⟨l, hinA b hb, hinA w hwA⟩ hbw with h1 | h1
      · exact h1
      · exact absurd ⟨h1, hba⟩ (hat b (hm.strong b hb a hrd hal hai).atomic)
    have hlt : G.rank A w < m := hm' ▸ hm.rank_lt h hwA ha hco
    obtain ⟨hrw, hobw, -⟩ := ih _ hlt w hwA rfl
    have hwv' : G.wv w = .mbar (MbState.after c.1 (G.rank A w + 1)) := by
      rw [(hm.arr w hwA).2.2.2.2, hrw, MbState.after_succ c.2.1]; rfl
    have hrv : G.rv a = G.wv w := h.rv_src hrd hall hal' (by rw [hwv']; rfl)
    have hins : G.rank A a = G.rank A w + 1 := by
      unfold Exec.rank
      have hset : A.filter (G.co · a) = insert w (A.filter (G.co · w)) := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hb, hba⟩
          by_cases hbw : b = w
          · exact .inl hbw
          · exact .inr ⟨hb, hbelow b hb hba hbw⟩
        · rintro (rfl | ⟨hb, hbw⟩)
          · exact ⟨hwA, hco⟩
          · exact ⟨hb, h.wf.co_trans _ _ _ hbw hco ⟨l, hinA b hb, hal'⟩⟩
      rw [hset, Finset.card_insert_of_notMem]
      exact fun hm'' => h.wf.co_irrefl w (Finset.mem_filter.1 hm'').2
    refine ⟨by rw [hrv, hwv', ← hins, hm'], fun b hb hba => ?_, .inr ⟨w, hwA, by rw [← hins, hm']⟩⟩
    have hop : G.Hop w a := ⟨⟨l, hrf⟩, hm.strong w hwA a hrd hal hai⟩
    by_cases hbw : b = w
    · subst hbw; exact .inl (.single hop)
    · exact (hobw b hb (hbelow b hb hba hbw)).hop hop (hm.strong b hb a hrd hal hai)

/-- Every rank up to an arrival's is some arrival's. -/
theorem rank_down (h : G.Admitted) (hm : MbWord G A i0 c) :
    ∀ a ∈ A, ∀ j ≤ G.rank A a, ∃ b ∈ A, G.rank A b = j := by
  suffices H : ∀ n, ∀ a ∈ A, G.rank A a = n → ∀ j ≤ n, ∃ b ∈ A, G.rank A b = j by
    intro a ha
    exact H _ a ha rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a ha hn j hj
  rcases Nat.eq_or_lt_of_le hj with rfl | hlt
  · exact ⟨a, ha, hn⟩
  · rcases (rank_state h hm a ha).2.2 with h0 | ⟨w, hwA, hw⟩
    · omega
    · exact ih (G.rank A w) (by omega) w hwA rfl j (by omega)

/-- **A read of the word reads a count.** A read of the object's footprint (no `ld.global.nc`) reads `after c N`,
where `N` is `0` (it read `i0`) or one more than the rank of the arrival it read; it observes every arrival ranked below
`N`, and every arrival causally before it ranks below `N`. -/
theorem mb_read (h : G.Admitted) (hm : MbWord G A i0 c) {q : E} (hrd : G.Reads q) (hql : G.SameFp q i0)
    (hqi : ¬G.IsInit q) (hqn : ¬G.IsNc q) :
    ∃ N, G.rv q = .mbar (MbState.after c.1 N) ∧ (N = 0 ∨ ∃ w ∈ A, G.rank A w + 1 = N) ∧
      (∀ b ∈ A, G.rank A b < N → G.Obs b q) ∧ (∀ b ∈ A, G.Cause b q → b ≠ q → G.rank A b < N) := by
  classical
  obtain ⟨t0, r0, k0, fp0, hi0⟩ := hm.init
  obtain ⟨l0, hl0⟩ := hm.byte
  have hlq : G.In q l0 := (hql l0).2 hl0
  rcases LemSync.mb_src h hm.writes hi0 hm.first (fun a ha => (hm.arr a ha).imp_right fun h => h.imp_right fun h => h.imp_right And.left) hm.strong hrd hql hqi hqn with
    hall | ⟨w, hwA, l, hrf, hall⟩
  · refine ⟨0, ?_, .inl rfl, fun b _ hb => absurd hb (Nat.not_lt_zero _), fun b hb hc hbq => ?_⟩
    · rw [h.rv_src hrd hall hlq (by rw [hm.wv_init]; rfl), hm.wv_init]
    · exfalso
      have hb0 : b ≠ i0 := by rintro rfl; exact hm.not_reads_init (hm.arr b hb).1
      exact h.co_cycle (h.co_of_cause_rf (hall l0 hlq) hqn (hm.arr b hb).2.1 (hm.inA hl0 b hb) hb0 hbq hc)
        (hm.init_co h hb)
  · have hlq' : G.In q l := (h.wf.rf_wf w l q hrf).2.2.2
    have hinA := hm.inA ((hql l).1 hlq')
    obtain ⟨hrw, hobw, -⟩ := rank_state h hm w hwA
    have hwv' : G.wv w = .mbar (MbState.after c.1 (G.rank A w + 1)) := by
      rw [(hm.arr w hwA).2.2.2.2, hrw, MbState.after_succ c.2.1]; rfl
    have hop : G.Hop w q := ⟨⟨l, hrf⟩, hm.strong w hwA q hrd hql hqi⟩
    refine ⟨G.rank A w + 1, by rw [h.rv_src hrd hall hlq' (by rw [hwv']; rfl), hwv'], .inr ⟨w, hwA, rfl⟩,
      fun b hb hlt => ?_, fun b hb hc hbq => ?_⟩
    · by_cases hbw : b = w
      · subst hbw; exact .inl (.single hop)
      · rcases h.wf.co_total b w (hm.arr b hb).2.1 (hm.arr w hwA).2.1 ⟨l, hinA b hb, hinA w hwA⟩ hbw with
          hco | hco
        · exact (hobw b hb hco).hop hop (hm.strong b hb q hrd hql hqi)
        · exact absurd (hm.rank_lt h hwA hb hco) (by omega)
    · by_cases hbw : b = w
      · subst hbw; omega
      · have hco := h.co_of_cause_rf hrf hqn (hm.arr b hb).2.1 (hinA b hb) hbw hbq hc
        have := hm.rank_lt h hb hwA hco
        omega

/-- The arrivals a count `N` read covers: `N` of them, each ranked below `N`. -/
theorem MbWord.low (h : G.Admitted) (hm : MbWord G A i0 c) {N : Nat} (hN : N = 0 ∨ ∃ w ∈ A, G.rank A w + 1 = N) :
    ∃ S ⊆ A, S.card = N ∧ ∀ b ∈ S, G.rank A b < N := by
  classical
  rcases hN with rfl | ⟨w, hwA, rfl⟩
  · exact ⟨∅, Finset.empty_subset _, rfl, fun b hb => absurd hb (Finset.notMem_empty b)⟩
  · refine ⟨insert w (A.filter (G.co · w)), Finset.insert_subset hwA (Finset.filter_subset _ _), ?_, fun b hb => ?_⟩
    · have hn : w ∉ A.filter (G.co · w) := fun hm' => h.wf.co_irrefl w (Finset.mem_filter.1 hm').2
      rw [Finset.card_insert_of_notMem hn]
      rfl
    · rcases Finset.mem_insert.1 hb with rfl | hb'
      · omega
      · have := hm.rank_lt h (Finset.mem_filter.1 hb').1 hwA (Finset.mem_filter.1 hb').2
        omega

theorem MbState.after_inj {c n m : Nat} (hc : 0 < c) (he : MbState.after c n = MbState.after c m) : n = m := by
  simp only [MbState.after, MbState.mk.injEq, true_and] at he
  have hn := Nat.div_add_mod n c
  have hm := Nat.div_add_mod m c
  have hn' := Nat.mod_lt n hc
  have hm' := Nat.mod_lt m hc
  obtain ⟨h1, h2⟩ := he
  have h3 : n % c = m % c := by omega
  rw [← hn, ← hm, h1, h3]

/-! ## What a parity wait says -/

/-- **The floor a parity wait raises.** A wait for "phase `m - 1` complete" (parity `odd = (m % 2 == 0)`) that answers
on `after c N`, with `N` at least `c·(m - 1)`, read at least `c·m`: parity cannot confuse phase `m - 1` with
`m + 1`, and the floor excludes `m - 1` and below. -/
theorem wait_floor {c N m : Nat} (hc : 0 < c) {odd : Bool} (hodd : odd = (m % 2 == 0))
    (hans : Cond.eval (.parity odd) (.mbar (MbState.after c N)) = some true) (hlo : c * (m - 1) ≤ N) :
    c * m ≤ N := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · simp
  have h1 : m - 1 ≤ N / c := (Nat.le_div_iff_mul_le hc).2 (by rw [Nat.mul_comm]; exact hlo)
  have h2 : m ≤ N / c := by
    rcases Nat.lt_or_ge (m - 1) (N / c) with h | h
    · omega
    · have he : N / c = m - 1 := by omega
      subst hodd
      simp only [Cond.eval, MbState.after, he, Option.some.injEq] at hans
      rcases Nat.mod_two_eq_zero_or_one m with h0 | h0 <;> simp [h0] at hans <;> omega
  calc c * m ≤ c * (N / c) := Nat.mul_le_mul_left c h2
    _ ≤ N := Nat.mul_div_le N c

/-- **A later read counts what an acquiring wait observed.** If an acquiring parity wait `q'` of the word read
`after c N'`, a read of the word base-causally after it reads at least `N'`: the arrival `q'` read, released and
observed, synchronizes with `q'`, so lies causally before the later read, which counts it (`mb_read`). -/
theorem read_mono (h : G.Admitted) (hm : MbWord G A i0 c) (hrel : ∀ a ∈ A, G.rel a = true)
    {q' q : E} {t : I.Th} {r : I.Rec} {k : Nat} {fp : List I.Loc} {sq : Strength Rd} {odd : Bool} {v : Val}
    (hq' : G.ev q' = .own t r k (.acc ⟨fp, .read sq (.wait (.parity odd)) v⟩)) (hq'l : G.SameFp q' i0)
    (hacq : G.acq q' = true) {N' : Nat} (hN' : G.rv q' = .mbar (MbState.after c.1 N'))
    (hb : G.BasePath q' q) (hrd : G.Reads q) (hql : G.SameFp q i0) (hqi : ¬G.IsInit q) (hqn : ¬G.IsNc q)
    (hqp : G.proxy q = .generic) {N : Nat} (hN : G.rv q = .mbar (MbState.after c.1 N)) : N' ≤ N := by
  have hrd' : G.Reads q' := by simp [Exec.Reads, Exec.acc?, hq', Op.reads]
  have hq'i := not_init_own hq'
  obtain ⟨N₁, hv₁, hsrc₁, hobs₁, -⟩ := mb_read h hm hrd' hq'l hq'i (not_nc_acc hq')
  obtain ⟨N₂, hv₂, -, -, hcau₂⟩ := mb_read h hm hrd hql hqi hqn
  obtain rfl : N₁ = N' := MbState.after_inj c.2.1 (Val.mbar.inj (hv₁.symm.trans hN'))
  obtain rfl : N₂ = N := MbState.after_inj c.2.1 (Val.mbar.inj (hv₂.symm.trans hN))
  rcases hsrc₁ with h0 | ⟨w, hwA, hw⟩
  · omega
  have hobs := hobs₁ w hwA (by omega)
  have hs := hm.strong w hwA q' hrd' hq'l hq'i
  have hsync := LemSync.handoff_sync (hm.arr w hwA).2.1 (hrel w hwA) hq' hacq hobs hs
  have hbase : G.BasePath w q :=
    (Sync.base hsync (LemSync.not_restrictedFence_of_writes (hm.arr w hwA).2.1) (not_restrictedFence_acc hq')).trans hb
  have hwi := (hm.arr w hwA).2.2.1
  have hc := h.base_cause hbase (hs.2.1.trans (proxy_own hq')) hqp
  have := hcau₂ w hwA hc (h.base_ne hbase)
  omega

/-! ## A ring -/

/-- **A role in a ring**: threads `K`, as many as the count `c` of the word whose arrivals `A` they make, each arrival
named by its thread (`who`) and use (`use`), at most one per thread and use, released, and made after its thread's
wait of the same use on the other word (`wait k u q`, on the footprint of `j0`). A thread's waits are in program order,
one per use, each an acquiring parity wait for "phase `u + d - 1` complete" (parity `(u + d) % 2 == 0`, the parity bit a program
computes from its round), `d ≤ 1` the phases its wait of use 0 needs. -/
structure Role (G : Exec I E) {K : Type} [Fintype K] (A : Finset E) (c : Nat) (who : E → K) (use : E → Nat)
    (wait : K → Nat → E → Prop) (j0 : E) (d : Nat) : Prop where
  card : Fintype.card K = c
  one : ∀ a ∈ A, ∀ b ∈ A, who a = who b → use a = use b → a = b
  rel : ∀ a ∈ A, G.rel a = true
  after : ∀ a ∈ A, ∃ q, wait (who a) (use a) q ∧ G.CausalPo q a
  prev : ∀ k u q, wait k (u + 1) q → ∃ q', wait k u q' ∧ G.CausalPo q' q
  uniq : ∀ k u q q', wait k u q → wait k u q' → q = q'
  shape : ∀ k u q, wait k u q → (∃ t r j fp sq v,
    G.ev q = .own t r j (.acc ⟨fp, .read sq (.wait (.parity ((u + d) % 2 == 0))) v⟩)) ∧ G.SameFp q j0 ∧
    G.acq q = true
  offset : d ≤ 1

variable {K K' : Type} [Fintype K] [Fintype K'] {B : Finset E} {j0 : E} {cY : MbCount} {who : E → K}
  {use : E → Nat} {wait : K → Nat → E → Prop} {d cX : Nat}

/-- What a role's wait reads: a count `N` its parity answers on, observing the arrivals ranked below `N`. -/
theorem Role.read (h : G.Admitted) (hR : Role G A cX who use wait j0 d) (hY : MbWord G B j0 cY) {k : K} {u : Nat}
    {q : E} (hq : wait k u q) :
    ∃ N, G.rv q = .mbar (MbState.after cY.1 N) ∧
      Cond.eval (.parity ((u + d) % 2 == 0)) (.mbar (MbState.after cY.1 N)) = some true ∧
      (N = 0 ∨ ∃ w ∈ B, G.rank B w + 1 = N) ∧ ∀ b ∈ B, G.rank B b < N → G.Obs b q := by
  obtain ⟨⟨t, r, j, fp, sq, v, hev⟩, hql, -⟩ := hR.shape k u q hq
  have hrd : G.Reads q := by simp [Exec.Reads, Exec.acc?, hev, Op.reads]
  have hqi := not_init_own hev
  obtain ⟨N, hv, hsrc, hobs, -⟩ := mb_read h hY hrd hql hqi (not_nc_acc hev)
  have hans := h.blocks_answers hev (by simp [Op.blocks])
  simp only [Exec.acc?, hev, Option.map_some, Option.getD_some, Op.answers, beq_iff_eq, Op.mapR] at hans
  have hrv0 : G.rv q = v := by simp [Exec.rv, hev, Op.rv?, Exec.acc?]
  rw [← hrv0, hv] at hans
  exact ⟨N, hv, hans, hsrc, hobs⟩

/-- **The floor of each wait.** A thread's wait of use `u` reads at least `cY·(u + d)` and observes every arrival
of the other word ranked below what it read: by induction on `u`, from `wait_floor` on its own previous wait (`read_mono`). -/
theorem Role.floor (h : G.Admitted) (hR : Role G A cX who use wait j0 d) (hY : MbWord G B j0 cY)
    (hrelB : ∀ b ∈ B, G.rel b = true) :
    ∀ u k q, wait k u q → ∃ N, G.rv q = .mbar (MbState.after cY.1 N) ∧ cY.1 * (u + d) ≤ N ∧
      (∀ b ∈ B, G.rank B b < N → G.Obs b q) ∧ (N = 0 ∨ ∃ w ∈ B, G.rank B w + 1 = N) := by
  intro u
  induction u with
  | zero =>
    intro k q hq
    obtain ⟨N, hv, hans, hsrc, hobs⟩ := hR.read h hY hq
    have hd := hR.offset
    refine ⟨N, hv, wait_floor cY.2.1 rfl hans ?_, hobs, hsrc⟩
    rw [show 0 + d - 1 = 0 by omega, Nat.mul_zero]
    exact Nat.zero_le N
  | succ u ih =>
    intro k q hq
    obtain ⟨q', hq', hpo⟩ := hR.prev k u q hq
    obtain ⟨N', hv', hfl', -⟩ := ih k q' hq'
    obtain ⟨N, hv, hans, hsrc, hobs⟩ := hR.read h hY hq
    obtain ⟨⟨t, r, j, fp, sq, v, hev⟩, hql, -⟩ := hR.shape k (u + 1) q hq
    obtain ⟨⟨t', r', j', fp', sq', v', hev'⟩, hql', hacq'⟩ := hR.shape k u q' hq'
    have hmono := read_mono h hY hrelB hev' hql' hacq' hv' (CausalPo.base hpo)
      (by simp [Exec.Reads, Exec.acc?, hev, Op.reads]) hql (not_init_own hev) (not_nc_acc hev) (proxy_own hev) hv
    refine ⟨N, hv, wait_floor cY.2.1 rfl hans ?_, hobs, hsrc⟩
    rw [show u + 1 + d - 1 = u + d by omega]
    exact le_trans hfl' hmono

/-- **An arrival is no earlier than its use**: a ring's arrival of use `u` on a word of count `cX` has at least
`cX·u` arrivals before it. Otherwise its thread's wait of use `u` on the other word, which observed at least
`cY·(u + dX)` arrivals there, observed one of use `u' ≥ u - dY` (pigeonhole: fewer exist below), made after a wait on
this word whose floor `cX·(u' + dY) ≥ cX·u` exceeds the arrival's rank, so observed it: base causality would close a
cycle (`BaseAcyclic`). One lemma for both words of a ring, the offsets swapped. -/
theorem phase_lo (h : G.Admitted) {A B : Finset E} {iX iY : E} {cX cY : MbCount} {whoX : E → K} {whoY : E → K'}
    {waitY : K → Nat → E → Prop} {waitX : K' → Nat → E → Prop} {dX dY : Nat}
    (hX : MbWord G A iX cX) (hY : MbWord G B iY cY)
    (RX : Role G A cX.1 whoX use waitY iY dX) (RY : Role G B cY.1 whoY use waitX iX dY) (hd : 1 ≤ dX + dY) :
    ∀ a ∈ A, cX.1 * use a ≤ G.rank A a := by
  classical
  intro a ha
  by_contra hlt
  push Not at hlt
  have hi : 1 ≤ use a := by
    rcases Nat.eq_zero_or_pos (use a) with h0 | h0
    · rw [h0, Nat.mul_zero] at hlt; exact absurd hlt (Nat.not_lt_zero _)
    · exact h0
  obtain ⟨W, hW, hWa⟩ := RX.after a ha
  obtain ⟨NY, -, hflY, hobsY, hsrcY⟩ := RX.floor h hY RY.rel (use a) (whoX a) W hW
  obtain ⟨S, hSB, hScard, hSr⟩ := hY.low h hsrcY
  have hSobs : ∀ b ∈ S, G.Obs b W := fun b hb => hobsY b (hSB hb) (hSr b hb)
  obtain ⟨b, hbS, hib⟩ : ∃ b ∈ S, use a ≤ use b + dY := by
    by_contra hno
    push Not at hno
    have hmap : Set.MapsTo (fun b => (whoY b, use b)) (S : Set E)
        ((Finset.univ ×ˢ Finset.range (use a - dY) : Finset (K' × Nat)) : Set (K' × Nat)) := by
      intro b hb
      have := hno b (Finset.mem_coe.1 hb)
      exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_univ _,
        Finset.mem_range.2 (show use b < use a - dY by omega)⟩)
    have hinj : Set.InjOn (fun b => (whoY b, use b)) (S : Set E) := by
      intro b hb b' hb' he
      simp only [Prod.mk.injEq] at he
      exact RY.one b (hSB hb) b' (hSB hb') he.1 he.2
    have hc := Finset.card_le_card_of_injOn _ hmap hinj
    rw [Finset.card_product, Finset.card_univ, Finset.card_range, RY.card, hScard] at hc
    have hlt' : cY.1 * (use a - dY) < cY.1 * (use a + dX) := (Nat.mul_lt_mul_left cY.2.1).2 (by omega)
    exact lt_irrefl _ (lt_of_lt_of_le (lt_of_lt_of_le hlt' hflY) hc)
  have hbB := hSB hbS
  obtain ⟨V, hV, hVb⟩ := RY.after b hbB
  obtain ⟨NX, -, hflX, hobsX, -⟩ := RY.floor h hX RX.rel (use b) (whoY b) V hV
  have hobs : G.Obs a V := hobsX a ha (lt_of_lt_of_le hlt (le_trans (Nat.mul_le_mul_left _ hib) hflX))
  obtain ⟨⟨tV, rV, jV, fpV, sV, vV, hVev⟩, hVl, hVacq⟩ := RY.shape _ _ V hV
  obtain ⟨⟨tW, rW, jW, fpW, sW, vW, hWev⟩, hWl, hWacq⟩ := RX.shape _ _ W hW
  have hVrd : G.Reads V := by simp [Exec.Reads, Exec.acc?, hVev, Op.reads]
  have hWrd : G.Reads W := by simp [Exec.Reads, Exec.acc?, hWev, Op.reads]
  have s1 := LemSync.handoff_sync (hX.arr a ha).2.1 (RX.rel a ha) hVev hVacq hobs
    (hX.strong a ha V hVrd hVl (not_init_own hVev))
  have s2 := LemSync.handoff_sync (hY.arr b hbB).2.1 (RY.rel b hbB) hWev hWacq (hSobs b hbS)
    (hY.strong b hbB W hWrd hWl (not_init_own hWev))
  have cyc : G.BasePath a a :=
    (Sync.base s1 (LemSync.not_restrictedFence_of_writes (hX.arr a ha).2.1) (not_restrictedFence_acc hVev)).trans
      ((CausalPo.base hVb).trans ((Sync.base s2 (LemSync.not_restrictedFence_of_writes (hY.arr b hbB).2.1)
        (not_restrictedFence_acc hWev)).trans (CausalPo.base hWa)))
  exact h.base_ne cyc rfl

/-- **An arrival is no later than its use**: where every arrival of use `u` has at least `cX·u` before it, it has
fewer than `cX·(u + 1)`: the `cX·(u + 1)` arrivals ranked below that all have uses at most `u`, and with it they would
be more than the `cX·(u + 1)` threads and uses there are. -/
theorem phase_hi (h : G.Admitted) {iX iY : E} {cX : MbCount} {whoX : E → K} {waitY : K → Nat → E → Prop} {dX : Nat}
    (hX : MbWord G A iX cX) (RX : Role G A cX.1 whoX use waitY iY dX)
    (hlo : ∀ a ∈ A, cX.1 * use a ≤ G.rank A a) : ∀ a ∈ A, G.rank A a < cX.1 * (use a + 1) := by
  classical
  intro a ha
  by_contra hge
  push Not at hge
  have hT : cX.1 * (use a + 1) ≤ (A.filter (fun b => G.rank A b < cX.1 * (use a + 1))).card := by
    have hsurj : Set.SurjOn (G.rank A) ((A.filter (fun b => G.rank A b < cX.1 * (use a + 1)) : Finset E) : Set E)
        ((Finset.range (cX.1 * (use a + 1)) : Finset Nat) : Set Nat) := by
      intro j hj
      have hj' : j < cX.1 * (use a + 1) := Finset.mem_range.1 (Finset.mem_coe.1 hj)
      obtain ⟨b, hb, hbj⟩ := rank_down h hX a ha j (le_of_lt (lt_of_lt_of_le hj' hge))
      exact ⟨b, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hb, hbj ▸ hj'⟩), hbj⟩
    simpa using Finset.card_le_card_of_surjOn _ hsurj
  have haT : a ∉ A.filter (fun b => G.rank A b < cX.1 * (use a + 1)) := fun hm =>
    absurd hge (not_le.2 (Finset.mem_filter.1 hm).2)
  have hmap : Set.MapsTo (fun b => (whoX b, use b))
      ((insert a (A.filter (fun b => G.rank A b < cX.1 * (use a + 1))) : Finset E) : Set E)
      ((Finset.univ ×ˢ Finset.range (use a + 1) : Finset (K × Nat)) : Set (K × Nat)) := by
    intro b hb
    refine Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 ?_⟩)
    rcases Finset.mem_insert.1 (Finset.mem_coe.1 hb) with rfl | hbT
    · exact Nat.lt_succ_self _
    · obtain ⟨hbA, hbn⟩ := Finset.mem_filter.1 hbT
      exact (Nat.mul_lt_mul_left cX.2.1).1 (lt_of_le_of_lt (hlo b hbA) hbn)
  have hsub : insert a (A.filter (fun b => G.rank A b < cX.1 * (use a + 1))) ⊆ A :=
    Finset.insert_subset ha (Finset.filter_subset _ _)
  have hinj : Set.InjOn (fun b => (whoX b, use b))
      ((insert a (A.filter (fun b => G.rank A b < cX.1 * (use a + 1))) : Finset E) : Set E) := by
    intro b hb b' hb' he
    simp only [Prod.mk.injEq] at he
    exact RX.one b (hsub hb) b' (hsub hb') he.1 he.2
  have hc := Finset.card_le_card_of_injOn _ hmap hinj
  rw [Finset.card_insert_of_notMem haT, Finset.card_product, Finset.card_univ, Finset.card_range, RX.card] at hc
  omega

/-- An arrival a wait observes, released and acquired, is base-causally before what follows the wait. -/
theorem MbWord.handoff (hm : MbWord G A i0 c) (hrel : ∀ a ∈ A, G.rel a = true) {a q y : E}
    (ha : a ∈ A) {t : I.Th} {r : I.Rec} {k : Nat} {fp : List I.Loc} {sq : Strength Rd} {odd : Bool} {v : Val}
    (hq : G.ev q = .own t r k (.acc ⟨fp, .read sq (.wait (.parity odd)) v⟩)) (hql : G.SameFp q i0)
    (hacq : G.acq q = true) (hobs : G.Obs a q) (hy : G.CausalPo q y) : G.BasePath a y := by
  have hrd : G.Reads q := by simp [Exec.Reads, Exec.acc?, hq, Op.reads]
  exact (Sync.base (LemSync.handoff_sync (hm.arr a ha).2.1 (hrel a ha) hq hacq hobs
    (hm.strong a ha q hrd hql (not_init_own hq))) (LemSync.not_restrictedFence_of_writes (hm.arr a ha).2.1)
    (not_restrictedFence_acc hq)).trans (CausalPo.base hy)

/-- **A hand-off at any phase**, on a counted word: an access before a releasing
arrival that read phase `n` is base-causally before an access after an acquiring parity wait of the same word that
read a phase past `n`: the wait read more arrivals than the arrival's rank, so observed it (`mb_read`). -/
theorem MbWord.phase_handoff (h : G.Admitted) (hm : MbWord G A i0 c) (hrel : ∀ a ∈ A, G.rel a = true) {a q x y : E}
    (ha : a ∈ A) {t : I.Th} {r : I.Rec} {k : Nat} {fp : List I.Loc} {sq : Strength Rd} {odd : Bool} {v : Val}
    (hq : G.ev q = .own t r k (.acc ⟨fp, .read sq (.wait (.parity odd)) v⟩)) (hql : G.SameFp q i0)
    (hacq : G.acq q = true) (hph : (G.rv a).phase < (G.rv q).phase) (hx : G.CausalPo x a) (hy : G.CausalPo q y) :
    G.BasePath x y := by
  have hrd : G.Reads q := by simp [Exec.Reads, Exec.acc?, hq, Op.reads]
  obtain ⟨N, hv, -, hobs, -⟩ := mb_read h hm hrd hql (not_init_own hq) (not_nc_acc hq)
  rw [(rank_state h hm a ha).1, hv] at hph
  simp only [Val.phase, MbState.after] at hph
  have hlt : G.rank A a < N := by
    by_contra hge
    push Not at hge
    exact absurd (Nat.div_le_div_right hge) (not_le.2 hph)
  exact (CausalPo.base hx).trans (hm.handoff hrel ha hq hql hacq (hobs a ha hlt) hy)

/-- **Every thread arrived for each phase a count covers**: where some arrival ranks at least `c·m - 1` (a read counted
`c·m`), every thread's arrival of every use below `m` exists: the `c·m` arrivals ranked below `c·m` are, by
`phase_lo`, as many distinct threads and uses below `m`, of which there are only `c·m`. -/
theorem phase_all (h : G.Admitted) {iX iY : E} {cX : MbCount} {whoX : E → K} {waitY : K → Nat → E → Prop}
    {dX : Nat} (hX : MbWord G A iX cX) (RX : Role G A cX.1 whoX use waitY iY dX)
    (hlo : ∀ a ∈ A, cX.1 * use a ≤ G.rank A a) {m : Nat} {w : E} (hw : w ∈ A) (hm : cX.1 * m ≤ G.rank A w + 1) :
    ∀ k u, u < m → ∃ a ∈ A, whoX a = k ∧ use a = u := by
  classical
  intro k u hu
  have hT : cX.1 * m ≤ (A.filter (fun b => G.rank A b < cX.1 * m)).card := by
    have hsurj : Set.SurjOn (G.rank A) ((A.filter (fun b => G.rank A b < cX.1 * m) : Finset E) : Set E)
        ((Finset.range (cX.1 * m) : Finset Nat) : Set Nat) := by
      intro j hj
      have hj' : j < cX.1 * m := Finset.mem_range.1 (Finset.mem_coe.1 hj)
      obtain ⟨b, hb, hbj⟩ := rank_down h hX w hw j (by omega)
      exact ⟨b, Finset.mem_coe.2 (Finset.mem_filter.2 ⟨hb, hbj ▸ hj'⟩), hbj⟩
    simpa using Finset.card_le_card_of_surjOn _ hsurj
  have hmap : Set.MapsTo (fun b => (whoX b, use b))
      ((A.filter (fun b => G.rank A b < cX.1 * m) : Finset E) : Set E)
      ((Finset.univ ×ˢ Finset.range m : Finset (K × Nat)) : Set (K × Nat)) := by
    intro b hb
    obtain ⟨hbA, hbn⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hb)
    exact Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_univ _,
      Finset.mem_range.2 ((Nat.mul_lt_mul_left cX.2.1).1 (lt_of_le_of_lt (hlo b hbA) hbn))⟩)
  have hinj : Set.InjOn (fun b => (whoX b, use b))
      ((A.filter (fun b => G.rank A b < cX.1 * m) : Finset E) : Set E) := by
    intro b hb b' hb' he
    simp only [Prod.mk.injEq] at he
    exact RX.one b (Finset.mem_filter.1 (Finset.mem_coe.1 hb)).1 b' (Finset.mem_filter.1 (Finset.mem_coe.1 hb')).1
      he.1 he.2
  have hsurj := Finset.surjOn_of_injOn_of_card_le _ hmap hinj
    (by rw [Finset.card_product, Finset.card_univ, Finset.card_range, RX.card]; exact hT)
  obtain ⟨a, ha, hae⟩ := hsurj (show (k, u) ∈ ((Finset.univ ×ˢ Finset.range m : Finset (K × Nat)) : Set (K × Nat)) from
    Finset.mem_coe.2 (Finset.mem_product.2 ⟨Finset.mem_univ k, Finset.mem_range.2 hu⟩))
  simp only [Prod.mk.injEq] at hae
  exact ⟨a, (Finset.mem_filter.1 (Finset.mem_coe.1 ha)).1, hae.1, hae.2⟩

/-- A count past `c·m`, for `m ≥ 1`, is one more than some arrival's rank. -/
theorem src_of_pos {B : Finset E} {cY : MbCount} {N m : Nat} (hm : 1 ≤ m) (hN : cY.1 * m ≤ N)
    (hsrc : N = 0 ∨ ∃ w ∈ B, G.rank B w + 1 = N) : ∃ w ∈ B, G.rank B w + 1 = N := by
  rcases hsrc with h0 | hw
  · exfalso; rw [h0] at hN; have := Nat.mul_pos cY.2.1 hm; omega
  · exact hw

/-- **A wait reads exactly its phase**: a ring's wait of use `u` (offset `dX`) reads fewer than `cY·(u + dX + 1)`
arrivals of the other word. Otherwise it observed every thread's arrival of use `u + dX` there (`phase_all`), one of
them made after a wait that observed this thread's arrival of use `u`, made after this wait: a cycle. With the floor,
it reads phase `u + dX`. -/
theorem exact_gen (h : G.Admitted) {A B : Finset E} {iX iY : E} {cX cY : MbCount} {whoX : E → K} {whoY : E → K'}
    {waitY : K → Nat → E → Prop} {waitX : K' → Nat → E → Prop} {dX dY : Nat}
    (hX : MbWord G A iX cX) (hY : MbWord G B iY cY)
    (RX : Role G A cX.1 whoX use waitY iY dX) (RY : Role G B cY.1 whoY use waitX iX dY) (hd : 1 ≤ dX + dY) :
    ∀ u k W, waitY k u W → ∃ N, G.rv W = .mbar (MbState.after cY.1 N) ∧ N / cY.1 = u + dX := by
  have hloX := phase_lo h hX hY RX RY hd
  have hloY := phase_lo h hY hX RY RX (by omega)
  intro u k W hW
  obtain ⟨N, hv, hfl, hobs, hsrc⟩ := RX.floor h hY RY.rel u k W hW
  refine ⟨N, hv, ?_⟩
  suffices hlt : N < cY.1 * (u + dX + 1) from
    Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; exact hfl) (by rw [Nat.mul_comm]; exact hlt)
  by_contra hge
  push Not at hge
  obtain ⟨w, hwB, hwN⟩ := src_of_pos (Nat.succ_pos (u + dX)) hge hsrc
  obtain ⟨k'⟩ : Nonempty K' := Fintype.card_pos_iff.1 (by rw [RY.card]; exact cY.2.1)
  obtain ⟨b, hbB, -, hbu⟩ := phase_all h hY RY hloY hwB (m := u + dX + 1) (by omega) k' (u + dX) (by omega)
  have hobsb : G.Obs b W :=
    hobs b hbB (lt_of_lt_of_le (by have := phase_hi h hY RY hloY b hbB; rwa [hbu] at this) hge)
  obtain ⟨V, hV, hVb⟩ := RY.after b hbB
  obtain ⟨NX, -, hflX, hobsX, hsrcX⟩ := RY.floor h hX RX.rel (use b) (whoY b) V hV
  have hNX : cX.1 * (u + 1) ≤ NX := le_trans (Nat.mul_le_mul_left _ (by omega)) hflX
  obtain ⟨wx, hwxA, hwxN⟩ := src_of_pos (Nat.succ_pos u) hNX hsrcX
  obtain ⟨a, haA, hak, hau⟩ := phase_all h hX RX hloX hwxA (m := u + 1) (by omega) k u (by omega)
  have hobsa : G.Obs a V :=
    hobsX a haA (lt_of_lt_of_le (by have := phase_hi h hX RX hloX a haA; rwa [hau] at this) hNX)
  obtain ⟨W', hW', hW'a⟩ := RX.after a haA
  rw [hak, hau] at hW'
  obtain rfl := RX.uniq k u W' W hW' hW
  obtain ⟨⟨tW, rW, jW, fpW, sW, vW, hWev⟩, hWl, hWacq⟩ := RX.shape _ _ W' hW
  obtain ⟨⟨tV, rV, jV, fpV, sV, vV, hVev⟩, hVl, hVacq⟩ := RY.shape _ _ V hV
  have cyc : G.BasePath b b := (hY.handoff RY.rel hbB hWev hWl hWacq hobsb hW'a).trans
    (hX.handoff RX.rel haA hVev hVl hVacq hobsa hVb)
  exact h.base_ne cyc rfl

/-- **No arrival of a ring opens a phase no wait saw** (`Exec.UnwaitedPhase`'s witness): an arrival of use `u ≥ 1` on a word
reads phase `u`, and an acquiring wait of the other role read phase `u` of the same word before it: the wait of use
`u - dY` of any thread of the other role (which arrived for that use: `phase_all`), whose arrival this arrival's own
wait observed; no write that reads nothing (a re-`init`) lies between. -/
theorem seen_gen (h : G.Admitted) {A B : Finset E} {iX iY : E} {cX cY : MbCount} {whoX : E → K} {whoY : E → K'}
    {waitY : K → Nat → E → Prop} {waitX : K' → Nat → E → Prop} {dX dY : Nat}
    (hX : MbWord G A iX cX) (hY : MbWord G B iY cY)
    (RX : Role G A cX.1 whoX use waitY iY dX) (RY : Role G B cY.1 whoY use waitX iX dY) (hd : 1 ≤ dX + dY) :
    ∀ a ∈ A, 1 ≤ (G.rv a).phase → ∃ w, (∃ x ∈ G.acc? w, x.2.query ∧ x.2.answers) ∧ G.SameFp w a ∧
      (G.rv w).phase = (G.rv a).phase ∧ G.BaseOrBefore w a ∧
      ¬∃ s l f, G.rf s l w ∧ ¬G.Reads f ∧ G.co s f ∧ G.co f a := by
  have hloX := phase_lo h hX hY RX RY hd
  have hloY := phase_lo h hY hX RY RX (by omega)
  intro a ha hph
  have hra : (G.rv a).phase = use a := by
    rw [(rank_state h hX a ha).1]
    exact Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; exact hloX a ha)
      (by rw [Nat.mul_comm]; exact phase_hi h hX RX hloX a ha)
  rw [hra] at hph ⊢
  have hdY := RY.offset
  obtain ⟨W, hW, hWa⟩ := RX.after a ha
  obtain ⟨NY, -, hflY, hobsY, hsrcY⟩ := RX.floor h hY RY.rel (use a) (whoX a) W hW
  have hNY : cY.1 * (use a - dY + 1) ≤ NY := le_trans (Nat.mul_le_mul_left _ (by omega)) hflY
  obtain ⟨wy, hwyB, hwyN⟩ := src_of_pos (Nat.succ_pos _) hNY hsrcY
  obtain ⟨k'⟩ : Nonempty K' := Fintype.card_pos_iff.1 (by rw [RY.card]; exact cY.2.1)
  obtain ⟨b, hbB, -, hbu⟩ := phase_all h hY RY hloY hwyB (m := use a - dY + 1) (by omega) k' (use a - dY) (by omega)
  have hobsb : G.Obs b W :=
    hobsY b hbB (lt_of_lt_of_le (by have := phase_hi h hY RY hloY b hbB; rwa [hbu] at this) hNY)
  obtain ⟨V, hV, hVb⟩ := RY.after b hbB
  obtain ⟨N, hvN, hNph⟩ := exact_gen h hY hX RY RX (by omega) (use b) (whoY b) V hV
  obtain ⟨⟨tW, rW, jW, fpW, sW, vW, hWev⟩, hWl, hWacq⟩ := RX.shape _ _ W hW
  obtain ⟨⟨tV, rV, jV, fpV, sV, vV, hVev⟩, hVl, hVacq⟩ := RY.shape _ _ V hV
  have hVrd : G.Reads V := by simp [Exec.Reads, Exec.acc?, hVev, Op.reads]
  have hVi := not_init_own hVev
  refine ⟨V, ⟨_, acc_own hVev, by simp [Op.query], by simpa [Op.answers] using h.blocks_answers hVev (by simp [Op.blocks])⟩,
    fun l => (hVl l).trans ((hX.arr a ha).2.2.2.1 l).symm, by rw [hvN]; simp only [Val.phase, MbState.after]; omega,
    .inl (BasePath.reach ((CausalPo.base hVb).trans (hY.handoff RY.rel hbB hWev hWl hWacq hobsb hWa))), ?_⟩
  rintro ⟨s, l, f, hrf, hfr, hsf, hfa⟩
  obtain ⟨hfw, -, l', hfl', hal'⟩ := h.wf.co_wf f a hfa
  have hfiX : G.Overlap f iX := ⟨l', hfl', ((hX.arr a ha).2.2.2.1 l').1 hal'⟩
  obtain ⟨hsw, -, hsl, hVl'⟩ := h.wf.rf_wf s l V hrf
  obtain ⟨-, -, hsf'⟩ := h.wf.co_wf s f hsf
  rcases hX.writes f hfw hfiX with hfi | rfl | hfA
  · have hsf0 : s ≠ f := fun e => h.wf.co_irrefl s (e ▸ hsf)
    exact h.co_cycle hsf (h.wf.co_init f s hfi hsw (let ⟨l, h1, h2⟩ := hsf'; ⟨l, h2, h1⟩) hsf0.symm)
  · rcases hX.writes s hsw ⟨l, hsl, (hVl l).1 hVl'⟩ with hsi | rfl | hsA
    · exact h.no_read_init hrf (not_nc_acc hVev) hsi hfw ((hVl l).1 hVl') hX.init_not_init
        (by rintro rfl; exact hX.not_reads_init hVrd)
        (hX.first V hVrd hVl hVi)
    · exact h.wf.co_irrefl s hsf
    · exact h.co_cycle hsf (hX.init_co h hsA)
  · exact hfr (hX.arr f hfA).1

/-- **A ring** on two words: producers `P` arrive on `full` (arrivals `AF`, init `iF`, count `cF`, as many as the
producers) after their wait of the same use on `empty` for "phase `u - 1` complete" (offset 0); consumers `C`
arrive on `empty` (arrivals `AE`, init `iE`, count `cE`) after their wait of the same use on `full` for "phase `u`
complete" (offset 1). In a two-slot ring, round `r` is use `r / 2` of slot `r % 2`'s ring. -/
structure Ring (G : Exec I E) {P C : Type} [Fintype P] [Fintype C] (AF AE : Finset E) (iF iE : E)
    (cF cE : MbCount) (whoF : E → P) (whoE : E → C) (use : E → Nat) (waitE : P → Nat → E → Prop)
    (waitF : C → Nat → E → Prop) : Prop where
  full : MbWord G AF iF cF
  empty : MbWord G AE iE cE
  prod : Role G AF cF.1 whoF use waitE iE 0
  cons : Role G AE cE.1 whoE use waitF iF 1

variable {P C : Type} [Fintype P] [Fintype C] {AF AE : Finset E} {iF iE : E} {cF cE : MbCount} {whoF : E → P}
  {whoE : E → C} {waitE : P → Nat → E → Prop} {waitF : C → Nat → E → Prop}

/-- **Each arrival lands in the phase of its use**: an arrival of use `u` on a word of count `c` has between `c·u` and
`c·(u + 1) - 1` arrivals before it, on both words. -/
theorem Ring.phase (h : G.Admitted) (hR : Ring G AF AE iF iE cF cE whoF whoE use waitE waitF) :
    (∀ a ∈ AF, cF.1 * use a ≤ G.rank AF a ∧ G.rank AF a < cF.1 * (use a + 1)) ∧
      ∀ a ∈ AE, cE.1 * use a ≤ G.rank AE a ∧ G.rank AE a < cE.1 * (use a + 1) := by
  have hF := phase_lo h hR.full hR.empty hR.prod hR.cons (by omega)
  have hE := phase_lo h hR.empty hR.full hR.cons hR.prod (by omega)
  exact ⟨fun a ha => ⟨hF a ha, phase_hi h hR.full hR.prod hF a ha⟩,
    fun a ha => ⟨hE a ha, phase_hi h hR.empty hR.cons hE a ha⟩⟩

/-- **A round's data before its reads.** An access before a producer's arrival of use `u` on `full` is base-causally
before an access after any consumer's wait of use `u` on `full` (the consumer's wait observes the arrival: its floor
`cF·(u + 1)` exceeds the arrival's rank); between thread events that is causality (`Admitted.base_cause`). -/
theorem Ring.fill (h : G.Admitted) (hR : Ring G AF AE iF iE cF cE whoF whoE use waitE waitF) {a q x y : E}
    (ha : a ∈ AF) {k : C} (hq : waitF k (use a) q) (hx : G.CausalPo x a) (hy : G.CausalPo q y) : G.BasePath x y := by
  obtain ⟨N, -, hfl, hobs, -⟩ := hR.cons.floor h hR.full hR.prod.rel (use a) k q hq
  obtain ⟨⟨t, r, j, fp, sq, v, hev⟩, hql, hacq⟩ := hR.cons.shape k (use a) q hq
  exact (CausalPo.base hx).trans (hR.full.handoff hR.prod.rel ha hev hql hacq
    (hobs a ha (lt_of_lt_of_le ((hR.phase h).1 a ha).2 hfl)) hy)

/-- **A round's reads before the slot's next fill.** An access before a consumer's arrival of use `u` on `empty` is
base-causally before an access after any producer's wait of use `u + 1` on `empty`. -/
theorem Ring.free (h : G.Admitted) (hR : Ring G AF AE iF iE cF cE whoF whoE use waitE waitF) {a q x y : E}
    (ha : a ∈ AE) {k : P} (hq : waitE k (use a + 1) q) (hx : G.CausalPo x a) (hy : G.CausalPo q y) : G.BasePath x y := by
  obtain ⟨N, -, hfl, hobs, -⟩ := hR.prod.floor h hR.empty hR.cons.rel (use a + 1) k q hq
  obtain ⟨⟨t, r, j, fp, sq, v, hev⟩, hql, hacq⟩ := hR.prod.shape k (use a + 1) q hq
  exact (CausalPo.base hx).trans (hR.empty.handoff hR.cons.rel ha hev hql hacq
    (hobs a ha (lt_of_lt_of_le ((hR.phase h).2 a ha).2 (by simpa using hfl))) hy)

/-- **Each wait of a ring reads exactly its phase**: a consumer's wait of use `u` on `full` reads phase `u + 1`, a
producer's wait of use `u` on `empty` phase `u`. -/
theorem Ring.exact (h : G.Admitted) (hR : Ring G AF AE iF iE cF cE whoF whoE use waitE waitF) :
    (∀ u k q, waitF k u q → ∃ N, G.rv q = .mbar (MbState.after cF.1 N) ∧ N / cF.1 = u + 1) ∧
      ∀ u k q, waitE k u q → ∃ N, G.rv q = .mbar (MbState.after cE.1 N) ∧ N / cE.1 = u := by
  exact ⟨exact_gen h hR.empty hR.full hR.cons hR.prod (by omega),
    fun u k q hq => by simpa using exact_gen h hR.full hR.empty hR.prod hR.cons (by omega) u k q hq⟩

/-- **No arrival of a ring is `UnwaitedPhase`'s witness**: every arrival on either word that reads a phase past the first has
an acquiring wait of the same word that read the same phase before it (`Exec.UnwaitedPhase`, D58). -/
theorem Ring.seen (h : G.Admitted) (hR : Ring G AF AE iF iE cF cE whoF whoE use waitE waitF) :
    ∀ a, a ∈ AF ∨ a ∈ AE → 1 ≤ (G.rv a).phase → ∃ w, (∃ x ∈ G.acc? w, x.2.query ∧ x.2.answers) ∧ G.SameFp w a ∧
      (G.rv w).phase = (G.rv a).phase ∧ G.BaseOrBefore w a ∧
      ¬∃ s l f, G.rf s l w ∧ ¬G.Reads f ∧ G.co s f ∧ G.co f a := by
  rintro a (ha | ha)
  · exact seen_gen h hR.full hR.empty hR.prod hR.cons (by omega) a ha
  · exact seen_gen h hR.empty hR.full hR.cons hR.prod (by omega) a ha

/-- **A ring opens no phase no wait saw** (`¬Exec.UnwaitedPhase`, D58): where every mbarrier update of the execution is an
arrival of the ring, `Ring.seen`'s waits are `UnwaitedPhase`'s witnesses (read off `UnwaitedPhase` itself, so a change to it fails
here, not silently). -/
theorem Ring.no_window (h : G.Admitted) (hR : Ring G AF AE iF iE cF cE whoF whoE use waitE waitF)
    (hall : ∀ a, G.mbUpdate a → a ∈ AF ∨ a ∈ AE) : ¬G.UnwaitedPhase := by
  rintro ⟨a, hu, hph, hno⟩
  exact hno (hR.seen h a (hall a hu) hph)

/-- **A consumer's wait of use `u` follows every producer's arrival of every use up to `u`**: the wait read at least
`cF·(u + 1)` arrivals (`Role.floor`), as many distinct producers and uses (`phase_all`). -/
theorem Ring.arrived_full (h : G.Admitted) (hR : Ring G AF AE iF iE cF cE whoF whoE use waitE waitF)
    {k : C} {u : Nat} {q : E} (hq : waitF k u q) (k' : P) {u' : Nat} (hu : u' ≤ u) :
    ∃ a ∈ AF, whoF a = k' ∧ use a = u' := by
  obtain ⟨N, -, hfl, -, hN⟩ := hR.cons.floor h hR.full hR.prod.rel u k q hq
  rcases hN with rfl | ⟨w, hw, hrk⟩
  · exact absurd (Nat.le_zero.1 hfl) (Nat.mul_pos cF.2.1 (Nat.succ_pos u)).ne'
  · exact phase_all h hR.full hR.prod (fun a ha => ((hR.phase h).1 a ha).1) hw (m := u + 1)
      (by rw [hrk]; exact hfl) k' u' (by omega)

/-- **A producer's wait of use `u + 1` follows every consumer's arrival of every use up to `u`** (`Role.floor`,
`phase_all`). -/
theorem Ring.arrived_empty (h : G.Admitted) (hR : Ring G AF AE iF iE cF cE whoF whoE use waitE waitF)
    {k : P} {u : Nat} {q : E} (hq : waitE k (u + 1) q) (k' : C) {u' : Nat} (hu : u' ≤ u) :
    ∃ a ∈ AE, whoE a = k' ∧ use a = u' := by
  obtain ⟨N, -, hfl, -, hN⟩ := hR.prod.floor h hR.empty hR.cons.rel (u + 1) k q hq
  rcases hN with rfl | ⟨w, hw, hrk⟩
  · exact absurd (Nat.le_zero.1 hfl) (Nat.mul_pos cE.2.1 (Nat.succ_pos u)).ne'
  · exact phase_all h hR.empty hR.cons (fun a ha => ((hR.phase h).2 a ha).1) hw (m := u + 1)
      (by rw [hrk]; exact hfl) k' u' (by omega)

/-! ## No hang -/

/-- A thread's wait of a use follows its waits of every earlier use (`Role.prev`). -/
theorem Role.down (hR : Role G A cX who use wait j0 d) {k : K} {u v : Nat} {q : E} (hq : wait k v q)
    (huv : u ≤ v) : ∃ q', wait k u q' := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le huv
  induction j generalizing q with
  | zero => exact ⟨q, hq⟩
  | succ j ih =>
    obtain ⟨q', hq', -⟩ := hR.prev k (u + j) q hq
    exact ih hq' (by omega)

/-- **A counted word's last state** (`Exec.Counted.last`'s counterpart for an mbarrier): in an admitted execution some
write of each byte of the word is coherence-last, and each such write holds the state after all the word's arrivals,
`after c A.card`, what a hang's waits read (`Exec.HangAt`). -/
theorem MbWord.last (h : G.Admitted) (hm : MbWord G A i0 c) {l : I.Loc} (hl : G.In i0 l) :
    (∃ w, G.Writes w ∧ G.In w l ∧ ∀ w', G.Writes w' → G.In w' l → ¬G.co w w') ∧
      ∀ w, G.Writes w → G.In w l → (∀ w', G.Writes w' → G.In w' l → ¬G.co w w') →
        G.wv w = .mbar (MbState.after c.1 A.card) := by
  classical
  obtain ⟨t, r, k, fp, hi⟩ := hm.init
  have hwi0 : G.Writes i0 := (LemSync.mb_init hi).1
  have hcases : ∀ w, G.Writes w → G.In w l → G.IsInit w ∨ w = i0 ∨ w ∈ A := fun w hw hwl =>
    hm.writes w hw ⟨l, hwl, hl⟩
  have hinit : ∀ w, G.IsInit w → G.Writes w → G.In w l → G.co w i0 := fun w hwi hw hwl =>
    h.wf.co_init w i0 hwi hwi0 ⟨l, hwl, hl⟩ (fun e => hm.init_not_init (e ▸ hwi))
  have hinitA : ∀ w a, G.IsInit w → G.Writes w → G.In w l → a ∈ A → G.co w a := fun w a hwi hw hwl ha =>
    h.wf.co_init w a hwi (hm.arr a ha).2.1 ⟨l, hwl, hm.inA hl a ha⟩
      (fun e => (hm.arr a ha).2.2.1 (e ▸ hwi))
  refine ⟨?_, fun w hw hwl hlast => ?_⟩
  · by_cases hA : A.Nonempty
    · obtain ⟨a, ha, hmax⟩ := A.exists_max_image (G.rank A) hA
      refine ⟨a, (hm.arr a ha).2.1, hm.inA hl a ha, fun w' hw' hl' hco => ?_⟩
      rcases hcases w' hw' hl' with hi' | rfl | ha'
      · exact h.co_cycle hco (hinitA w' a hi' hw' hl' ha)
      · exact h.co_cycle hco (hm.init_co h ha)
      · exact absurd (hmax w' ha') (not_le.2 (hm.rank_lt h ha ha' hco))
    · refine ⟨i0, hwi0, hl, fun w' hw' hl' hco => ?_⟩
      rcases hcases w' hw' hl' with hi' | rfl | ha'
      · exact h.co_cycle hco (hinit w' hi' hw' hl')
      · exact h.wf.co_irrefl _ hco
      · exact hA ⟨w', ha'⟩
  · rcases hcases w hw hwl with hwi | rfl | hwA
    · exact absurd (hinit w hwi hw hwl) (hlast i0 hwi0 hl)
    · have hA : A = ∅ := Finset.eq_empty_of_forall_notMem fun a ha =>
        hlast a (hm.arr a ha).2.1 (hm.inA hl a ha) (hm.init_co h ha)
      rw [hA, Finset.card_empty, hm.wv_init]
    · have hfilt : A.filter (G.co · w) = A.erase w := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_erase]
        refine ⟨fun ⟨hb, hco⟩ => ⟨fun e => h.wf.co_irrefl w (e ▸ hco), hb⟩, fun ⟨hne, hb⟩ => ⟨hb, ?_⟩⟩
        rcases h.wf.co_total b w (hm.arr b hb).2.1 hw ⟨l, hm.inA hl b hb, hwl⟩ hne with hco | hco
        · exact hco
        · exact absurd hco (hlast b (hm.arr b hb).2.1 (hm.inA hl b hb))
      have hrk : G.rank A w + 1 = A.card := by
        unfold Exec.rank
        rw [hfilt, Finset.card_erase_of_mem hwA]
        have := Finset.card_pos.2 ⟨w, hwA⟩
        omega
      rw [(hm.arr w hwA).2.2.2.2, (rank_state h hm w hwA).1, MbState.after_succ c.2.1, hrk]
      rfl

/-- A wait for "phase `m - 1` complete" (parity `m % 2 == 0`) answers on `after c (c·m)`, phase `m`. -/
theorem parity_after {c : Nat} (hc : 0 < c) (m : Nat) :
    Cond.eval (.parity (m % 2 == 0)) (.mbar (MbState.after c (c * m))) = some true := by
  simp only [Cond.eval, MbState.after, Nat.mul_div_cancel_left m hc]
  rcases Nat.mod_two_eq_zero_or_one m with h0 | h0 <;> simp [h0]

/-- **A ring's `full` past a consumer's blocked wait** (no hang): in an admitted execution with a ring (a hang's
execution of the events done, `Exec.HangAt`), where consumer `k` has no wait of use `u` but every producer's arrival of every
use up to `u` is there, `full`'s arrivals are exactly those: no producer passed its wait of use `u + 1`, which needs `k`'s
arrival of use `u` (`Ring.arrived_empty`). So `full` counts `cF·(u + 1)` arrivals, and `k`'s wait of use `u` answers on
its last state (`MbWord.last`, `parity_after`). -/
theorem Ring.no_hang_full (h : G.Admitted) (hR : Ring G AF AE iF iE cF cE whoF whoE use waitE waitF) {k : C}
    {u : Nat} (hk : ∀ q, ¬waitF k u q) (hall : ∀ (k' : P) u', u' ≤ u → ∃ a ∈ AF, whoF a = k' ∧ use a = u') :
    AF.card = cF.1 * (u + 1) := by
  classical
  have hle : ∀ a ∈ AF, use a ≤ u := by
    intro a ha
    by_contra hgt
    obtain ⟨q, hq, -⟩ := hR.prod.after a ha
    obtain ⟨q', hq'⟩ := hR.prod.down hq (show u + 1 ≤ use a by omega)
    obtain ⟨b, hb, hbk, hbu⟩ := hR.arrived_empty h hq' k (le_refl u)
    obtain ⟨q'', hq'', -⟩ := hR.cons.after b hb
    rw [hbk, hbu] at hq''
    exact hk q'' hq''
  rw [← Finset.card_range (u + 1), ← hR.prod.card, ← Finset.card_univ, ← Finset.card_product]
  refine Finset.card_bij (fun a _ => (whoF a, use a)) (fun a ha => Finset.mem_product.2 ⟨Finset.mem_univ _,
    Finset.mem_range.2 (Nat.lt_succ_of_le (hle a ha))⟩) (fun a ha b hb he => ?_) (fun ⟨k', u'⟩ hku => ?_)
  · simp only [Prod.mk.injEq] at he
    exact hR.prod.one a ha b hb he.1 he.2
  · obtain ⟨a, ha, h1, h2⟩ := hall k' u' (Nat.le_of_lt_succ (Finset.mem_range.1 (Finset.mem_product.1 hku).2))
    exact ⟨a, ha, by rw [h1, h2]⟩

/-- **A ring's `empty` past a producer's blocked wait** (no hang): where producer `k` has no wait of use `u` but every
consumer's arrival of every use below `u` is there, `empty`'s arrivals are exactly those: no consumer passed its wait of
use `u`, which needs `k`'s arrival of use `u` (`Ring.arrived_full`). So `empty` counts `cE·u` arrivals, and `k`'s wait of
use `u` answers on its last state. -/
theorem Ring.no_hang_empty (h : G.Admitted) (hR : Ring G AF AE iF iE cF cE whoF whoE use waitE waitF) {k : P}
    {u : Nat} (hk : ∀ q, ¬waitE k u q) (hall : ∀ (k' : C) u', u' < u → ∃ a ∈ AE, whoE a = k' ∧ use a = u') :
    AE.card = cE.1 * u := by
  classical
  have hlt : ∀ a ∈ AE, use a < u := by
    intro a ha
    by_contra hge
    obtain ⟨q, hq, -⟩ := hR.cons.after a ha
    obtain ⟨q', hq'⟩ := hR.cons.down hq (show u ≤ use a by omega)
    obtain ⟨b, hb, hbk, hbu⟩ := hR.arrived_full h hq' k (le_refl u)
    obtain ⟨q'', hq'', -⟩ := hR.prod.after b hb
    rw [hbk, hbu] at hq''
    exact hk q'' hq''
  rw [← Finset.card_range u, ← hR.cons.card, ← Finset.card_univ, ← Finset.card_product]
  refine Finset.card_bij (fun a _ => (whoE a, use a)) (fun a ha => Finset.mem_product.2 ⟨Finset.mem_univ _,
    Finset.mem_range.2 (hlt a ha)⟩) (fun a ha b hb he => ?_) (fun ⟨k', u'⟩ hku => ?_)
  · simp only [Prod.mk.injEq] at he
    exact hR.cons.one a ha b hb he.1 he.2
  · obtain ⟨a, ha, h1, h2⟩ := hall k' u' (Finset.mem_range.1 (Finset.mem_product.1 hku).2)
    exact ⟨a, ha, by rw [h1, h2]⟩

/-! ## What a read between two writes reads -/

/-- **A read between two writes reads the first.** A read `y` (no `ld.global.nc`) causally after a write `s` of its
footprint, where every other non-initial write overlapping `y`, `y` itself aside (a read-modify-write), is causally before `s` or
causally after `y`, returns
every byte from `s`, and `s`'s value where `s` wrote no leftover contents. With `Ring.fill` and `Ring.free` it gives a
slot's read of round `r` the producer's store of round `r`. -/
theorem read_between (h : G.Admitted) {s y : E} (hy : G.Reads y) (hyi : ¬G.IsInit y) (hyn : ¬G.IsNc y)
    (hs : G.Writes s) (hsi : ¬G.IsInit s) (hfp : G.fp s = G.fp y) (hsy : G.Cause s y) (hne : s ≠ y)
    (hw : ∀ w, G.Writes w → G.Overlap w y → ¬G.IsInit w → w ≠ s → w ≠ y → G.Cause w s ∨ G.Cause y w) :
    (∀ l, G.In y l → G.rf s l y) ∧
      ((((G.wv s).obj = true ∧ G.fp y ≠ []) ∨
        ∃ m k, G.wv s = .num m ∧ (∀ l ∈ G.fp y, (G.space l).bits = k) ∧ m < 2 ^ (k * (G.fp y).length)) →
        G.rv y = G.wv s) := by
  have hall : ∀ l, G.In y l → G.rf s l y := by
    intro l hl
    have hsl : G.In s l := by unfold Exec.In at hl ⊢; rw [hfp]; exact hl
    obtain ⟨w, hrf⟩ := h.wf.rf_total y l hy hl
    by_cases hws : w = s
    · exact hws ▸ hrf
    exfalso
    obtain ⟨hww, -, hwl, -⟩ := h.wf.rf_wf w l y hrf
    by_cases hwi : G.IsInit w
    · exact h.no_read_init hrf hyn hwi hs hsl hsi hne hsy
    have hwy : w ≠ y := by
      rintro rfl; exact h.rf_self hrf hwi
    rcases hw w hww ⟨l, hwl, hl⟩ hwi hws hwy with hc | hc
    · exact h.co_cycle (h.co_of_cause hww hs ⟨l, hwl, hsl⟩ hws hc) (h.co_of_cause_rf hrf hyn hs hsl (Ne.symm hws) hne hsy)
    · exact h.not_cause_rf hrf hyn hc
  exact ⟨hall, fun hn => h.rv_eq hy hall hfp hn⟩

/-! ## What the broken copies break -/

/-- **A parity wait on a fresh word answers exactly when it waits for the odd phase**, the one before phase 0
(S:29899–29905; `MbState.fresh` is phase 0). -/
theorem parity_fresh (odd : Bool) (c : Nat) : (Cond.parity odd).eval (.mbar (MbState.fresh c)) = some odd := by
  cases odd <;> rfl

/-- **An `mbarrier.init` that does not cause a read of its word in another thread races with it** (S:7116–7119): the
init is no strong access and no step of the object's history (`AtomicWith`), and the read, reading it, cannot cause
it (`CohCause`). What `MbObj.first` excludes. -/
theorem init_race (h : G.Admitted) {i0 q : E} {l : I.Loc} {t t' : I.Th} {r r' : I.Rec} {k k' : Nat}
    {fp fp' : List I.Loc} {c : MbCount} {x : Op Empty .thread} (hi : G.ev i0 = .own t r k (.acc ⟨fp, .fresh c⟩))
    (hq : G.ev q = .own t' r' k' (.acc ⟨fp', x⟩)) (hx : ∀ v, x ≠ .nc v) (ht : t ≠ t') (hrf : G.rf i0 l q)
    (hnc : ¬G.Cause i0 q) : G.Race := by
  obtain ⟨hw, hr, hli, hlq⟩ := h.wf.rf_wf i0 l q hrf
  have hqi := not_init_own hq
  refine ⟨l, i0, q, hw, .inl hr, not_init_own hi, hqi, hli, hlq, ?_, ?_, hnc,
    h.not_cause_rf hrf (not_nc_acc hq hx)⟩
  · rintro ⟨u, hu, -⟩; simp [Exec.issueOf, hi] at hu
  · rintro (⟨⟨_, _, _, _, _, _, _, h1, h2⟩ | ⟨hs, -⟩, -⟩ | ⟨ho, -⟩)
    · rw [hi] at h1; rw [hq] at h2; cases h1; cases h2; exact ht rfl
    · simp [Exec.ScopeIncludes, Exec.scope?, hi, Op.scope?, Exec.acc?] at hs
    · simp [Exec.obj, hi, Op.obj, Exec.acc?] at ho

/-- A wait of a role of offset 1 reads at least one count of the other word: that word has an arrival of rank 0, and
the wait observes it. -/
theorem Role.first (h : G.Admitted) (hR : Role G A cX who use wait j0 1) (hY : MbWord G B j0 cY)
    (hrelB : ∀ b ∈ B, G.rel b = true) {k : K} {u : Nat} {q : E} (hq : wait k u q) :
    (∃ b ∈ B, G.rank B b = 0) ∧ ∀ b ∈ B, G.rank B b = 0 → G.Obs b q := by
  obtain ⟨N, -, hfl, hobs, hsrc⟩ := hR.floor h hY hrelB u k q hq
  have hN : 0 < N := lt_of_lt_of_le (Nat.mul_pos cY.2.1 (by omega : 0 < u + 1)) hfl
  refine ⟨?_, fun b hb hb0 => hobs b hb (by omega)⟩
  rcases hsrc with h0 | ⟨w, hw, -⟩
  · omega
  · obtain ⟨b, hb, hb0⟩ := rank_down h hY w hw 0 (Nat.zero_le _)
    exact ⟨b, hb, hb0⟩

/-- **Two roles each waiting first for a phase the other completes pass no wait** (both offsets 1): a wait of either
role observes the other word's arrival of rank 0, which follows a wait of the other role, which observes the first
word's arrival of rank 0, which follows a wait of the first role; the two arrivals close a release–acquire cycle, which
`BaseAcyclic` forbids. So no wait of either role returns in an admitted execution, and a run reaching one hangs
(`WaitsSatisfied`). -/
theorem no_wait (h : G.Admitted) {A B : Finset E} {iX iY : E} {cX cY : MbCount} {whoX : E → K} {whoY : E → K'}
    {waitY : K → Nat → E → Prop} {waitX : K' → Nat → E → Prop} (hX : MbWord G A iX cX) (hY : MbWord G B iY cY)
    (RX : Role G A cX.1 whoX use waitY iY 1) (RY : Role G B cY.1 whoY use waitX iX 1) {k : K} {u : Nat} {W : E} :
    ¬waitY k u W := by
  intro hW
  obtain ⟨⟨b, hb, hb0⟩, -⟩ := RX.first h hY RY.rel hW
  obtain ⟨V, hV, hVb⟩ := RY.after b hb
  obtain ⟨⟨a, ha, ha0⟩, haV⟩ := RY.first h hX RX.rel hV
  obtain ⟨W', hW', hW'a⟩ := RX.after a ha
  have hbW' := (RX.first h hY RY.rel hW').2 b hb hb0
  obtain ⟨⟨tV, rV, jV, fpV, sV, vV, hVev⟩, hVl, hVacq⟩ := RY.shape _ _ V hV
  obtain ⟨⟨tW, rW, jW, fpW, sW, vW, hWev⟩, hWl, hWacq⟩ := RX.shape _ _ W' hW'
  exact h.base_ne ((hY.handoff RY.rel hb hWev hWl hWacq hbW' hW'a).trans
    (hX.handoff RX.rel ha hVev hVl hVacq (haV a ha ha0) hVb)) rfl

/-! ## A word counted by rounds, with transactions -/

/-- **One update of a round**: on the state of phase `u` that the updates `S` leave, update `w` (not in `S`) leaves
the next phase where the arrivals of `insert w S` reach the count and its transactions balance, else phase `u` with
their sums (S:28996–29015). -/
theorem _root_.Lachesis.MbState.step_round {c u : Nat} {S : Finset E} {w : E} {da : E → Nat} {dt : E → Int} (hwS : w ∉ S)
    (hle : (insert w S).sum da ≤ c) (htw : MbState.txOk (dt w) = true)
    (htx : MbState.txOk ((insert w S).sum dt) = true) (hx : 0 ≤ (insert w S).sum dt ∨ ∀ x ∈ insert w S, dt x ≤ 0) :
    Upd.mbStep (da w) (dt w) (.mbar ⟨c, u, c - S.sum da, S.sum dt⟩) = some (.mbar
      (if (insert w S).sum da = c ∧ (insert w S).sum dt = 0 then ⟨c, u + 1, c, 0⟩
        else ⟨c, u, c - (insert w S).sum da, (insert w S).sum dt⟩)) := by
  have hx' := LemSync.no_cross hwS hx
  have e1 : (insert w S).sum da = da w + S.sum da := Finset.sum_insert hwS
  have e2 : (insert w S).sum dt = dt w + S.sum dt := Finset.sum_insert hwS
  rw [e1] at hle ⊢
  rw [e2] at htx ⊢
  have hle' : da w ≤ c - S.sum da := by omega
  have htx' : MbState.txOk (S.sum dt + dt w) = true := by rwa [add_comm]
  simp only [Upd.mbStep, hle', htw, htx', hx', and_self, ite_true, MbState.step, Option.some.injEq, Val.mbar.injEq]
  by_cases hz : da w + S.sum da = c ∧ dt w + S.sum dt = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true hz), ite_eq_left_of_eq_true _ _ (eq_true (by simp only [beq_iff_eq, Bool.and_eq_true]; omega))]
  · rw [ite_eq_right_of_eq_false _ _ (eq_false hz), ite_eq_right_of_eq_false _ _ (eq_false (by simp only [beq_iff_eq, Bool.and_eq_true]; omega))]
    simp only [MbState.mk.injEq, true_and]
    constructor
    · omega
    · ring

open Classical in
/-- The steps of `a`'s round coherence-before it. -/
noncomputable def earlier (G : Exec I E) (A : Finset E) (rd : E → Nat) (a : E) : Finset E :=
  A.filter fun b => rd b = rd a ∧ G.co b a

/-- **An mbarrier word counted by rounds**: an `MbObj` each of whose steps `a` is a non-initial read-modify-write of
the footprint making `da a` arrivals and `dt a` transactions (an `mbarrier.arrive.expect_tx` of count 1 and `tx`: 1
and `tx`; a copy's complete-tx of `k` bytes: 0 and `-k`, S:28996–29003) in round `rd a`: every subset of a round
legal (`ok`, `LemSync.mb_count`'s `hok`), no proper subset of a round completing it (`last`, its `hlast`), every round
below a step's complete (`full`), and the rounds in coherence order (`order`), as a ring's uses are. -/
structure TxWord (G : Exec I E) (A : Finset E) (i0 : E) (c : MbCount) (da : E → Nat) (dt : E → Int) (rd : E → Nat) :
    Prop extends MbObj G A i0 c where
  arr : ∀ a ∈ A, G.Reads a ∧ G.Writes a ∧ ¬G.IsInit a ∧ G.SameFp a i0 ∧
    G.wv a = (Upd.mbStep (da a) (dt a) (G.rv a)).getD (G.rv a)
  ok : ∀ u, ∀ S ⊆ A.filter (rd · = u), S.sum da ≤ c.1 ∧ MbState.txOk (S.sum dt) = true ∧
    (0 ≤ S.sum dt ∨ ∀ x ∈ S, dt x ≤ 0)
  last : ∀ u, ∀ S ⊆ A.filter (rd · = u), S.sum da = c.1 → S.sum dt = 0 → S = A.filter (rd · = u)
  full : ∀ a ∈ A, ∀ u < rd a, (A.filter (rd · = u)).sum da = c.1 ∧ (A.filter (rd · = u)).sum dt = 0
  order : ∀ a ∈ A, ∀ b ∈ A, rd a < rd b → G.co a b

namespace TxWord

variable {da : E → Nat} {dt : E → Int} {rd : E → Nat}

/-- Every round below a step's has a step. -/
theorem round (hm : TxWord G A i0 c da dt rd) {a : E} (ha : a ∈ A) {u : Nat} (hu : u < rd a) :
    ∃ b ∈ A, rd b = u := by
  by_contra hn
  push Not at hn
  have hs := (hm.full a ha u hu).1
  rw [Finset.filter_eq_empty_iff.2 fun b hb => hn b hb, Finset.sum_empty] at hs
  exact absurd hs (Nat.ne_of_lt c.2.1)

/-- **A step's write** from the state its round's earlier steps leave: the next phase where it completes the round,
else the state with it counted. -/
theorem wv_eq (h : G.Admitted) (hm : TxWord G A i0 c da dt rd) {w : E} (hwA : w ∈ A)
    (hrw : G.rv w = .mbar ⟨c.1, rd w, c.1 - (G.earlier A rd w).sum da, (G.earlier A rd w).sum dt⟩) :
    w ∉ G.earlier A rd w ∧ insert w (G.earlier A rd w) ⊆ A.filter (rd · = rd w) ∧
    G.wv w = .mbar (if (insert w (G.earlier A rd w)).sum da = c.1 ∧ (insert w (G.earlier A rd w)).sum dt = 0
      then ⟨c.1, rd w + 1, c.1, 0⟩
      else ⟨c.1, rd w, c.1 - (insert w (G.earlier A rd w)).sum da, (insert w (G.earlier A rd w)).sum dt⟩) := by
  classical
  have hwS : w ∉ G.earlier A rd w := fun hm' => h.wf.co_irrefl w (Finset.mem_filter.1 hm').2.2
  have hsub : insert w (G.earlier A rd w) ⊆ A.filter (rd · = rd w) := Finset.insert_subset
    (Finset.mem_filter.2 ⟨hwA, rfl⟩) fun b hb => by simp [earlier] at hb ⊢; exact ⟨hb.1, hb.2.1⟩
  obtain ⟨h1, h2, h3⟩ := hm.ok _ _ hsub
  have htw : MbState.txOk (dt w) = true := by
    simpa using (hm.ok (rd w) {w} (Finset.singleton_subset_iff.2 (Finset.mem_filter.2 ⟨hwA, rfl⟩))).2.1
  refine ⟨hwS, hsub, ?_⟩
  rw [(hm.arr w hwA).2.2.2.2, hrw, MbState.step_round hwS h1 htw h2 h3]
  rfl

end TxWord

namespace TxWord

variable {da : E → Nat} {dt : E → Int} {rd : E → Nat}

/-- **A step reads its round's count.** On a word counted by rounds, a step `a` of round `rd a` reads phase `rd a`
with the arrivals and transactions of its round's steps coherence-before it counted (`earlier`), and observes every
step coherence-before it: it read its immediate coherence predecessor (Atomicity), which left that state, completing
the round below where it was the round's last (`last`, `full`), and no round is skipped (`order`, `round`). -/
theorem state (h : G.Admitted) (hm : TxWord G A i0 c da dt rd) :
    ∀ a ∈ A, G.rv a = .mbar ⟨c.1, rd a, c.1 - (G.earlier A rd a).sum da, (G.earlier A rd a).sum dt⟩ ∧
      ∀ b ∈ A, G.co b a → G.Obs b a := by
  classical
  obtain ⟨t0, r0, k0, fp0, hi0⟩ := hm.init
  obtain ⟨l0, hl0⟩ := hm.byte
  have hinA : ∀ {l}, G.In i0 l → ∀ x ∈ A, G.In x l := fun hl x hx => ((hm.arr x hx).2.2.2.1 _).2 hl
  suffices H : ∀ m, ∀ a ∈ A, G.rank A a = m →
      G.rv a = .mbar ⟨c.1, rd a, c.1 - (G.earlier A rd a).sum da, (G.earlier A rd a).sum dt⟩ ∧
      ∀ b ∈ A, G.co b a → G.Obs b a from fun a ha => H _ a ha rfl
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro a ha hm'
  obtain ⟨hrd, hwa, hai, hal, -⟩ := hm.arr a ha
  rcases LemSync.mb_src h hm.writes hi0 hm.first
    (fun a ha => (hm.arr a ha).imp_right fun h => h.imp_right fun h => h.imp_right And.left) hm.strong hrd hal hai
    (not_nc_writes hwa) with hall | ⟨w, hwA, l, hrf, hall⟩
  · have hla : G.In a l0 := (hal l0).2 hl0
    obtain ⟨-, hat⟩ := h.rmw_source (hall l0 hla) hwa
    have hnone : ∀ b ∈ A, ¬G.co b a := by
      intro b hb hba
      obtain ⟨hrb, hwb, hbi, hbl, -⟩ := hm.arr b hb
      have hb0 : b ≠ i0 := by rintro rfl; exact (LemSync.mb_init hi0).2.1 hrb
      exact hat b (hm.strong b hb a hrd hal hai).atomic
        ⟨h.co_of_cause (LemSync.mb_init hi0).1 hwb ⟨l0, hl0, hinA hl0 b hb⟩ hb0.symm (hm.first b hrb hbl hbi), hba⟩
    have h0 : rd a = 0 := by
      by_contra hne
      obtain ⟨b, hb, hb0⟩ := hm.round ha (u := 0) (by omega)
      exact hnone b hb (hm.order b hb a ha (by omega))
    have hS : G.earlier A rd a = ∅ := Finset.filter_eq_empty_iff.2 fun b hb hx => hnone b hb hx.2
    refine ⟨?_, fun b hb hba => (hnone b hb hba).elim⟩
    rw [h.rv_src hrd hall hla (by rw [(LemSync.mb_init hi0).2.2]; rfl), (LemSync.mb_init hi0).2.2, hS, h0]
    simp [MbState.fresh]
  · have hal' : G.In a l := (h.wf.rf_wf w l a hrf).2.2.2
    have hinA' := hinA ((hal l).1 hal')
    obtain ⟨hco, hat⟩ := h.rmw_source hrf hwa
    have hbelow : ∀ b ∈ A, G.co b a → b ≠ w → G.co b w := by
      intro b hb hba hbw
      rcases h.wf.co_total b w (hm.arr b hb).2.1 (hm.arr w hwA).2.1 ⟨l, hinA' b hb, hinA' w hwA⟩ hbw with h1 | h1
      · exact h1
      · exact absurd ⟨h1, hba⟩ (hat b (hm.strong b hb a hrd hal hai).atomic)
    have hlt : G.rank A w < m := by
      rw [← hm']
      unfold Exec.rank
      refine Finset.card_lt_card ⟨fun x hx => ?_, fun hsub => ?_⟩
      · simp only [Finset.mem_filter] at hx ⊢
        exact ⟨hx.1, h.wf.co_trans _ _ _ hx.2 hco ⟨l, hinA' x hx.1, hal'⟩⟩
      · exact h.wf.co_irrefl w (Finset.mem_filter.1 (hsub (Finset.mem_filter.2 ⟨hwA, hco⟩))).2
    obtain ⟨hrw, hobw⟩ := ih _ hlt w hwA rfl
    obtain ⟨hwS, hsub, hwv⟩ := hm.wv_eq h hwA hrw
    have hop : G.Hop w a := ⟨⟨l, hrf⟩, hm.strong w hwA a hrd hal hai⟩
    refine ⟨?_, fun b hb hba => ?_⟩
    · rw [h.rv_src hrd hall hal' (by rw [hwv]; rfl), hwv]
      have hwr : rd w ≤ rd a := not_lt.1 fun hlt' => h.co_cycle (hm.order a ha w hwA hlt') hco
      rcases Nat.lt_or_eq_of_le hwr with hlt' | heq
      · have hS : G.earlier A rd a = ∅ := Finset.filter_eq_empty_iff.2 fun b hb hx => by
          have hbw : b ≠ w := by rintro rfl; omega
          exact h.co_cycle (hbelow b hb hx.2 hbw) (hm.order w hwA b hb (by omega))
        have hT : insert w (G.earlier A rd w) = A.filter (rd · = rd w) := by
          refine Finset.Subset.antisymm hsub fun x hx => ?_
          obtain ⟨hxA, hxr⟩ := Finset.mem_filter.1 hx
          by_cases hxw : x = w
          · exact hxw ▸ Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem (Finset.mem_filter.2
              ⟨hxA, hxr, hbelow x hxA (hm.order x hxA a ha (by omega)) hxw⟩)
        have hnext : rd w + 1 = rd a := by
          by_contra hne
          obtain ⟨x, hx, hxr⟩ := hm.round ha (u := rd w + 1) (by omega)
          have hxw : x ≠ w := by rintro rfl; omega
          exact h.co_cycle (hbelow x hx (hm.order x hx a ha (by omega)) hxw) (hm.order w hwA x hx (by omega))
        rw [hT, ite_eq_left_of_eq_true _ _ (eq_true (hm.full a ha _ hlt')), hS, hnext]
        simp
      · have hS : G.earlier A rd a = insert w (G.earlier A rd w) := by
          ext b
          simp only [earlier, Finset.mem_filter, Finset.mem_insert]
          constructor
          · rintro ⟨hb, hbr, hba⟩
            by_cases hbw : b = w
            · exact .inl hbw
            · exact .inr ⟨hb, by omega, hbelow b hb hba hbw⟩
          · rintro (rfl | ⟨hb, hbr, hbw⟩)
            · exact ⟨hwA, heq, hco⟩
            · exact ⟨hb, by omega, h.wf.co_trans _ _ _ hbw hco ⟨l, hinA' b hb, hal'⟩⟩
        have hnot : ¬((insert w (G.earlier A rd w)).sum da = c.1 ∧ (insert w (G.earlier A rd w)).sum dt = 0) := by
          rintro ⟨h1, h2⟩
          have ha' : a ∈ insert w (G.earlier A rd w) :=
            (hm.last _ _ hsub h1 h2) ▸ Finset.mem_filter.2 ⟨ha, heq.symm⟩
          rcases Finset.mem_insert.1 ha' with e | e
          · exact h.wf.co_irrefl a (e ▸ hco)
          · exact h.co_cycle (Finset.mem_filter.1 e).2.2 hco
        rw [ite_eq_right_of_eq_false _ _ (eq_false hnot), hS, heq]
    · by_cases hbw : b = w
      · subst hbw; exact .inl (.single hop)
      · exact (hobw b hb (hbelow b hb hba hbw)).hop hop (hm.strong b hb a hrd hal hai)

/-- **A read past a round observed it.** A read of the word (not `ld.global.nc`) that read a phase past `u` observes
every step of round `u`: it read a step `w` of round `u` or later (`state`), which completed round `u` or followed
it in coherence, and observed every step before it. -/
theorem obs (h : G.Admitted) (hm : TxWord G A i0 c da dt rd) {q : E} (hrd : G.Reads q) (hql : G.SameFp q i0)
    (hqi : ¬G.IsInit q) (hqn : ¬G.IsNc q) {u : Nat} (hu : u < (G.rv q).phase) : ∀ b ∈ A, rd b = u → G.Obs b q := by
  classical
  obtain ⟨t0, r0, k0, fp0, hi0⟩ := hm.init
  obtain ⟨l0, hl0⟩ := hm.byte
  intro b hb hbu
  rcases LemSync.mb_src h hm.writes hi0 hm.first
    (fun a ha => (hm.arr a ha).imp_right fun h => h.imp_right fun h => h.imp_right And.left) hm.strong hrd hql hqi
    hqn with hall | ⟨w, hwA, l, hrf, hall⟩
  · rw [h.rv_src hrd hall ((hql l0).2 hl0) (by rw [(LemSync.mb_init hi0).2.2]; rfl),
      (LemSync.mb_init hi0).2.2] at hu
    simp [Val.phase, MbState.fresh] at hu
  · have hlq : G.In q l := (h.wf.rf_wf w l q hrf).2.2.2
    have hinA : ∀ x ∈ A, G.In x l := fun x hx => ((hm.arr x hx).2.2.2.1 l).2 ((hql l).1 hlq)
    obtain ⟨hrw, hobw⟩ := hm.state h w hwA
    obtain ⟨hwS, hsub, hwv⟩ := hm.wv_eq h hwA hrw
    rw [h.rv_src hrd hall hlq (by rw [hwv]; rfl), hwv] at hu
    have hop : G.Hop w q := ⟨⟨l, hrf⟩, hm.strong w hwA q hrd hql hqi⟩
    by_cases hbw : b = w
    · subst hbw; exact .inl (.single hop)
    refine (hobw b hb ?_).hop hop (hm.strong b hb q hrd hql hqi)
    rcases h.wf.co_total b w (hm.arr b hb).2.1 (hm.arr w hwA).2.1 ⟨l, hinA b hb, hinA w hwA⟩ hbw with hco | hco
    · exact hco
    exfalso
    have hle : u ≤ rd w := by split_ifs at hu <;> simp [Val.phase] at hu <;> omega
    rcases Nat.lt_or_eq_of_le (hbu ▸ hle) with hlt | heq
    · exact h.co_cycle hco (hm.order b hb w hwA hlt)
    · split_ifs at hu with hz
      · have hbT : b ∈ insert w (G.earlier A rd w) := (hm.last _ _ hsub hz.1 hz.2) ▸ Finset.mem_filter.2 ⟨hb, heq⟩
        rcases Finset.mem_insert.1 hbT with e | e
        · exact hbw e
        · exact h.co_cycle hco (Finset.mem_filter.1 e).2.2
      · simp [Val.phase] at hu; omega

/-- **A parity wait past its floor observed its round.** A wait for parity `u % 2` (`odd`) that returned, having read
a phase at least `u` (the floor a kernel's earlier waits give, as `wait_floor`), read a phase past `u`, so observes
every step of round `u` (`obs`). -/
theorem wait_obs (h : G.Admitted) (hm : TxWord G A i0 c da dt rd) {q : E} {t : I.Th} {r : I.Rec} {k : Nat}
    {fp : List I.Loc} {sq : Strength Rd} {odd : Bool} {v : Val}
    (hq : G.ev q = .own t r k (.acc ⟨fp, .read sq (.wait (.parity odd)) v⟩)) (hql : G.SameFp q i0) {u : Nat}
    (hodd : odd = (u % 2 == 1)) (hfl : u ≤ (G.rv q).phase) : ∀ b ∈ A, rd b = u → G.Obs b q := by
  have hrd : G.Reads q := by simp [Exec.Reads, Exec.acc?, hq, Op.reads]
  have hans := h.blocks_answers hq (by simp [Op.blocks])
  have hrv0 : G.rv q = v := by simp [Exec.rv, hq, Op.rv?, Exec.acc?]
  simp only [Op.answers, beq_iff_eq] at hans
  refine hm.obs h hrd hql (not_init_own hq) (not_nc_acc hq) ?_
  rw [hrv0] at hfl ⊢
  cases v with
  | mbar s =>
    subst hodd
    simp only [Val.phase] at hfl ⊢
    simp only [Cond.eval, Option.some.injEq] at hans
    rcases Nat.lt_or_eq_of_le hfl with hlt | rfl
    · exact hlt
    · rcases Nat.mod_two_eq_zero_or_one s.phase with h0 | h0 <;> simp [h0] at hans
  | _ => simp [Cond.eval] at hans

/-- **A hand-off at round `u`**: an access before a releasing step of round `u` is base-causally before an access
after an acquiring wait for parity `u % 2` that returned past its floor `u`: the wait observed the step (`wait_obs`),
so the two synchronize (`LemSync.handoff_sync`). A copy's access, which its complete-tx carries rather than precedes,
takes `wait_obs` and `strong` to `bulk_publishes` instead. -/
theorem handoff (h : G.Admitted) (hm : TxWord G A i0 c da dt rd) {a q x y : E} (ha : a ∈ A) (hrel : G.rel a = true)
    {t : I.Th} {r : I.Rec} {k : Nat} {fp : List I.Loc} {sq : Strength Rd} {odd : Bool} {v : Val}
    (hq : G.ev q = .own t r k (.acc ⟨fp, .read sq (.wait (.parity odd)) v⟩)) (hql : G.SameFp q i0)
    (hacq : G.acq q = true) (hodd : odd = (rd a % 2 == 1)) (hfl : rd a ≤ (G.rv q).phase) (hx : G.CausalPo x a)
    (hy : G.CausalPo q y) : G.BasePath x y := by
  have hrd : G.Reads q := by simp [Exec.Reads, Exec.acc?, hq, Op.reads]
  have hwa := (hm.arr a ha).2.1
  exact (CausalPo.base hx).trans ((Sync.base (LemSync.handoff_sync hwa hrel hq hacq
    (hm.wait_obs h hq hql hodd hfl a ha rfl) (hm.strong a ha q hrd hql (not_init_own hq)))
    (LemSync.not_restrictedFence_of_writes hwa) (not_restrictedFence_acc hq)).trans (CausalPo.base hy))

end TxWord

/-! ## A phase completed by a bulk copy -/

/-- What an observation starts from is a write. -/
theorem Obs.writes (h : G.Admitted) {a b : E} (ho : G.Obs a b) : G.Writes a := by
  rcases ho with ho | ⟨ho, -⟩
  · obtain ⟨c, ⟨⟨l, hrf⟩, -⟩, -⟩ := Relation.TransGen.head'_iff.1 ho
    exact (h.wf.rf_wf _ _ _ hrf).1
  · obtain ⟨c, ⟨⟨l, hrf⟩, -⟩, -⟩ := Relation.TransGen.head'_iff.1 ho
    exact (h.wf.rf_wf _ _ _ hrf).1

/-- **A bulk copy's completion publishes its accesses** (S:21326–21328, S:20841–20843): an access `w` of a bulk copy
(`IsBulk`: its writes, and its source reads; outside the Tensor Memory, `hw`, as a bulk copy's are) whose completion `s` (`CompletedBy`), a release, an acquiring parity wait `q`
observes, the two morally strong, is caused before every generic access program-ordered after `q`: `w` reaches `s` (its exit), `s` synchronizes with `q`
(`LemSync.handoff_sync`), and the crossing from the copy's asynchronous proxy to the generic one is the completion's
implicit proxy fence (`Cross`). Not covered: a tile copy's read of its map in memory (`hm`), in the tensormap proxy,
which no completion orders out (`Cross`); a completion another instruction reports for a non-bulk unit (`TrackedByArm`),
such as `tcgen05.commit`'s, whose MMA's writes PTX orders after the wait only with `tcgen05.fence::after_thread_sync`
(S:41304–41313). -/
theorem bulk_publishes (h : G.Admitted) {w s q y : E} {t : I.Th} {r : I.Rec} {k : Nat} {fp : List I.Loc}
    {sq : Strength Rd} {odd : Bool} {v : Val} (hb : G.IsBulk w) (hw : ∀ l ∈ G.fp w, G.space l ≠ .tmem)
    (hm : ∀ a ok, G.operand? w ≠ some (.map a ok)) (hr : G.CompletedBy w s)
    (hrel : G.rel s = true) (hobs : G.Obs s q) (hs : G.MorallyStrong s q)
    (hq : G.ev q = .own t r k (.acc ⟨fp, .read sq (.wait (.parity odd)) v⟩)) (hacq : G.acq q = true)
    (hy : G.CausalPo q y) (hg : G.proxy y = .generic) : G.Cause w y := by
  have hws := hobs.writes h
  have hbase : G.BasePath s y := Relation.TransGen.tail (Relation.TransGen.single (show G.BaseEdge s q from
    Or.inr (Or.inl ⟨LemSync.handoff_sync hws hrel hq hacq hobs hs, LemSync.not_restrictedFence_of_writes hws,
      not_restrictedFence_acc hq⟩)))
    (show G.BaseEdge q y from Or.inl hy)
  have hpa : G.proxy w = .async := by
    obtain ⟨j, hu, hi⟩ := hb
    obtain ⟨b, hev⟩ := unitOf_some hu
    obtain ⟨c, hc, hbulk⟩ := (Option.any_eq_true _ _).mp hi
    have hbo := (obj_unit hev).symm.trans hr.1
    have hfp : (b.fp.all fun l => G.space l != .tmem) = true := by
      simpa [Exec.fp, hev] using hw
    simp only [Exec.operand?, Exec.acc?, hev, Option.bind_some] at hm
    have ho : (b.op.operand? matches some (.map ..)) = false := by
      rcases h : b.op.operand? with _ | (_ | _ | _ | ⟨a, ok⟩) <;> simp_all
    simp [Exec.proxy, hev, hbo, hc, AsyncOp.asyncProxy, hbulk, hfp, ho]
  have hne : w ≠ y := fun he => by rw [he, hg] at hpa; cases hpa
  have diff : G.proxy w ≠ G.proxy y := by rw [hpa, hg]; decide
  have hcross : G.Cross s w y := .of (by rw [hpa]; decide) (by rw [hg]; decide) (.inr ⟨hb, hr⟩)
  exact .inl ⟨hne, .inr (hcross.fenced diff (.single hbase) .refl)⟩

end Exec

#print axioms MbState.after_succ
#print axioms Exec.rank_state
#print axioms Exec.mb_read
#print axioms Exec.wait_floor
#print axioms Exec.read_mono
#print axioms Exec.Role.floor
#print axioms Exec.phase_lo
#print axioms Exec.phase_hi
#print axioms Exec.Ring.phase
#print axioms Exec.Ring.fill
#print axioms Exec.Ring.free
#print axioms Exec.phase_all
#print axioms Exec.Ring.exact
#print axioms Exec.Ring.seen
#print axioms Exec.Ring.no_window
#print axioms Exec.read_between
#print axioms Exec.MbWord.phase_handoff
#print axioms Exec.parity_fresh
#print axioms Exec.init_race
#print axioms Exec.no_wait
#print axioms Exec.bulk_publishes
#print axioms MbState.step_round
#print axioms Exec.TxWord.state
#print axioms Exec.TxWord.obs
#print axioms Exec.TxWord.wait_obs
#print axioms Exec.TxWord.handoff

end Lachesis
