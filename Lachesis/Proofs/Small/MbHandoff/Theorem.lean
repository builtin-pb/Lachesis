import Proofs.Small.MbHandoff.Ends
import Proofs.Kit.Realizable

/-!
# A hand-off through an mbarrier

**What is proved** (`claim`, `delivers`). Take any launch of one CTA with a 1-D block of 1 to 1,024 threads that the
contract admits (`Contract`). The kernel is safe (`Prog.Safe`): no run with an admitted execution, stopped anywhere,
leaves a thread where no step is valid; every thread's run is bounded (by 25 steps, the wait loop counting as one,
`ends`); no admitted execution of runs stopped anywhere goes wrong, and none of complete runs faults (a race included);
and the program does not hang, under fair scheduling (D-FAIR). In every admitted execution of complete runs, every
reader, a thread whose `%tid.x` is not 0, loads 1 from `slot`, the value thread 0 stored (`delivers`). Complete runs
with an admitted execution exist, so these facts do not hold vacuously, and the contract admits a launch (`claim`, in
the form every kernel's claim takes, `KernelClaim`).

**The kernel** (`text`, in `Kernel.lean`). Thread 0 initializes a shared mbarrier `flag` with count 1. Every thread
meets at `bar.sync 0`, which orders the initialization before every wait. Thread 0 then stores 1 to a shared word
`slot` and arrives on `flag` with `.release`. Every other thread waits for `flag`'s phase 0 in a
`try_wait.parity.acquire` retry loop, then loads `slot`. The wait that returns true is an acquire pattern
(S:29940–29942), which synchronizes with the releasing arrive (S:7278–7280), so the load reads the store.

**The launch contract** (`KLaunch.Admits`, for `launch`): one CTA, a block of `B` threads along `x` (`0 < B ≤ 1024`),
no arguments, no dynamic shared memory and no stated cluster shape; any allocations lie below `2^64` and are disjoint.

**The premises.** None beyond the contract. A launch of one thread has no reader, and there the output part says
nothing.

**The limits.** A block whose `ntid.y` or `ntid.z` exceeds 1 has several threads with `%tid.x = 0`, each initializing
`flag`, storing to `slot` and arriving. Such blocks are left out; the checker's search, not a proof, finds a race in a
stand-in (`litmus/mbarrier/mb-handoff-2d-block-races-bad.litmus`). A grid of more than one CTA is left out too. The
broken copy whose arrive is `.relaxed` (`Twin.lean`) races in an admitted execution (`relaxed_bad`).

**The proof** has three files. `Kernel.lean` gives the decode, the annotation, `defined`, `no_fault` and `output`;
`Ends.lean` gives `ends` and `safe`; `claim`, here, takes its complete runs from safety
(`Realizable.of_safe`), and `delivers` its output from `output`. This file also builds one such witness explicitly,
which `Twin.lean` reuses:
* **the runs** (`recs`, `runs_exist`): every thread runs to its exit. At the barrier each reads its warp's instance
  (`KLaunch.lineIns`), so `Prog.Met` holds, and the barrier's words their earlier arrivals (`Finish.barRead`). Thread
  0's arrive reads `flag`'s fresh state; each reader's wait reads the arrive's state (`ph1`), and its load thread 0's 1;
* **the execution** (`exec_admitted`) is `Real.X` at a rank (`ρ`, from `key`, `%tid.x` breaking ties) under which
  every thread's barrier record lines up, and a reader's records past the barrier rank two records later (`lift`).
  Thread 0's init ranks before every read of `flag`, its store before its arrive, and the arrive and the store before
  every reader's wait and load. Each read then reads the write of its bytes ranked last before it (`Real.rf_eq`,
  `Finish.bar_next`), so every wait answers (`Exec.WaitsSatisfied`).
-/

namespace Lachesis.MbHandoff

open Lachesis Lachesis.Front Lachesis.Exec

set_option linter.unusedSectionVars false

/-! ## The runs -/

/-- `flag`'s state after thread 0's arrive: phase 0 complete. -/
def ph1 : Val := .mbar ((MbState.fresh 1).step 1 0)

/-- What thread `t`'s records read: its load thread 0's 1; at the barrier, its warp's instance, at its warp's word its
lane's earlier arrivals, at the CTA barrier's word `u`, at its warp's wait every lane, at its barrier wait phase 0
completed; the arrive `flag`'s fresh state; the first attempt and the wait the arrive's state. -/
def Picks (sem : Wr) (B : Nat) (env : Env Reg Loc) (t : Nat) (u : Val) (r : StepOut Loc) : Prop :=
  ReadsBy (fun _ => .num 1) r ∧ (∀ i, r ≠ badRec env 0 3 i) ∧
    (∀ i u0 w0 u' w, r = barRec env 0 3 i u0 w0 u' w →
      i = KLaunch.lineIns 3 B (t / 32) ∧ u0 = .arrived (t % 32) ∧ w0 = .arrived (env.peers) ∧ u' = u ∧
        w = .bar ⟨[0], 0, (0, none), 0⟩) ∧
    (∀ v, r = arr sem v → v = .mbar (MbState.fresh 1)) ∧ ∀ v w, r = wt v w → v = ph1 ∧ w = ph1

/-- Thread `t`'s barrier record, as `Picks` picks it. -/
def barOf (B : Nat) (env : Env Reg Loc) (t : Nat) (u : Val) : StepOut Loc :=
  barRec env 0 3 (KLaunch.lineIns 3 B (t / 32)) (.arrived (t % 32)) (.arrived (env.peers)) u (.bar ⟨[0], 0, (0, none), 0⟩)

/-- Thread `t`'s complete run, thread 0's arrive of `.sem` `sem` (the kernel's `.release`; the broken copy's
`.relaxed`, `Twin.lean`), reading `flag`'s fresh state. -/
def recs (sem : Wr) (B : Nat) (env : Env Reg Loc) (t : Nat) (u : Val) : List (StepOut Loc) :=
  if t = 0 then pre t ++ [barOf B env t u, e, stS, arr sem (.mbar (MbState.fresh 1)), ex]
  else pre t ++ [barOf B env t u, e, wt ph1 ph1, ldS (.num 1), ex]

section Thread

variable {env : Env Reg Loc} {d : KDecoded} {vals : PTX.SReg → Nat} {sem : Wr} (hk : KEnv env d vals)
  (hD : d.Is (body sem) [.tid .x] []) (hf8 : env.bytes (.sp .shared) 8 8 (env.window + 1024) = some f8)
  (hs4 : env.bytes (.sp .shared) 4 4 (env.window + 1032) = some s4)
include hk hD hf8 hs4

set_option maxHeartbeats 1000000 in
/-- **Progress, reading what `Picks` picks**: at every annotated state not exited whose records keep `Picks`, a step
is valid whose record keeps it. -/
theorem picks_progress (ht : vals (.tid .x) < 2 ^ 32) {B : Nat} (u : Val) {s : TState Reg} {rs : List (StepOut Loc)}
    (hA : A sem env (vals (.tid .x)) s rs) (hq : ∀ r ∈ rs, Picks sem B env (vals (.tid .x)) u r) (hx : ¬Exited env s) :
    ∃ r s', Valid env s r s' ∧ Picks sem B env (vals (.tid .x)) u r := by
  have hcode := hk.code_is hD
  obtain ⟨hle, hA⟩ := hA
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle
  by_cases h3 : k = 3
  · subst h3
    simp only [ann] at hA
    obtain ⟨hm, -, hA⟩ := hA
    have hf : s.fault = false := by
      rcases hA with ⟨h, -⟩ | ⟨-, i, -, rfl⟩
      · exact h
      · exact absurd rfl ((hq (badRec env 0 3 i) (by simp)).2.1 i)
    have hb : full.testBit env.lane.val = true := by
      simp only [full, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]; exact env.lane.isLt
    refine ⟨barOf B env (vals (.tid .x)) u, { s with meets := s.meets + 1 }.adv, ?_, ?_⟩
    · unfold Valid
      simp only [hcode, hpc, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.getElem?_cons_succ,
        List.getElem?_cons_zero, body]
      refine ⟨((KLaunch.lineIns 3 B (vals (.tid .x) / 32), .arrived (vals (.tid .x) % 32), .arrived (env.peers)), u,
        .bar ⟨[0], 0, (0, none), 0⟩), ?_⟩
      simp [step, hf, Guard.eval, TState.val, Instr.step, meetStep,
        Instr.mask, full, MeetOk, ArgOk, hb, KLaunch.lineIns_all, KLaunch.lineIns_args, hpc, barOf, barRec, syncEvs, barEvs, meetEv, hm, TState.barId,
        TState.num, Env.barCount]
    · refine ⟨fun fp u h => by simp [barOf, barRec] at h, fun i h => by simp [barOf, barRec, badRec] at h, ?_,
        fun v h => by simp [barOf, barRec, arr] at h, fun v w h => by simp [barOf, barRec, wt] at h⟩
      intro i u0 w0 u' w h
      simp only [barOf, barRec, StepOut.mk.injEq, List.cons.injEq, Ev.meet.injEq, Ev.acc.injEq, Access.mk.injEq, Op.rmw.injEq,
        Op.read.injEq] at h
      tauto
  · have hle' : k < 13 := by
      by_contra h; exact hx (by simp [Exited, hcode, hpc, body]; omega)
    clear hq
    interval_cases k
    all_goals try (simp [ann] at hA; done)
    all_goals kprog hcode hpc (Picks sem B env (vals (.tid .x)) u) [A, ann, Exited, body, pre, flag ht, c1, mbCount, iter, Exits,
      runBody, TState.set, Picks, barRec, badRec, e, ini, stS, arr, wt, ldS, ex]
    -- the wait loop: its attempt and wait read the arrive's state
    all_goals exact ⟨ph1, ph1, fun _ => ⟨rfl, rfl⟩⟩

end Thread

/-- The events of a thread's complete run, by position. -/
theorem pos_recs {sem : Wr} {B : Nat} {env : Env Reg Loc} {t : Nat} {u : Val} {i k j : Nat} {x : Ev Loc}
    (h : (i, k, j, x) ∈ positions (recs sem B env t u)) :
    (t = 0 ∧ i = 2 ∧ k = 0 ∧ j = 0 ∧ x = .acc ⟨f8, .fresh c1⟩) ∨
    (i = 3 ∧ k = 0 ∧ j = 0 ∧ x = .meet (env.meet 0) { site := 3, arg := 0 } (KLaunch.lineIns 3 B (t / 32))) ∨
    (i = 3 ∧ k = 0 ∧ j = 1 ∧ x = .acc ⟨[env.meet 0], .rmw .weak .rendezvousArrive none (.arrived (t % 32))⟩) ∨
    (i = 3 ∧ k = 1 ∧ j = 0 ∧
      x = .acc ⟨[env.meet 0], .read .weak (.wait (.reached (env.peers))) (.arrived (env.peers))⟩) ∨
    (i = 3 ∧ k = 2 ∧ j = 0 ∧ x = .acc ⟨[env.bar 0], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 env.ctaSize (weight env)) none u⟩) ∨
    (i = 3 ∧ k = 3 ∧ j = 0 ∧
      x = .acc ⟨[env.bar 0], .read (.strong .acquire .cta) (.wait (.past u.phase)) (.bar ⟨[0], 0, (0, none), 0⟩)⟩) ∨
    (t = 0 ∧ i = 5 ∧ k = 0 ∧ j = 0 ∧ x = .acc ⟨s4, .write .weak 1⟩) ∨
    (t = 0 ∧ i = 6 ∧ k = 0 ∧ j = 0 ∧
      x = .acc ⟨f8, .rmw (.strong (.relaxed, sem) .cta) (.mb 1 0) (some .ret) (.mbar (MbState.fresh 1))⟩) ∨
    (t ≠ 0 ∧ i = 5 ∧ k = 0 ∧ j = 0 ∧ x = .acc ⟨f8, .read (.strong .relaxed .cta) (.test (.parity false)) ph1⟩) ∨
    (t ≠ 0 ∧ i = 5 ∧ k = 1 ∧ j = 0 ∧ x = .acc ⟨f8, .read (.strong .acquire .cta) (.wait (.parity false)) ph1⟩) ∨
    (t ≠ 0 ∧ i = 6 ∧ k = 0 ∧ j = 0 ∧ x = .acc ⟨s4, .read .weak .ret (.num 1)⟩) ∨
    (k = 0 ∧ j = 0 ∧ x = .exit) := by
  unfold recs at h
  by_cases h0 : t = 0
  · subst h0
    simp [positions, posFrom, pre, barOf, barRec, e, ini, stS, arr, ex] at h
    all_goals (casesm* _ ∨ _, _ ∧ _) <;> subst_vars <;> simp
  · simp [positions, posFrom, pre, barOf, barRec, e, wt, ldS, ex, h0] at h
    all_goals (casesm* _ ∨ _, _ ∧ _) <;> subst_vars <;> simp [h0]

/-- A thread's barrier record is its record 4. -/
theorem recs_bar {sem : Wr} {B : Nat} {env : Env Reg Loc} {t : Nat} {u : Val} :
    (recs sem B env t u)[3]? = some (barOf B env t u) := by
  unfold recs; by_cases h0 : t = 0 <;> simp [pre, h0]

/-- A complete run starts no unit. -/
theorem recs_units {sem : Wr} {B : Nat} {env : Env Reg Loc} {t : Nat} {u : Val} :
    ∀ r ∈ recs sem B env t u, r.unit = [] := by
  unfold recs pre; split_ifs <;> simp [barOf, barRec, e, ini, stS, arr, wt, ldS, ex]

/-- A thread's events: stage below 4, index below 2. -/
theorem bound_recs {sem : Wr} {B : Nat} {env : Env Reg Loc} {t : Nat} {u : Val} {i k j : Nat} {x : Ev Loc}
    (h : (i, k, j, x) ∈ positions (recs sem B env t u)) : k < 4 ∧ j < 2 := by
  rcases pos_recs h with ⟨-, -, rfl, rfl, -⟩ | ⟨-, rfl, rfl, -⟩ | ⟨-, rfl, rfl, -⟩ | ⟨-, rfl, rfl, -⟩ |
    ⟨-, rfl, rfl, -⟩ | ⟨-, rfl, rfl, -⟩ | ⟨-, -, rfl, rfl, -⟩ | ⟨-, -, rfl, rfl, -⟩ | ⟨-, -, rfl, rfl, -⟩ |
    ⟨-, -, rfl, rfl, -⟩ | ⟨-, -, rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ <;> omega

/-! ## The launch's runs -/

section Launch

variable {d : KDecoded} {B : Nat} {allocs : List Alloc} {sem : Wr} (hD : d.Is (body sem) [.tid .x] [])
  (hsh : ∀ t, ((launch B allocs).env d 0 t).bytes (.sp .shared) 8 8 (((launch B allocs).env d 0 t).window + 1024) =
    some f8 ∧ ((launch B allocs).env d 0 t).bytes (.sp .shared) 4 4 (((launch B allocs).env d 0 t).window + 1032) =
    some s4)
include hD hsh

/-- **Every thread's progress**, at its `%tid.x`. -/
theorem th_picks_progress (hB : B ≤ 1024) (u : Val) (th : Th B allocs) {s : TState Reg} {rs : List (StepOut Loc)}
    (hA : A sem ((launch B allocs).env d th.1 th.2) th.2 s rs)
    (hq : ∀ r ∈ rs, Picks sem B ((launch B allocs).env d th.1 th.2) th.2 u r)
    (hx : ¬Exited ((launch B allocs).env d th.1 th.2) s) :
    ∃ r s', Valid ((launch B allocs).env d th.1 th.2) s r s' ∧
      Picks sem B ((launch B allocs).env d th.1 th.2) th.2 u r := by
  have h0 : (th.1 : Nat) = 0 := by have := th.1.isLt; simp [KLaunch.nctas, KLaunch.line] at this; omega
  refine KLaunch.line_th (Q := fun env _ t => env.bytes (.sp .shared) 8 8 (env.window + 1024) = some f8 →
      env.bytes (.sp .shared) 4 4 (env.window + 1032) = some s4 → ∀ s rs, A sem env t s rs →
      (∀ r ∈ rs, Picks sem B env t u r) → ¬Exited env s → ∃ r s', Valid env s r s' ∧ Picks sem B env t u r)
    (fun _ _ hk _ ht hf hs s rs hA hq hx => picks_progress hk hD hf hs ht u hA hq hx)
    (by norm_num) hB th ?_ ?_ s rs hA hq hx
  · rw [h0]; exact (hsh _).1
  · rw [h0]; exact (hsh _).2

/-- **Complete runs reading what `Picks` picks exist**, for a launch the contract admits of a decode of `body sem`
placing the shared words as `text`'s: each thread's is `recs`. -/
theorem runs_exist (hℓ : (launch B allocs).Admits d) :
    ∃ runs, ((launch B allocs).prog d).Complete runs ∧
      ∀ th : Th B allocs, runs th = recs sem B ((launch B allocs).env d th.1 th.2) th.2 (Finish.barRead d B 0 [] allocs th.2) := by
  have hB := (KLaunch.line_shape hℓ).2.2.2
  have h : ∀ th : Th B allocs, ∃ rs s, Run ((launch B allocs).env d th.1 th.2)
      ((launch B allocs).env d th.1 th.2).start rs s ∧ Exited ((launch B allocs).env d th.1 th.2) s ∧
      A sem ((launch B allocs).env d th.1 th.2) th.2 s rs ∧
      ∀ r ∈ rs, Picks sem B ((launch B allocs).env d th.1 th.2) th.2 (Finish.barRead d B 0 [] allocs th.2) r :=
    fun th => (th_annot_of hD hsh hB th).exists_complete _ fun s rs hAs hq hx =>
      th_picks_progress hD hsh hB _ th hAs hq hx
  choose rs s g hx hAs hq using h
  refine ⟨rs, Prog.complete_of fun th => ⟨s th, g th, hx th⟩, fun th => ?_⟩
  -- the exited line's annotation, with what the records read
  have hpc : (s th).pc = 12 := th_exited_of hD hB th (hAs th).1 (hx th)
  obtain ⟨-, hA12⟩ := hAs th
  rw [hpc] at hA12
  simp only [ann] at hA12
  have hqs := hq th
  obtain ⟨-, ⟨h0, i, u0, w0, u, w, v, hr⟩ | ⟨h0, i, u0, w0, u, w, v, w', x, hr⟩⟩ := hA12 <;>
    rw [hr] at hqs <;>
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := (hqs (barRec _ 0 3 i u0 w0 u w) (by simp)).2.2.1 i u0 w0 u w rfl
  · obtain rfl := (hqs (arr sem v) (by simp)).2.2.2.1 v rfl
    rw [hr]; simp [recs, h0, barOf]
  · obtain ⟨rfl, rfl⟩ := (hqs (wt v w') (by simp)).2.2.2.2 v w' rfl
    have hx1 : x = .num 1 := (hqs (ldS x) (by simp)).1 s4 x rfl
    subst hx1
    rw [hr]; simp [recs, h0, barOf]

end Launch

/-! ## The execution -/

/-- A record's place in the rank: a reader's records past the barrier rank two records later, after thread 0's store
and arrive. -/
def lift (t i : Nat) : Nat := if 4 ≤ i ∧ t ≠ 0 then i + 2 else i

theorem lift_lt {t i i' : Nat} (h : i < i') : lift t i < lift t i' := by unfold lift; split_ifs <;> omega

/-- **The key**: thread `t`'s record `i` ranks as record `lift t i`; then its stage and index (below 4 and 2). -/
def key {B : Nat} {allocs : List Alloc} (t : Th B allocs) (i k j : Nat) : Nat := (lift t.2 i * 4 + k) * 2 + j

/-- **The rank** (`Real.keyRank`): by `key`, `%tid.x` (`Finish.ord`, one CTA) breaking ties; the initial values first. -/
noncomputable abbrev ρ {B : Nat} {allocs : List Alloc} (runs : Th B allocs → List (StepOut Loc)) (e : Real.Node runs) : Nat :=
  Real.keyRank runs key Finish.ord e.1

theorem s4_nodup : s4.Nodup := (List.nodup_range).map fun _ _ h => by cases h; rfl

theorem f8_not_s4 {l : Loc} (h : l ∈ f8) : l ∉ s4 := by
  simp only [f8, List.mem_map] at h; obtain ⟨j, -, rfl⟩ := h; simp [s4]

section Exec

variable {d : KDecoded} {B : Nat} {allocs : List Alloc} {runs : Th B allocs → List (StepOut Loc)} {sem : Wr}
  (hr : ∀ th : Th B allocs, runs th = recs sem B ((launch B allocs).env d th.1 th.2) th.2 (Finish.barRead d B 0 [] allocs th.2))
include hr

/-- **What an event of the runs is**: an initial value, or a thread's event at a position of its complete run. -/
theorem node_cases (e : Real.Node runs) :
    (∃ l, e = ⟨.init l, trivial⟩) ∨ ∃ t i k j x, ∃ h : Real.Good runs (.own t i k j), e = ⟨.own t i k j, h⟩ ∧
      ownAt runs t i k j = some x ∧
        (i, k, j, x) ∈ positions (recs sem B ((launch B allocs).env d t.1 t.2) t.2 (Finish.barRead d B 0 [] allocs t.2)) := by
  obtain ⟨n, h⟩ := e
  cases n with
  | init l => exact .inl ⟨l, rfl⟩
  | own t i k j =>
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 h
    exact .inr ⟨t, i, k, j, x, h, rfl, hx, by rw [← hr t]; exact ownAt_mem hx⟩
  | unit _ _ _ => exact absurd h (Real.not_unit (fun t r hm => recs_units r (hr t ▸ hm)))

/-- A thread's barrier events are in its run. -/
theorem own_bar (t : Th B allocs) (k j : Nat) :
    ownAt runs t 3 k j =
      ((barOf B ((launch B allocs).env d t.1 t.2) t.2 (Finish.barRead d B 0 [] allocs t.2)).own[k]?).bind (·[j]?) := by
  simp [ownAt, hr t, recs_bar]

/-- A thread's barrier event, as a node of the runs, with its event. -/
theorem bar_node (t : Th B allocs) (k j : Nat) {x : Ev Loc}
    (hx : ((barOf B ((launch B allocs).env d t.1 t.2) t.2 (Finish.barRead d B 0 [] allocs t.2)).own[k]?).bind (·[j]?) = some x) :
    ∃ h : Real.Good runs (.own t 3 k j),
      (Real.X ((launch B allocs).prog d) runs (ρ runs)).ev ⟨.own t 3 k j, h⟩ = .own t (t, 3) k x := by
  have h' : ownAt runs t 3 k j = some x := by rw [own_bar hr]; exact hx
  have hg : Real.Good runs (.own t 3 k j) := by simp [Real.Good, h']
  exact ⟨hg, Real.ev_own hg h'⟩

set_option quotPrecheck false in
local notation "𝕏" => Real.X ((launch B allocs).prog d) runs (ρ runs)

set_option quotPrecheck false in
local notation "rk" => Real.keyRank runs key Finish.ord

/-- The key never falls along a thread (`Real.Mono`): `lift` keeps the records' order, stage and index are below 4 and
2 (`bound_recs`). -/
theorem key_mono : Real.Mono runs key := by
  intro t i k j i' k' j' x x' hx _ hor
  have hm := ownAt_mem hx
  rw [hr t] at hm
  obtain ⟨hk, hj⟩ := bound_recs hm
  unfold key
  rcases hor with h | ⟨rfl, h⟩
  · have := lift_lt (t := t.2) h; omega
  · omega

/-- Two threads' arrivals at one word rank as their `%tid.x` (`Real.keyRank_lt`: one key, `Finish.ord`). -/
theorem arr_lt {t t' : Th B allocs} {k j : Nat} (hkj : k = 0 ∧ j = 1 ∨ k = 2 ∧ j = 0) :
    rk (.own t 3 k j) < rk (.own t' 3 k j) ↔ (t.2 : Nat) < t'.2 := by
  have hg : ∀ t : Th B allocs, Real.Good runs (.own t 3 k j) := fun t => by
    rcases hkj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Real.Good, own_bar hr, barOf, barRec]
  rw [Real.keyRank_lt (hg t) (hg t')]
  simp [key, lift, Finish.ord, Finish.slot, KLaunch.line_cta t.1, KLaunch.line_cta t'.1]

/-- No event is a `fence.sc`. -/
theorem no_sc : ∀ e, ¬(𝕏).ScFence e := by
  rintro e ⟨t, r, k, sc, hf⟩
  rcases node_cases hr e with ⟨l, rfl⟩ | ⟨t', i, k', j, x, h, rfl, hx, hm⟩
  · cases hf
  rw [Real.ev_own h hx] at hf
  simp only [Event.own.injEq] at hf
  obtain ⟨-, -, -, rfl⟩ := hf
  simpa using pos_recs hm

/-- **Every wait answers**: each warp wait reads every lane's arrival, each barrier wait phase 0 completed, each reader's
wait the arrive's state, past phase 0. -/
theorem exit_conds : (𝕏).WaitsSatisfied := by
  intro r a ha hbl
  rcases node_cases hr r with ⟨l, rfl⟩ | ⟨t, i, k, j, x, h, rfl, hx, hm⟩
  · cases ha
  have hev := Real.ev_own (P := (launch B allocs).prog d) (ρ := ρ runs) h hx
  obtain ⟨-, -, hsz⟩ := env_words (d := d) t
  rcases pos_recs hm with ⟨-, -, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ |
    ⟨-, -, -, rfl⟩ | ⟨-, -, -, -, rfl⟩ | ⟨-, -, -, -, rfl⟩ | ⟨-, -, -, -, rfl⟩ | ⟨-, -, -, -, rfl⟩ |
    ⟨-, -, -, -, rfl⟩ | ⟨-, -, rfl⟩ <;>
    simp [Exec.acc?, hev] at ha <;> subst ha <;>
    simp [Op.blocks, Op.answers, Cond.eval, hsz, ph1, MbState.step, MbState.fresh, Finish.barRead, Val.phase, BarState.phase] at hbl ⊢

/-- **The runs meet their instances** (`Prog.Met`): warp `w`'s instance holds the offer of each lane the launch holds
there, the barrier's line. -/
theorem met : ((launch B allocs).prog d).Met runs := by
  intro t i k j l x y hx q o
  have hm := ownAt_mem hx
  rw [hr t] at hm
  obtain ⟨hw1, -, -⟩ := env_words (d := d) t
  rcases pos_recs hm with ⟨-, -, -, -, h'⟩ | ⟨rfl, rfl, rfl, h'⟩ | ⟨-, -, -, h'⟩ | ⟨-, -, -, h'⟩ | ⟨-, -, -, h'⟩ |
    ⟨-, -, -, h'⟩ | ⟨-, -, -, -, h'⟩ | ⟨-, -, -, -, h'⟩ | ⟨-, -, -, -, h'⟩ | ⟨-, -, -, -, h'⟩ |
    ⟨-, -, -, -, h'⟩ | ⟨-, -, h'⟩
  all_goals try (cases h'; done)
  rw [hw1] at h'
  obtain ⟨rfl, rfl, rfl⟩ := Ev.meet.inj h'
  constructor
  · intro hq
    simp only [KLaunch.lineIns] at hq
    split at hq
    · rename_i hlt
      obtain rfl := Option.some.inj hq
      have h32 : ((KLaunch.th B 0 [] allocs (32 * (t.2 / 32) + q) hlt).2 : Nat) / 32 = t.2 / 32 := by
        simp only [KLaunch.th]; omega
      refine ⟨KLaunch.th B 0 [] allocs (32 * (t.2 / 32) + q) hlt, 3, 0, 0,
        KLaunch.lineIns 3 B ((KLaunch.th B 0 [] allocs (32 * (t.2 / 32) + q) hlt).2 / 32), ?_, ?_⟩
      · rw [own_bar hr]
        simp [barOf, barRec, (env_words (d := d) (KLaunch.th B 0 [] allocs (32 * (t.2 / 32) + q) hlt)).1, h32]
      · simp [KLaunch.prog, Env.lane, KLaunch.env, Front.threadEnv, KLaunch.th, Fin.ext_iff]
    · cases hq
  · rintro ⟨t', i', k', j', y', hx', hl⟩
    have hm' := ownAt_mem hx'
    rw [hr t'] at hm'
    obtain ⟨hw1', -, -⟩ := env_words (d := d) t'
    rcases pos_recs hm' with ⟨-, -, -, -, h''⟩ | ⟨rfl, rfl, rfl, h''⟩ | ⟨-, -, -, h''⟩ | ⟨-, -, -, h''⟩ |
      ⟨-, -, -, h''⟩ | ⟨-, -, -, h''⟩ | ⟨-, -, -, -, h''⟩ | ⟨-, -, -, -, h''⟩ | ⟨-, -, -, -, h''⟩ |
      ⟨-, -, -, -, h''⟩ | ⟨-, -, -, -, h''⟩ | ⟨-, -, h''⟩
    all_goals try (cases h''; done)
    rw [hw1'] at h''
    obtain ⟨h1, rfl, rfl⟩ := Ev.meet.inj h''
    simp only [Loc.meet.injEq] at h1
    have hlane : (t'.2 : Nat) % 32 = q := by simpa [KLaunch.prog, Env.lane, KLaunch.env, Front.threadEnv, Fin.ext_iff] using hl
    have := KLaunch.tid_lt t'.2
    simp only [KLaunch.lineIns]; rw [ite_eq_left_iff.2 fun h => absurd (by omega) h]

/-- **What writes**: an initial value, thread 0's init, a warp arrival, a barrier arrival, thread 0's store and arrive. -/
theorem write_cases {w : Real.Node runs} (hw : (𝕏).Writes w) :
    (∃ l, w = ⟨.init l, trivial⟩) ∨ ∃ t i k j x, ∃ h : Real.Good runs (.own t i k j), w = ⟨.own t i k j, h⟩ ∧
      (𝕏).ev ⟨.own t i k j, h⟩ = .own t (t, i) k x ∧
      (((t.2 : Nat) = 0 ∧ i = 2 ∧ k = 0 ∧ j = 0 ∧ x = .acc ⟨f8, .fresh c1⟩) ∨
       (i = 3 ∧ k = 0 ∧ j = 1 ∧ x = .acc ⟨[W t], .rmw .weak .rendezvousArrive none (.arrived (t.2 % 32))⟩) ∨
       (i = 3 ∧ k = 2 ∧ j = 0 ∧ x = .acc ⟨[R], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 (32 * ((B + 31) / 32))
         (weight ((launch B allocs).env d t.1 t.2))) none (Finish.barRead d B 0 [] allocs t.2)⟩) ∨
       ((t.2 : Nat) = 0 ∧ i = 5 ∧ k = 0 ∧ j = 0 ∧ x = .acc ⟨s4, .write .weak 1⟩) ∨
       ((t.2 : Nat) = 0 ∧ i = 6 ∧ k = 0 ∧ j = 0 ∧
         x = .acc ⟨f8, .rmw (.strong (.relaxed, sem) .cta) (.mb 1 0) (some .ret) (.mbar (MbState.fresh 1))⟩)) := by
  rcases node_cases hr w with ⟨l, rfl⟩ | ⟨t, i, k, j, x, h, rfl, hx, hm⟩
  · exact .inl ⟨l, rfl⟩
  have hev := Real.ev_own (P := (launch B allocs).prog d) (ρ := ρ runs) h hx
  obtain ⟨hw1, hw2, hsz⟩ := env_words (d := d) t
  refine .inr ⟨t, i, k, j, x, h, rfl, hev, ?_⟩
  rcases pos_recs hm with h' | ⟨-, -, -, rfl⟩ | h' | ⟨-, -, -, rfl⟩ | h' | ⟨-, -, -, rfl⟩ | h' | h' |
    ⟨-, -, -, -, rfl⟩ | ⟨-, -, -, -, rfl⟩ | ⟨-, -, -, -, rfl⟩ | ⟨-, -, rfl⟩
  all_goals try (simp [Exec.Writes, Exec.acc?, hev, Op.writes] at hw; done)
  · exact .inl h'
  · rw [hw1] at h'; exact .inr (.inl h')
  · rw [hw2, hsz] at h'; exact .inr (.inr (.inl h'))
  · exact .inr (.inr (.inr (.inl h')))
  · exact .inr (.inr (.inr (.inr h')))

/-- Every thread's barrier arrival writes the barrier's word. -/
theorem arr_R (t : Th B allocs) :
    ∃ w, (𝕏).Writes w ∧ (𝕏).In w R ∧ ρ runs w = rk (.own t 3 2 0) := by
  obtain ⟨-, hw2, -⟩ := env_words (d := d) t
  obtain ⟨hg, hev⟩ := bar_node hr t 2 0 (x := .acc ⟨[((launch B allocs).env d t.1 t.2).bar 0], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 ((launch B allocs).env d t.1 t.2).ctaSize (weight ((launch B allocs).env d t.1 t.2))) none (Finish.barRead d B 0 [] allocs t.2)⟩) (by simp [barOf, barRec])
  exact ⟨⟨.own t 3 2 0, hg⟩, by simp [Exec.Writes, Exec.acc?, hev, Op.writes],
    by simp [Exec.In, Exec.fp, hev, Ev.fp, hw2], rfl⟩

/-- Every thread's warp arrival writes its warp's word. -/
theorem arr_W (t : Th B allocs) :
    ∃ w, (𝕏).Writes w ∧ (𝕏).In w (W t) ∧ ρ runs w = rk (.own t 3 0 1) := by
  obtain ⟨hw1, -, -⟩ := env_words (d := d) t
  obtain ⟨hg, hev⟩ := bar_node hr t 0 1 (x := .acc ⟨[((launch B allocs).env d t.1 t.2).meet 0], .rmw .weak .rendezvousArrive none (.arrived (t.2 % 32))⟩) (by simp [barOf, barRec])
  exact ⟨⟨.own t 3 0 1, hg⟩, by simp [Exec.Writes, Exec.acc?, hev, Op.writes],
    by simp [Exec.In, Exec.fp, hev, Ev.fp, hw1], rfl⟩

/-- **The barrier word's source** (`Real.rf_last`): a read of it reads its initial value, where no barrier arrival
ranks before it, or the barrier arrival ranked last before it, which holds the next thread's state (`Finish.bar_next`). -/
theorem src_R {w r : Real.Node runs} (hrf : (𝕏).rf w R r) :
    ((∀ t : Th B allocs, True → ¬rk (.own t 3 2 0) < ρ runs r) ∧ (𝕏).wv w = .bar ⟨[], 0, (0, none), 0⟩) ∨
    ∃ t : Th B allocs, True ∧ rk (.own t 3 2 0) < ρ runs r ∧
      (∀ t' : Th B allocs, True → rk (.own t' 3 2 0) < ρ runs r → rk (.own t' 3 2 0) ≤ rk (.own t 3 2 0)) ∧
      (𝕏).wv w = if (t.2 : Nat) + 1 = B then .bar ⟨[0], 0, (0, none), 0⟩ else Finish.barRead d B 0 [] allocs (t.2 + 1) := by
  refine Real.rf_last hrf rfl (by simp [Exec.wv, Real.X, Real.On, Real.G0, Real.ev, KLaunch.prog, KLaunch.init, Loc.init, Exec.acc?])
    (fun w' hw' hl' hi' => ?_) fun t _ => ⟨by simp only [Real.keyRank]; omega, arr_R hr t⟩
  rcases write_cases hr hw' with ⟨l, rfl⟩ | ⟨t, i, k, j, x, h, rfl, hev, hc⟩
  · exact absurd ⟨_, _, rfl⟩ hi'
  rcases hc with ⟨-, -, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨-, -, -, -, rfl⟩ | ⟨-, -, -, -, rfl⟩
  · simp [Exec.In, Exec.fp, hev, Ev.fp, f8] at hl'
  · simp [Exec.In, Exec.fp, hev, Ev.fp] at hl'
  · exact ⟨t, trivial, rfl, by simp only [Exec.wv, hev, Finish.bar_next, Option.getD_some, Exec.acc?, Op.mapR]⟩
  · simp [Exec.In, Exec.fp, hev, Ev.fp, s4] at hl'
  · simp [Exec.In, Exec.fp, hev, Ev.fp, f8] at hl'

/-- **A warp word's source** (`Real.rf_last`): a read of it reads its initial value, where no arrival of the warp ranks
before it, or the warp's arrival ranked last before it, which holds its lane's count. -/
theorem src_W {t₀ : Th B allocs} {w r : Real.Node runs} (hrf : (𝕏).rf w (W t₀) r) :
    ((∀ t : Th B allocs, (t.2 : Nat) / 32 = t₀.2 / 32 → ¬rk (.own t 3 0 1) < ρ runs r) ∧ (𝕏).wv w = .arrived 0) ∨
    ∃ t : Th B allocs, (t.2 : Nat) / 32 = t₀.2 / 32 ∧ rk (.own t 3 0 1) < ρ runs r ∧
      (∀ t' : Th B allocs, (t'.2 : Nat) / 32 = t₀.2 / 32 → rk (.own t' 3 0 1) < ρ runs r →
        rk (.own t' 3 0 1) ≤ rk (.own t 3 0 1)) ∧
      (𝕏).wv w = .arrived (t.2 % 32 + 1) := by
  refine Real.rf_last hrf rfl (by simp [Exec.wv, Real.X, Real.On, Real.G0, Real.ev, KLaunch.prog, KLaunch.init, Loc.init, Exec.acc?])
    (fun w' hw' hl' hi' => ?_) fun t h32 => ⟨by simp only [Real.keyRank]; omega, ?_⟩
  · rcases write_cases hr hw' with ⟨l, rfl⟩ | ⟨t, i, k, j, x, h, rfl, hev, hc⟩
    · exact absurd ⟨_, _, rfl⟩ hi'
    rcases hc with ⟨-, -, -, -, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨-, -, -, rfl⟩ | ⟨-, -, -, -, rfl⟩ | ⟨-, -, -, -, rfl⟩
    · simp [Exec.In, Exec.fp, hev, Ev.fp, f8] at hl'
    · exact ⟨t, (by simpa [Exec.In, Exec.fp, hev, Ev.fp, W] using hl' : (t₀.2 : Nat) / 32 = t.2 / 32).symm,
        rfl, by simp [Exec.wv, hev, Upd.eval, Exec.acc?]⟩
    · simp [Exec.In, Exec.fp, hev, Ev.fp, W] at hl'
    · simp [Exec.In, Exec.fp, hev, Ev.fp, s4] at hl'
    · simp [Exec.In, Exec.fp, hev, Ev.fp, f8] at hl'
  · obtain ⟨w', hw', hl', hρ⟩ := arr_W hr t
    exact ⟨w', hw', by rwa [show W t = W t₀ by simp [W, h32]] at hl', hρ⟩

/-- `flag`'s writes rank first (its initial bytes), at thread 0's init, or at its arrive. -/
theorem f8_rank {t0 : Th B allocs} (ht0 : (t0.2 : Nat) = 0) {w : Real.Node runs} {l : Loc} (hw : (𝕏).Writes w)
    (hl : (𝕏).In w l) (h8 : l ∈ f8) : ρ runs w = 0 ∨ ρ runs w = rk (.own t0 2 0 0) ∨ ρ runs w = rk (.own t0 6 0 0) := by
  rcases write_cases hr hw with ⟨l', rfl⟩ | ⟨t, i, k, j, x, h, rfl, hev, hc⟩
  · exact .inl rfl
  rcases hc with ⟨h0, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨h0, rfl, rfl, rfl, rfl⟩ |
    ⟨h0, rfl, rfl, rfl, rfl⟩
  · obtain rfl := KLaunch.line_th_eq (h0.trans ht0.symm); exact .inr (.inl rfl)
  · simp [Exec.In, Exec.fp, hev, Ev.fp] at hl; subst hl; simp [f8] at h8
  · simp [Exec.In, Exec.fp, hev, Ev.fp] at hl; subst hl; simp [f8] at h8
  · exact absurd (by simpa [Exec.In, Exec.fp, hev, Ev.fp] using hl) (f8_not_s4 h8)
  · obtain rfl := KLaunch.line_th_eq (h0.trans ht0.symm); exact .inr (.inr rfl)

/-- `slot`'s writes rank first (its initial bytes) or at thread 0's store. -/
theorem s4_rank {t0 : Th B allocs} (ht0 : (t0.2 : Nat) = 0) {w : Real.Node runs} {l : Loc} (hw : (𝕏).Writes w)
    (hl : (𝕏).In w l) (h4 : l ∈ s4) : ρ runs w = 0 ∨ ρ runs w = rk (.own t0 5 0 0) := by
  rcases write_cases hr hw with ⟨l', rfl⟩ | ⟨t, i, k, j, x, h, rfl, hev, hc⟩
  · exact .inl rfl
  rcases hc with ⟨h0, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨h0, rfl, rfl, rfl, rfl⟩ |
    ⟨h0, rfl, rfl, rfl, rfl⟩
  · exact absurd h4 (f8_not_s4 (by simpa [Exec.In, Exec.fp, hev, Ev.fp] using hl))
  · simp [Exec.In, Exec.fp, hev, Ev.fp] at hl; subst hl; simp [s4] at h4
  · simp [Exec.In, Exec.fp, hev, Ev.fp] at hl; subst hl; simp [s4] at h4
  · obtain rfl := KLaunch.line_th_eq (h0.trans ht0.symm); exact .inr rfl
  · exact absurd h4 (f8_not_s4 (by simpa [Exec.In, Exec.fp, hev, Ev.fp] using hl))

/-- **Every read returns what its sources wrote**: each arrival what its word's arrivals ranked before it left, each
barrier wait the final count or the completed phase, thread 0's arrive its init's fresh state, each reader's attempt and wait the arrive's
state and its load thread 0's 1. -/
theorem returns :
    ∀ r, (𝕏).Reads r → ¬(𝕏).IsInit r → (𝕏).Returns (fun w l => (𝕏).rf w l r) ((𝕏).fp r) ((𝕏).rv r) := by
  intro r hrd hi
  have htot := Real.rf_total (P := (launch B allocs).prog d) (ρ := ρ runs) (fun _ => rfl) Real.keyRank_pos
  rcases node_cases hr r with ⟨l, rfl⟩ | ⟨t, i, k, j, x, h, rfl, hx, hm⟩
  · exact absurd ⟨l, _, rfl⟩ hi
  have hev := Real.ev_own (P := (launch B allocs).prog d) (ρ := ρ runs) h hx
  obtain ⟨hw1, hw2, hsz⟩ := env_words (d := d) t
  have ht := KLaunch.tid_lt t.2
  -- a read of a word every source of which holds `v`
  have hword : ∀ (l : Loc) (v : Val), v.obj = true → (𝕏).fp ⟨.own t i k j, h⟩ = [l] →
      (𝕏).rv ⟨.own t i k j, h⟩ = v → (∀ w, (𝕏).rf w l ⟨.own t i k j, h⟩ → (𝕏).wv w = v) →
      (𝕏).Returns (fun w l => (𝕏).rf w l ⟨.own t i k j, h⟩) ((𝕏).fp ⟨.own t i k j, h⟩) ((𝕏).rv ⟨.own t i k j, h⟩) := by
    intro l v hv hfp hrv hsrc
    have hl : (𝕏).In ⟨.own t i k j, h⟩ l := by simp [Exec.In, hfp]
    rw [hrv]
    refine Finish.returns_obj (fun w l' hrf => ?_) hv (htot _ l hrd hi hl)
    have hl' : l' = l := by
      have : (𝕏).In ⟨.own t i k j, h⟩ l' := hrf.2.2.1; simpa [Exec.In, hfp] using this
    subst hl'; exact hsrc w hrf
  -- thread 0's init, store and arrive
  obtain ⟨t0, ht0⟩ : ∃ t0 : Th B allocs, (t0.2 : Nat) = 0 := ⟨KLaunch.th B 0 [] allocs 0 (by omega), rfl⟩
  have hin0 : ownAt runs t0 2 0 0 = some (.acc ⟨f8, .fresh c1⟩) := by simp [ownAt, hr, recs, pre, ini, ht0]
  have hst0 : ownAt runs t0 5 0 0 = some (.acc ⟨s4, .write .weak 1⟩) := by simp [ownAt, hr, recs, pre, stS, ht0]
  have har0 : ownAt runs t0 6 0 0 = some (.acc ⟨f8, .rmw (.strong (.relaxed, sem) .cta) (.mb 1 0) (some .ret) (.mbar (MbState.fresh 1))⟩) := by simp [ownAt, hr, recs, pre, arr, ht0]
  have hgi : Real.Good runs (.own t0 2 0 0) := by simp [Real.Good, hin0]
  have hgs : Real.Good runs (.own t0 5 0 0) := by simp [Real.Good, hst0]
  have hga : Real.Good runs (.own t0 6 0 0) := by simp [Real.Good, har0]
  have hevi := Real.ev_own (P := (launch B allocs).prog d) (ρ := ρ runs) hgi hin0
  have hevs := Real.ev_own (P := (launch B allocs).prog d) (ρ := ρ runs) hgs hst0
  have heva := Real.ev_own (P := (launch B allocs).prog d) (ρ := ρ runs) hga har0
  have h37 : rk (.own t0 2 0 0) < rk (.own t0 6 0 0) := (Real.keyRank_lt hgi hga).2 (.inl (by simp [key, lift, ht0]))
  have h7 : ∀ n, (n = 0 ∨ n = rk (.own t0 2 0 0) ∨ n = rk (.own t0 6 0 0)) → n ≤ rk (.own t0 6 0 0) := fun n hn => by
    rcases hn with rfl | rfl | rfl
    exacts [Nat.zero_le _, h37.le, le_rfl]
  -- a read of `flag` ranked after the arrive reads the arrive's state, after the init and before the arrive the init's
  have hflag : ∀ (w₀ : Real.Node runs) (v : Val), (𝕏).Writes w₀ → (𝕏).fp w₀ = f8 → (𝕏).wv w₀ = v → v.obj = true →
      ρ runs w₀ < ρ runs ⟨.own t i k j, h⟩ →
      (∀ n, (n = 0 ∨ n = rk (.own t0 2 0 0) ∨ n = rk (.own t0 6 0 0)) → n < ρ runs ⟨.own t i k j, h⟩ → n ≤ ρ runs w₀) →
      (𝕏).fp ⟨.own t i k j, h⟩ = f8 → (𝕏).rv ⟨.own t i k j, h⟩ = v →
      (𝕏).Returns (fun w l => (𝕏).rf w l ⟨.own t i k j, h⟩) ((𝕏).fp ⟨.own t i k j, h⟩) ((𝕏).rv ⟨.own t i k j, h⟩) := by
    intro w₀ v hw₀ hfp₀ hwv hv hlt hmax hfp hrv
    rw [hrv]
    refine Finish.returns_obj (l₀ := .byte "flag" (some (0, none)) 0) (fun w l hrf => ?_) hv
      (htot _ _ hrd hi (by simp [Exec.In, hfp, f8]))
    have hl8 : l ∈ f8 := by
      have : (𝕏).In ⟨.own t i k j, h⟩ l := hrf.2.2.1; simpa [Exec.In, hfp] using this
    obtain rfl := Real.rf_eq (Real.keyRank_ne Finish.ord_inj) hrf hw₀ (by simp [Exec.In, hfp₀, hl8]) hlt
      fun w' hw' hl' hlt' => hmax _ (f8_rank hr ht0 hw' hl' hl8) hlt'
    exact hwv
  rcases pos_recs hm with ⟨h0, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨h0, rfl, rfl, rfl, rfl⟩ | ⟨h0, rfl, rfl, rfl, rfl⟩ |
    ⟨h0, rfl, rfl, rfl, rfl⟩ | ⟨h0, rfl, rfl, rfl, rfl⟩ | ⟨h0, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  all_goals try (simp [Exec.Reads, Exec.acc?, hev, Op.reads] at hrd; done)
  · -- a warp arrival: its lane's count
    refine hword (W t) (.arrived (t.2 % 32)) rfl (by simp [Exec.fp, hev, Ev.fp, hw1]) (by simp [Exec.rv, hev, Op.rv?, Exec.acc?])
      fun w hrf => ?_
    obtain ⟨p, hp⟩ : ∃ p : Th B allocs, (p.2 : Nat) = t.2 - 1 := ⟨KLaunch.th B 0 [] allocs (t.2 - 1) (by omega), rfl⟩
    have hpt := arr_lt hr (t := p) (t' := t) (.inl ⟨rfl, rfl⟩)
    rcases src_W hr hrf with ⟨hno, hwv⟩ | ⟨t', h32, hlt, hmax, hwv⟩ <;> rw [hwv] <;> refine congrArg Val.arrived ?_
    · by_contra hne
      exact hno p (by omega) (hpt.2 (by omega))
    · have h1 := (arr_lt hr (.inl ⟨rfl, rfl⟩)).1 hlt
      have h2 := Nat.not_lt.2 (hmax p (by omega) (hpt.2 (by omega)))
      rw [arr_lt hr (.inl ⟨rfl, rfl⟩)] at h2
      omega
  · -- a warp wait: every lane's arrival, its last lane's ranked before it
    have hpe := KLaunch.line_peers (d := d) t.1 t.2
    refine hword (W t) (.arrived (((launch B allocs).env d t.1 t.2).peers)) rfl
      (by simp [Exec.fp, hev, Ev.fp, hw1]) (by simp [Exec.rv, hev, Op.rv?, Exec.acc?]) fun w hrf => ?_
    obtain ⟨m, hm⟩ : ∃ m : Th B allocs, (m.2 : Nat) = min B (t.2 / 32 * 32 + 32) - 1 :=
      ⟨KLaunch.th B 0 [] allocs (min B (t.2 / 32 * 32 + 32) - 1) (by omega), rfl⟩
    have hlt : rk (.own m 3 0 1) < rk (.own t 3 1 0) :=
      (Real.keyRank_lt (by simp [Real.Good, own_bar hr, barOf, barRec]) h).2 (.inl (by simp [key, lift]))
    rcases src_W hr hrf with ⟨hno, hwv⟩ | ⟨t', h32, -, hmax, hwv⟩
    · exact (hno m (by omega) hlt).elim
    · have h2 := Nat.not_lt.2 (hmax m (by omega) hlt)
      rw [arr_lt hr (.inl ⟨rfl, rfl⟩)] at h2
      have := KLaunch.tid_lt t'.2
      rw [hwv, hpe]; refine congrArg Val.arrived ?_; omega
  · -- a barrier arrival: the state the arrivals ranked before it left
    refine hword R (Finish.barRead d B 0 [] allocs t.2) rfl (by simp [Exec.fp, hev, Ev.fp, hw2]) (by simp [Exec.rv, hev, Op.rv?, Exec.acc?])
      fun w hrf => ?_
    obtain ⟨p, hp⟩ : ∃ p : Th B allocs, (p.2 : Nat) = t.2 - 1 := ⟨KLaunch.th B 0 [] allocs (t.2 - 1) (by omega), rfl⟩
    have hpt := arr_lt hr (t := p) (t' := t) (.inr ⟨rfl, rfl⟩)
    rcases src_R hr hrf with ⟨hno, hwv⟩ | ⟨t', -, hlt, hmax, hwv⟩ <;> rw [hwv]
    · by_cases h0 : (t.2 : Nat) = 0
      · simp [Finish.barRead, h0]
      · exact (hno p trivial (hpt.2 (by omega))).elim
    · have h1 := (arr_lt hr (.inr ⟨rfl, rfl⟩)).1 hlt
      have h2 := Nat.not_lt.2 (hmax p trivial (hpt.2 (by omega)))
      rw [arr_lt hr (.inr ⟨rfl, rfl⟩)] at h2
      rw [if_neg (by omega), show (t'.2 : Nat) + 1 = t.2 by omega]
  · -- a barrier wait: phase 0 completed, by every thread's arrival, the last thread's ranked before it
    refine hword R (.bar ⟨[0], 0, (0, none), 0⟩) rfl (by simp [Exec.fp, hev, Ev.fp, hw2]) (by simp [Exec.rv, hev, Op.rv?, Exec.acc?])
      fun w hrf => ?_
    obtain ⟨m, hm⟩ : ∃ m : Th B allocs, (m.2 : Nat) = B - 1 := ⟨KLaunch.th B 0 [] allocs (B - 1) (by omega), rfl⟩
    have hlt : rk (.own m 3 2 0) < rk (.own t 3 3 0) :=
      (Real.keyRank_lt (by simp [Real.Good, own_bar hr, barOf, barRec]) h).2 (.inl (by simp [key, lift]))
    rcases src_R hr hrf with ⟨hno, hwv⟩ | ⟨t', -, -, hmax, hwv⟩
    · exact (hno m trivial hlt).elim
    · have h2 := Nat.not_lt.2 (hmax m trivial hlt)
      rw [arr_lt hr (.inr ⟨rfl, rfl⟩)] at h2
      have := KLaunch.tid_lt t'.2
      rw [hwv, if_pos (by omega)]
  · -- thread 0's arrive: its init's fresh state
    obtain rfl : t = t0 := KLaunch.line_th_eq (h0.trans ht0.symm)
    refine hflag ⟨.own t 2 0 0, hgi⟩ (.mbar (MbState.fresh 1)) (by simp [Exec.Writes, Exec.acc?, hevi, Op.writes])
      (by simp [Exec.fp, hevi, Ev.fp]) (by simp [Exec.wv, hevi, c1, Exec.acc?]) rfl h37
      (fun n hn hlt => by rcases hn with rfl | rfl | rfl; exacts [Nat.zero_le _, le_rfl, absurd hlt (lt_irrefl _)])
      (by simp [Exec.fp, hev, Ev.fp]) (by simp [Exec.rv, hev, Op.rv?, Exec.acc?])
  · -- a reader's first attempt: the arrive's state
    refine hflag ⟨.own t0 6 0 0, hga⟩ ph1 (by simp [Exec.Writes, Exec.acc?, heva, Op.writes])
      (by simp [Exec.fp, heva, Ev.fp])
      (by simp [Exec.wv, heva, ph1, Upd.eval, Upd.mbStep, MbState.fresh, c1, MbState.txOk, Exec.acc?]) rfl
      ((Real.keyRank_lt hga h).2 (.inl (by simp [key, lift, ht0, h0]))) (fun n hn _ => h7 n hn)
      (by simp [Exec.fp, hev, Ev.fp]) (by simp [Exec.rv, hev, Op.rv?, Exec.acc?])
  · -- a reader's wait: the arrive's state
    refine hflag ⟨.own t0 6 0 0, hga⟩ ph1 (by simp [Exec.Writes, Exec.acc?, heva, Op.writes])
      (by simp [Exec.fp, heva, Ev.fp])
      (by simp [Exec.wv, heva, ph1, Upd.eval, Upd.mbStep, MbState.fresh, c1, MbState.txOk, Exec.acc?]) rfl
      ((Real.keyRank_lt hga h).2 (.inl (by simp [key, lift, ht0, h0]))) (fun n hn _ => h7 n hn)
      (by simp [Exec.fp, hev, Ev.fp]) (by simp [Exec.rv, hev, Op.rv?, Exec.acc?])
  · -- a reader's load: thread 0's store
    have hfp : (𝕏).fp ⟨.own t 6 0 0, h⟩ = s4 := by simp [Exec.fp, hev, Ev.fp]
    rw [show (𝕏).rv ⟨.own t 6 0 0, h⟩ = .num 1 by simp [Exec.rv, hev, Op.rv?, Exec.acc?], hfp]
    refine Real.returns_all (fun w l hrf => ?_) s4_nodup
      (by rw [width_sum (k := 8) fun l hl => by simp only [s4, List.mem_map] at hl; obtain ⟨_, _, rfl⟩ := hl; rfl]; simp [s4])
    suffices hw : w = ⟨.own t0 5 0 0, hgs⟩ by rw [hw]; simp [Exec.fp, hevs, Ev.fp, Exec.wv, Exec.acc?]
    have hl4 : l ∈ s4 := by
      have : (𝕏).In ⟨.own t 6 0 0, h⟩ l := hrf.2.2.1; simpa [Exec.In, hfp] using this
    exact Real.rf_eq (Real.keyRank_ne Finish.ord_inj) hrf (by simp [Exec.Writes, Exec.acc?, hevs, Op.writes])
      (by simp [Exec.In, Exec.fp, hevs, Ev.fp, hl4]) ((Real.keyRank_lt hgs h).2 (.inl (by simp [key, lift, ht0, h0])))
      fun w' hw' hl' _ => (s4_rank hr ht0 hw' hl' hl4).elim (fun h' => h'.trans_le (Nat.zero_le _)) Eq.le

/-- **The hand-off's execution is admitted** (`Real.admitted`). -/
theorem exec_admitted : (𝕏).Admitted :=
  Real.admitted (fun _ => rfl) Real.keyRank_pos (Real.keyRank_ne Finish.ord_inj) (Real.keyRank_po (key_mono hr))
    (Real.units_none fun t r hm => recs_units r (hr t ▸ hm)) (no_sc hr) (exit_conds hr) (returns hr)

end Exec

/-- A one-CTA 1-D launch of the hand-off that the front end admits. -/
def Contract (ℓ : KLaunch) (d : KDecoded) : Prop :=
  ∃ B allocs, ℓ = launch B allocs ∧ ℓ.Admits d

section Real

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {B : Nat} {allocs : List Alloc}
include hd

/-- **Every reader loads thread 0's 1**, for every launch the contract admits: in every admitted execution of complete
runs, every thread `t` whose `%tid.x` is not 0 has a load of `slot` (its record 6) that returns 1, thread 0's store
(`output`). -/
theorem delivers (hℓ : (launch B allocs).Admits d) :
    ∀ runs, ((launch B allocs).prog d).Complete runs → ∀ (E : Type) (X : Exec (ids (Th B allocs) Nat Nat Loc) E),
      ((launch B allocs).prog d).Executes runs X → X.Admitted → ∀ t : Th B allocs, (t.2 : Nat) ≠ 0 →
      ∃ ld, X.ev ld = .own t (t, 6) 0 (.acc ⟨s4, .read .weak .ret (.num 1)⟩) :=
  fun _ hc _ _ hx hadm t ht => output hd hℓ hc hx hadm t ht

end Real

/-- **The kernel's claim** (`KernelClaim`): the PTX decodes, the contract admits a launch (one CTA of 32 threads, no
allocation), and every launch it admits is safe (`safe`) and has a complete admitted execution
(`Realizable.of_safe`). -/
theorem claim : KernelClaim text Contract := by
  cases hd : decodeKernelText text with
  | error => have h := decoded_ext; rw [hd] at h; cases h
  | ok d =>
    have hD := KDecoded.is_of decoded hd
    have hdirs := KDecoded.dirs_of (by native_decide : (decodeKernelText text).toOption.map (·.dirs) = some []) hd
    refine ⟨d, hd, KDecoded.unfused_of (by native_decide) hd, ⟨_, 32, [], rfl, ?_⟩, fun _ ⟨_, _, h, hℓ⟩ => ?_⟩
    · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, KLaunch.single rfl hD.peers ?_⟩ <;>
        simp [KLaunch.line, hD.params, hdirs]
      decide
    · subst h
      have hs := safe hd hℓ
      exact ⟨hs, Realizable.of_safe hd hs decoded rfl⟩

#print axioms claim

end Lachesis.MbHandoff
