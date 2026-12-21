import Proofs.Small.MbHandoff.Theorem
import Tests.Racer

/-!
# The mbarrier hand-off's `.relaxed` twin

`Kernel.lean`'s kernel with its arrive `.relaxed` instead of `.release` (`textRelaxed`): the readers' acquiring wait
then reads an arrive that releases nothing, so nothing orders thread 0's store of `slot` before a reader's load of it.
The twin is bad by a race (S:7116–7119) between that store and load, in an admitted execution of complete runs.

**Here**: the twin's text decodes to `MbHandoff.body .relaxed`, line 7's arrive `.relaxed` (`decodedRelaxed`, one
`native_decide`), its variables where `MbHandoff`'s are (`decodedRelaxed_s`). Causality out of an event stays in a set
that base causality leaves only into itself, with no unit's event and no `mbarrier.init` in it and no restricted fence
and no `tcgen05` event in the execution (`plain`), unless the event is observed (`cause_out`, `not_cause_out`, the
forward counterpart of `Racer.cause_into`). **The race** (`relaxed_race`): in `Theorem.lean`'s execution (`Real.X` at its rank `ρ`, admitted,
`exec_admitted`) of runs whose arrive is `.relaxed` (`recs .relaxed`), thread 0's store of `slot` and thread 1's load of
it race: nothing from the store on in thread 0 releases (the arrive is `.relaxed`; `bedge_tail`) and only a reader's
load, weak and in another thread, reads the weak store; nothing from the load on releases and nothing reads from a load.

**The twin is bad** (`relaxed_bad`, in `BarHandoffTwins.nobar_bad`'s form), for every launch of more than one thread
the contract admits: such runs are complete runs of the twin's code (`runs_exist` at `.relaxed`: `MbHandoff`'s `body`,
`arr` and `ann` take the arrive's `.sem`, one annotation for both texts) meeting their instances (`met`).
-/

namespace Lachesis.MbHandoff

open Lachesis Lachesis.Front Lachesis.Exec

set_option linter.unusedSectionVars false

/-- The twin's text: the arrive `.relaxed`. -/
def textRelaxed : String := ".version 9.0
.target sm_90
.address_size 64

.visible .entry mbar_handoff()
{
    .reg .pred %reader, %ready;
    .reg .b64 %token;
    .reg .b32 %id, %value;
    .shared .align 8 .b64 flag;
    .shared .align 4 .u32 slot;

    mov.u32 %id, %tid.x;
    setp.ne.u32 %reader, %id, 0;
    @!%reader mbarrier.init.shared::cta.b64 [flag], 1;
    bar.sync 0;
    @%reader bra READ;
    st.shared.u32 [slot], 1;
    mbarrier.arrive.relaxed.cta.shared::cta.b64 %token, [flag];
    ret;

READ:
    mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 %ready, [flag], 0;
    @!%ready bra READ;
    ld.shared.u32 %value, [slot];
    ret;
}
"

theorem decodedRelaxed : checkText textRelaxed (body .relaxed) [.tid .x] [] = true := by native_decide
theorem decodedRelaxed_ext : (decodeKernelText textRelaxed).toOption.map (·.ext) = some none := by native_decide
theorem decodedRelaxed_s : (decodeKernelText textRelaxed).toOption.map (fun d =>
    ((d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .shared) 8 1024).isSome,
      (List.range 8).mapM fun j => d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .shared) 1 (1024 + j),
      (d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .shared) 4 1032).isSome,
      (List.range 4).mapM fun j => d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .shared) 1 (1032 + j))) =
    some (true, some f8, true, some s4) := by
  native_decide

section Generic

variable {I : Ids} {E : Type} {G : Exec I E}

/-- **Causality out of an event stays in a set** `T` holding it, that every step of base causality out of `T` ends in,
with no unit's event and no `mbarrier.init` in `T` and no restricted fence and no `tcgen05` event (a grant, `Joins`, or
a path's end, `CarriedBy`, `EndEdge`) in the execution, unless the event is observed (`Obs`): the forward counterpart
of `Racer.cause_into`. -/
theorem cause_out (T : E → Prop) (hfwd : ∀ u v, G.BaseEdge u v → T u → T v) (hu : ∀ e i b, G.ev e ≠ .unit i b)
    (hf : ∀ e, T e → ¬G.IsMbarInit e) (hr : ∀ e, ¬G.IsRestrictedFence e) (hj : ∀ e, G.tcgen05 e = false)
    {x y : E} (hx : T x) (h : G.Cause x y) : T y ∨ ∃ z, G.Obs x z := by
  have base : ∀ {x y}, G.BasePath x y → T x → T y := fun h => by
    induction h with
    | single h => exact hfwd _ _ h
    | tail _ h ih => exact fun hc => hfwd _ _ h (ih hc)
  have reach : ∀ {x y}, G.BaseCause x y → T x → T y := fun {x _} h hx => by
    obtain ⟨s, i, hs, hi, hb⟩ := h
    have hs' : T s := by
      rcases hs with _ | (ha | ha | ⟨-, c, ha, -⟩ | ha | ⟨-, ha⟩)
      · exact hx
      · exact (Decided.not_access hu _ ha.edge).elim
      · exact (Exec.RestrictedSync.not_of (fun f h => (hr f h).elim) ha).elim
      · exact (Decided.not_access hu _ ha.edge).elim
      · obtain ⟨hg, -, -, -, -, t, r, k, -, a, -, he, -⟩ := ha
        have ht := hj x
        cases a with
        | acc z =>
          obtain ⟨_, op⟩ := z
          cases op <;> simp [Exec.upd?, Exec.acc?, Op.mapR, he] at hg
          rename_i u _ _
          cases u <;> simp [Exec.tcgen05, he] at hg ht
        | _ => simp [Exec.upd?, Exec.acc?, he] at hg
      · simp [Exec.syncTc, hj] at ha
    have hi' : T i := by
      rcases hb with _ | hb
      · exact hs'
      · exact base hb hs'
    rcases hi with _ | ⟨-, hu'⟩ | ⟨-, hy⟩
    · exact hi'
    · rw [Decided.unitOf_none hu] at hu'; cases hu'
    · simp [Exec.syncTc, hj] at hy
  simp only [Exec.Cause, Exec.ppBase_iff] at h
  rcases h with ⟨-, h, -⟩ | ⟨z, ho, -⟩ | ⟨hfr, -⟩
  · exact .inl (reach h hx)
  · exact .inr ⟨z, ho⟩
  · exact (hf _ hx hfr).elim

/-- **An event that is no object's step, nothing observes and whose base-causal successors stay in `T` is causally
before nothing outside `T`** (`cause_out`; an observation from it begins with a hop, `Decided.obs_first_ms`). -/
theorem not_cause_out (T : E → Prop) (hfwd : ∀ u v, G.BaseEdge u v → T u → T v) (hu : ∀ e i b, G.ev e ≠ .unit i b)
    (hf : ∀ e, T e → ¬G.IsMbarInit e) (hr : ∀ e, ¬G.IsRestrictedFence e) (hj : ∀ e, G.tcgen05 e = false)
    {x y : E} (hx : T x) (hxo : G.obj x = false) (hobs : ∀ z, ¬G.Hop x z) (hy : ¬T y) : ¬G.Cause x y := by
  intro h
  rcases cause_out T hfwd hu hf hr hj hx h with h' | ⟨z, ho⟩
  · exact hy h'
  · obtain ⟨r, l, hrf, hm⟩ := Decided.obs_first_ms ho hxo
    exact hobs r ⟨⟨l, hrf⟩, hm⟩

end Generic

/-! ## The race, in the execution of the twin's runs -/

/-- Thread 0's events from its store on: its store, its arrive, its exit. -/
theorem tail0 {sem : Wr} {B : Nat} {env : Env Reg Loc} {t i k j : Nat} {u : Val} {x : Ev Loc}
    (hm : (i, k, j, x) ∈ positions (recs sem B env t u)) (ht : t = 0) (hi : 5 ≤ i) :
    x = .acc ⟨s4, .write .weak 1⟩ ∨
      x = .acc ⟨f8, .rmw (.strong (.relaxed, sem) .cta) (.mb 1 0) (some .ret) (.mbar (MbState.fresh 1))⟩ ∨ x = .exit := by
  rcases pos_recs hm with ⟨-, rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨-, -, -, -, rfl⟩ | ⟨-, -, -, -, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, rfl⟩
  all_goals first | omega | simp

/-- A reader's events from its load on: its load, its exit. -/
theorem tail1 {sem : Wr} {B : Nat} {env : Env Reg Loc} {t i k j : Nat} {u : Val} {x : Ev Loc}
    (hm : (i, k, j, x) ∈ positions (recs sem B env t u)) (ht : t ≠ 0) (hi : 6 ≤ i) :
    x = .acc ⟨s4, .read .weak .ret (.num 1)⟩ ∨ x = .exit := by
  rcases pos_recs hm with ⟨h, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨rfl, -⟩ |
    ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, -, -, -, rfl⟩ | ⟨-, -, rfl⟩
  all_goals first | omega | simp

section Race

variable {d : KDecoded} {B : Nat} {allocs : List Alloc} {runs : Th B allocs → List (StepOut Loc)} {sem : Wr}
  (hr : ∀ th : Th B allocs, runs th = recs sem B ((launch B allocs).env d th.1 th.2) th.2 (Finish.barRead d B 0 [] allocs th.2))
include hr

set_option quotPrecheck false in
local notation "𝕏" => Real.X ((launch B allocs).prog d) runs (ρ runs)

/-- A thread event of the execution: at a position of its thread's run, its record the thread's. -/
theorem ev_pos {e : Real.Node runs} {t : Th B allocs} {r : Th B allocs × Nat} {k : Nat} {x : Ev Loc}
    (he : (𝕏).ev e = .own t r k x) :
    ∃ i j, r = (t, i) ∧
      (i, k, j, x) ∈ positions (recs sem B ((launch B allocs).env d t.1 t.2) t.2 (Finish.barRead d B 0 [] allocs t.2)) := by
  rcases node_cases hr e with ⟨l, rfl⟩ | ⟨t', i, k', j, x', h, rfl, hx, hm⟩
  · simp [Real.X, Real.On, Real.G0, Real.ev] at he
  · rw [Real.ev_own h hx] at he
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Event.own.inj he
    exact ⟨i, j, rfl, hm⟩

/-- **The execution has no `tcgen05` event**: the twin's records have none (`pos_recs`). -/
theorem plain (e : Real.Node runs) : (𝕏).tcgen05 e = false := by
  cases he : (𝕏).ev e with
  | own t r k x =>
    obtain ⟨i, j, -, hm⟩ := ev_pos hr he
    have h := pos_recs hm
    casesm* _ ∨ _, _ ∧ _
    all_goals (subst x; simp [Exec.tcgen05, he])
  | _ => simp [Exec.tcgen05, he]

/-- **Base causality out of a thread's events from record `n` on stays there**, where none of them releases: program
order stays in the thread, a `Sync` starts at a release, and no unit pipelines. -/
theorem bedge_tail {t : Th B allocs} {n : Nat}
    (hrel : ∀ i k j x, (i, k, j, x) ∈ positions (recs sem B ((launch B allocs).env d t.1 t.2) t.2 (Finish.barRead d B 0 [] allocs t.2)) →
      n ≤ i → ∀ fp a, x = .acc ⟨fp, a⟩ → a.rel = false) :
    ∀ u v, (𝕏).BaseEdge u v → (∃ i k x, (𝕏).ev u = .own t (t, i) k x ∧ n ≤ i) →
      ∃ i k x, (𝕏).ev v = .own t (t, i) k x ∧ n ≤ i := by
  rintro u v (⟨⟨t', r, r', k1, k2, x1, y, h1, h2, hor⟩, -⟩ | ⟨⟨hsc | ⟨w, q, hrs, -, -⟩, -, -⟩, -⟩ |
    ⟨i', j', a', b', ⟨hi', -⟩, -⟩ | ⟨⟨-, hi'⟩, -⟩) ⟨i, k, x, hu, hi⟩
  · rw [hu] at h1
    obtain ⟨rfl, rfl, rfl, rfl⟩ := Event.own.inj h1
    obtain ⟨i', j, rfl, -⟩ := ev_pos hr h2
    refine ⟨i', k2, y, h2, ?_⟩
    rcases hor with ⟨-, h⟩ | ⟨h, -⟩
    · exact Nat.le_of_lt (Nat.lt_of_le_of_lt hi h)
    · obtain ⟨-, rfl⟩ := Prod.mk.inj h; exact hi
  · exact hsc.elim
  · have h := hrs.1
    obtain ⟨i'', j, hr', hm⟩ := ev_pos hr hu
    obtain ⟨-, rfl⟩ := Prod.mk.inj hr'
    cases x with
    | acc a => obtain ⟨fp, a⟩ := a; simp [Exec.rel, hu, hrel _ _ _ _ hm hi fp a rfl, Exec.acc?] at h
    | fence f => exfalso; simpa using pos_recs hm
    | _ => simp [Exec.rel, hu, Exec.acc?] at h
  · rw [Decided.unitOf_none (Real.no_unit (fun t r hm => recs_units r (hr t ▸ hm)))] at hi'; cases hi'
  · rw [Decided.unitOf_none (Real.no_unit (fun t r hm => recs_units r (hr t ▸ hm)))] at hi'; cases hi'

/-- **The `.relaxed` twin's execution races**: in `Real.X` at the rank `ρ` of runs reading what `Theorem.lean`'s
`Picks` picks, admitted (`exec_admitted`), thread 0's store of `slot` and thread 1's load of it race (S:7116–7119):
both weak, in different threads, and neither causally before the other (`not_cause_out`): nothing from the store on in
thread 0 releases (the arrive is `.relaxed`) and nothing observes the weak store; nothing from the load on releases and
a load is observed by nothing. -/
theorem relaxed_race (hB : 1 < B) (hsem : sem = .relaxed) : (𝕏).Admitted ∧ (𝕏).Race := by
  subst hsem
  obtain ⟨t0, ht0⟩ : ∃ t0 : Th B allocs, (t0.2 : Nat) = 0 := ⟨KLaunch.th B 0 [] allocs 0 (by omega), rfl⟩
  obtain ⟨t1, ht1⟩ : ∃ t1 : Th B allocs, (t1.2 : Nat) = 1 := ⟨KLaunch.th B 0 [] allocs 1 hB, rfl⟩
  have ha : ownAt runs t0 5 0 0 = some (.acc ⟨s4, .write .weak 1⟩) := by simp [ownAt, hr, recs, pre, stS, ht0]
  have hb : ownAt runs t1 6 0 0 = some (.acc ⟨s4, .read .weak .ret (.num 1)⟩) := by
    simp [ownAt, hr, recs, pre, ldS, ht1]
  have hga : Real.Good runs (.own t0 5 0 0) := by simp [Real.Good, ha]
  have hgb : Real.Good runs (.own t1 6 0 0) := by simp [Real.Good, hb]
  have hea := Real.ev_own (P := (launch B allocs).prog d) (ρ := ρ runs) hga ha
  have heb := Real.ev_own (P := (launch B allocs).prog d) (ρ := ρ runs) hgb hb
  have hne : t0 ≠ t1 := fun h => by rw [h] at ht0; omega
  have hu : ∀ e i b, (𝕏).ev e ≠ .unit i b := Real.no_unit (fun t r hm => recs_units r (hr t ▸ hm))
  have hrf : ∀ e, ¬(𝕏).IsRestrictedFence e := fun e ⟨_, _, _, _, he⟩ => by
    obtain ⟨_, _, -, hm⟩ := ev_pos hr he
    simpa using pos_recs hm
  refine ⟨exec_admitted hr, .byte "slot" (some (0, none)) 0, ⟨.own t0 5 0 0, hga⟩, ⟨.own t1 6 0 0, hgb⟩,
    by simp [Exec.Writes, Exec.acc?, hea, Op.writes],
    .inl (by simp [Exec.Reads, Exec.acc?, heb, Op.reads]), not_init_own hea, not_init_own heb,
    by simp [Exec.In, Exec.fp, hea, Ev.fp, s4], by simp [Exec.In, Exec.fp, heb, Ev.fp, s4],
    ?_, ?_, ?_, ?_⟩
  · rintro ⟨i, hi, -⟩; rw [Decided.unitOf_none hu] at hi; cases hi
  · rintro (⟨⟨t, r, k, x, r', k', y, h1, h2⟩ | ⟨hs, -⟩, -⟩ | ⟨ho, -⟩)
    · rw [hea] at h1; rw [heb] at h2; cases h1; exact hne (Event.own.inj h2).1.symm
    · simp [Exec.ScopeIncludes, Exec.scope?, hea, Op.scope?, Exec.acc?] at hs
    · simp [Exec.obj, hea, Op.obj, Exec.acc?] at ho
  · -- the store causes nothing outside thread 0's events from it on
    refine not_cause_out (fun e => ∃ i k x, (𝕏).ev e = .own t0 (t0, i) k x ∧ 5 ≤ i)
      (bedge_tail hr fun i k j x hm hi fp a hx => ?_) hu
      (fun e ⟨i, k, x, he, hi⟩ ⟨t, r, k', fp, c, hf⟩ => ?_)
      hrf (plain hr) ⟨5, 0, _, hea, le_refl _⟩ (by simp [Exec.obj, hea, Op.obj, Exec.acc?])
      (fun z ⟨⟨l, hrf⟩, hms⟩ => ?_)
      fun ⟨i, k, x, he, hi⟩ => ?_
    · rcases tail0 hm ht0 hi with rfl | rfl | rfl
      · cases hx; rfl
      · cases hx; rfl
      · cases hx
    · rw [he] at hf
      obtain ⟨-, -, -, rfl⟩ := Event.own.inj hf
      obtain ⟨i', j, hr', hm⟩ := ev_pos hr he
      obtain ⟨-, rfl⟩ := Prod.mk.inj hr'
      rcases tail0 hm ht0 hi with h | h | h <;> cases h
    · -- what reads the store is a reader's load, weak, in another thread
      obtain ⟨hzr, -, hzl, -, hal, -⟩ := hrf
      change (𝕏).Reads z at hzr
      change (𝕏).In z l at hzl
      change (𝕏).In ⟨.own t0 5 0 0, hga⟩ l at hal
      have hl4 : l ∈ s4 := by simpa [Exec.In, Exec.fp, hea, Ev.fp] using hal
      rcases hms.1 with ⟨t, r, k, x, r', k', y, h1, h2⟩ | ⟨hs, -⟩
      · rw [hea] at h1
        obtain ⟨rfl, -, -, -⟩ := Event.own.inj h1
        obtain ⟨i', j, rfl, hm⟩ := ev_pos hr h2
        have hzl' : l ∈ y.fp := by simpa [Exec.In, Exec.fp, h2] using hzl
        rcases pos_recs hm with ⟨-, -, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ | ⟨-, -, -, rfl⟩ |
          ⟨-, -, -, rfl⟩ | ⟨-, -, -, -, rfl⟩ | ⟨-, -, -, -, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, -, rfl⟩
        all_goals first
          | exact absurd ht0 h
          | exact f8_not_s4 hzl' hl4
          | (simp [Exec.Reads, Exec.acc?, h2, Op.reads] at hzr; done)
          | (simp only [Ev.fp, List.mem_singleton, (env_words (d := d) t0).1, (env_words (d := d) t0).2.1] at hzl'
             subst hzl'; simp [s4] at hl4)
      · simp [Exec.ScopeIncludes, Exec.scope?, hea, Op.scope?, Exec.acc?] at hs
    · rw [heb] at he; exact hne (Event.own.inj he).1.symm
  · -- the load causes nothing outside its thread's events from it on
    refine not_cause_out (fun e => ∃ i k x, (𝕏).ev e = .own t1 (t1, i) k x ∧ 6 ≤ i)
      (bedge_tail hr fun i k j x hm hi fp a hx => ?_) hu
      (fun e ⟨i, k, x, he, hi⟩ ⟨t, r, k', fp, c, hf⟩ => ?_)
      hrf (plain hr) ⟨6, 0, _, heb, le_refl _⟩ (by simp [Exec.obj, heb, Op.obj, Exec.acc?])
      (fun z ⟨⟨l, hrf⟩, _⟩ => ?_)
      fun ⟨i, k, x, he, hi⟩ => ?_
    · rcases tail1 hm (by omega) hi with rfl | rfl
      · cases hx; rfl
      · cases hx
    · rw [he] at hf
      obtain ⟨-, -, -, rfl⟩ := Event.own.inj hf
      obtain ⟨i', j, hr', hm⟩ := ev_pos hr he
      obtain ⟨-, rfl⟩ := Prod.mk.inj hr'
      rcases tail1 hm (by omega) hi with h | h <;> cases h
    · -- a load writes nothing, so nothing reads from it
      obtain ⟨-, -, -, hw, -⟩ := hrf
      change (𝕏).Writes ⟨.own t1 6 0 0, hgb⟩ at hw
      simp [Exec.Writes, Exec.acc?, heb, Op.writes] at hw
    · rw [hea] at he; exact hne (Event.own.inj he).1

end Race

/-- **The `.relaxed` twin is bad**, for every launch of a one-dimensional block of one CTA, more than one thread, that
the contract admits: complete runs of its threads (`recs .relaxed`), meeting their instances (`Prog.Met`), have an
admitted execution (`Real.X` at the rank `ρ`) in which thread 0's store of `slot` and thread 1's load of it race
(`relaxed_race`, S:7116–7119). -/
theorem relaxed_bad {d : KDecoded} {B : Nat} {allocs : List Alloc} (hd : decodeKernelText textRelaxed = .ok d)
    (hℓ : (launch B allocs).Admits d) (hB : 1 < B) :
    ∃ runs, ((launch B allocs).prog d).Complete runs ∧ ((launch B allocs).prog d).Met runs ∧
      ∃ (E : Type) (G : Exec (ids (Th B allocs) Nat Nat Loc) E),
        ((launch B allocs).prog d).Executes runs G ∧ G.Admitted ∧ G.Race := by
  obtain ⟨runs, hc, hr⟩ :=
    runs_exist (KDecoded.is_of decodedRelaxed hd) (fun _ => bytes_sh_of decodedRelaxed_s decodedRelaxed_ext hd _ _) hℓ
  obtain ⟨hadm, hrace⟩ := relaxed_race hr hB rfl
  exact ⟨runs, hc, met hr, _, _, Real.executes (fun t r hm => StepOut.Closed.of_nil (recs_units r (hr t ▸ hm))) (ρ runs),
    hadm, hrace⟩

#print axioms relaxed_bad
#print axioms relaxed_race
#print axioms not_cause_out
#print axioms decodedRelaxed

end Lachesis.MbHandoff
