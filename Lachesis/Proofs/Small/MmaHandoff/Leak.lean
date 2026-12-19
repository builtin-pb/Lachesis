import Proofs.Small.MmaHandoff.Valid

/-!
# The multiply hand-off holds no Tensor Memory at its end; nothing in it goes wrong or is faulty

`no_leak`, for `Kernel.lean`'s kernel and every launch of it, in every admitted execution of complete runs: no
allocator's coherence-last state holds a unit (`Exec.Leak`). The allocator's launch state is all free; lane 0's
allocation is coherence-before its free (`alloc_not_last`), which its complete run reaches (`full_free`), and the free
leaves every unit free (`free_wv`). No other write's value is an allocator's state: the cells' grant writes leftover
contents and their free `.unheld` (`grant_rv`, `free_rv`), `full`'s and the meeting words' updates their own kinds
(`arrive_rv`, `meet_arrive_rv`), the barrier's word a barrier state (`Exec.BarWord.rv_bar`).

`not_wrong` and `not_faulty` join the arms of `Exec.Wrong` (`no_race`, `no_leftover`, `no_window`, `valid`, `no_nc`) and
of `Exec.Faulty` (`no_lifetime`, `no_leak`); `safe_runs` states them with the bound (`bounded`): `Prog.Safe`'s second
conjunct.
-/

namespace Lachesis.MmaHandoff

open Lachesis Lachesis.Front Lachesis.Exec

set_option linter.unusedSectionVars false

/-- **Lane 0's free in a complete run**: its records end with the free (record 28, stage 2). -/
theorem full_free {env : Env Reg Loc} {rs : List (StepOut Loc)} (hF : Full env 0 rs) :
    ∃ j y, (28, 2, j, y) ∈ positions rs := by
  obtain ⟨s, -, ⟨-, a, rs0, hD, rfl⟩ | ⟨ht, -⟩⟩ := hF
  · obtain ⟨rs1, i, u0, w0, u, w, i', u0', w0', v, u', cs, hS, -, rfl⟩ := hD
    have h27 := (hS.shaped (by norm_num)).2
    simp only [o0, ↓reduceIte] at h27
    refine ⟨0, .acc ⟨[.alloc 0], .rmw .weak (.dealloc a 1) none v⟩, (positions_prefix (List.prefix_append _ _) ?_).1⟩
    rw [positions, posFrom_append, List.mem_append]
    right
    rw [Nat.zero_add, h27]
    simp [posFrom, barRec, fn, dealloc, sync]
  · omega

section Leak

variable {d : KDecoded} {fill : Nat} {out : Alloc} {runs : Th fill out → List (StepOut Loc)}
  (hA : ∀ th, ∃ k s, ann ((launch fill out).env d th.1 th.2) th.2 k s (runs th))
  {E : Type} {X : Exec (ids (Th fill out) Nat Nat Loc) E} (hx : ((launch fill out).prog d).Executes runs X)
include hA hx

/-- **The allocation's state is not the last**: where lane 0's run reaches its free, the free is coherence-after
the allocation (program order). -/
theorem alloc_not_last (h : X.Admitted) {t0 : Th fill out} (h00 : (t0.2 : Nat) = 0) {g : E} {b : Nat} {v : Val}
    (hg : X.ev g = .own t0 (t0, 3) 2 (.acc ⟨[.alloc 0], .rmw .weak (.alloc b 1) (some (.wait (.room 1))) v⟩))
    {j : Nat} {y : Ev Loc} (hy : (28, 2, j, y) ∈ positions (runs t0)) : ∃ w', X.co g w' := by
  have hro : X.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2 := by obtain ⟨-, -, -, -, hro, -⟩ := hx; exact hro
  obtain ⟨k0, s0, hs0⟩ := hA t0
  rw [h00] at hs0
  obtain ⟨va, a, -, -, ⟨v', h29⟩, -⟩ := run_free hs0 hy
  obtain ⟨f, hf⟩ := hx.own_event (ownAt_of_mem h29)
  have hgw : X.Writes g := by simp [Exec.Writes, Exec.acc?, hg, Op.writes]
  have hfw : X.Writes f := by simp [Exec.Writes, Exec.acc?, hf, Op.writes]
  have hgf : g ≠ f := by rintro rfl; rw [hg] at hf; cases hf
  exact ⟨f, h.co_of_cause hgw hfw ⟨.alloc 0, by simp [Exec.In, Exec.fp, hg, Ev.fp], by simp [Exec.In, Exec.fp, hf, Ev.fp]⟩
    hgf (cause_of_po hro hg hf (.inl (by norm_num)))⟩


/-- **The free leaves every unit free**: it frees, at `32·b`, the unit the allocation took from the launch's state
(`dealloc_rv`, `taddr_val`). -/
theorem free_wv (hd : decodeKernelText text = .ok d) (h : X.Admitted) {t0 : Th fill out} (h00 : (t0.2 : Nat) = 0)
    {f : E} {a : Nat} {v' : Val}
    (hf : X.ev f = .own t0 (t0, 28) 2 (.acc ⟨[.alloc 0], .rmw .weak (.dealloc a 1) none v'⟩)) :
    (X.wv f).owed = false := by
  classical
  obtain ⟨k0, s0, hs0⟩ := hA t0
  rw [h00] at hs0
  obtain ⟨i', j', hr', hp', -⟩ := own_shape hA hx hf
  obtain rfl := (Prod.mk.inj hr').2
  obtain ⟨va, a', hva, hld, ⟨v'', h29⟩, -⟩ := run_free hs0 hp'
  obtain ⟨b, v, -, -, hfit, -, h42, -, h44⟩ := run_alloc hs0 hp' (by norm_num)
  obtain ⟨g, hg⟩ := hx.own_event (ownAt_of_mem h42)
  obtain ⟨g4, hg4⟩ := hx.own_event (ownAt_of_mem h44)
  obtain ⟨r, hr⟩ := hx.own_event (ownAt_of_mem hld)
  obtain ⟨f', hf'⟩ := hx.own_event (ownAt_of_mem h29)
  have hro : X.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2 := by obtain ⟨-, -, -, -, hro, -⟩ := hx; exact hro
  have hff : f' = f := alloc_one hA hx h00 hf' hf ⟨_, rfl⟩ ⟨_, rfl⟩
  rw [hff, hf] at hf'
  cases hf'
  have hw : ∀ w, X.Writes w → X.In w (.alloc 0) → X.IsInit w ∨ w = g ∨ w = f := fun w _ hwl => by
    by_cases hwi : X.IsInit w
    · exact .inl hwi
    obtain ⟨t, ht, ⟨b', u, he'⟩ | ⟨a'', u, he'⟩⟩ := allocator_acc hA hx hd hwi hwl
    · obtain rfl := KLaunch.line_th_eq (ht.trans h00.symm)
      exact .inr (.inl (alloc_one hA hx h00 he' hg ⟨_, rfl⟩ ⟨_, rfl⟩))
    · obtain rfl := KLaunch.line_th_eq (ht.trans h00.symm)
      exact .inr (.inr (alloc_one hA hx h00 he' hf ⟨_, rfl⟩ ⟨_, rfl⟩))
  have hv : v = .tmem TmemState.init := alloc_rv hx h hg fun w hww hwl => by
    rcases hw w hww hwl with h1 | h1 | rfl
    · exact .inl h1
    · exact .inr (.inl h1)
    · exact .inr (.inr (cause_of_po hro hg hf (.inl (by norm_num))))
  have hv' := dealloc_rv hx h hg hf hv hw
  have e15 : bp 0 0 + 1 = bp 0 t0.2 + 1 := by rw [h00]
  rw [e15] at hr
  obtain rfl : va = .num (32 * b) := taddr_val hA (fun _ => .refl) hx hd h h00 hg4 hr
  rw [hv] at hfit
  have hb : b < 16 := by simp [Val.fits, TmemState.fits, allocUnits, tmemCols, unitCols] at hfit; omega
  have ha : a = 32 * b := by simp only [Loaded, Nat.reduceMul, Nat.reducePow] at hva; omega
  subst ha hv'
  simp only [Exec.wv, hf, Exec.acc?]
  interval_cases b <;> simp [Upd.eval, TmemState.holds, TmemState.init, Val.owed] <;> decide

/-- **A warp's arrival at its meeting word reads a count** (`meet_rv`). -/
theorem meet_arrive_rv (hd : decodeKernelText text = .ok d) (h : X.Admitted) {e : E} {t : Th fill out} {r : Th fill out × Nat}
    {k m : Nat} {u : Val}
    (he : X.ev e = .own t r k (.acc ⟨[((launch fill out).env d t.1 t.2).meet m], .rmw .weak .rendezvousArrive none u⟩)) :
    ∃ n, u = .arrived n := by
  obtain ⟨n, hn⟩ := meet_rv hA hx hd h (b := e) (by simp [Exec.Reads, Exec.acc?, he, Op.reads]) (not_init_own he)
    (w := (t.2 : Nat) / 32) (m := m) (by simp [Exec.In, Exec.fp, he, Ev.fp, meet_env t])
  exact ⟨n, by simpa [Exec.rv, Exec.acc?, he, Op.rv?] using hn⟩

/-- **No Tensor Memory held at the end** (`Exec.Leak`), in complete runs: the allocator's launch state is all free; the
allocation's is coherence-before the free (`alloc_not_last`), which leaves all free (`free_wv`); every other write
writes no allocator's state: a number, an mbarrier's, a barrier's or a warp instance's state (`BarWord.rv_bar`,
`meet_arrive_rv`, `arrive_rv`), or the cells' (`grant_rv`, `free_rv`). -/
theorem no_leak (hd : decodeKernelText text = .ok d) (h : X.Admitted) (hc : ((launch fill out).prog d).Complete runs) :
    ¬X.Leak := by
  classical
  have hmeet : ∀ e (t : Th fill out) r k m u, X.ev e = .own t r k (.acc ⟨[((launch fill out).env d t.1 t.2).meet m],
      .rmw .weak .rendezvousArrive none u⟩) → ∃ n, u = .arrived n := fun _ _ _ _ _ _ he => meet_arrive_rv hA hx hd h he
  rintro ⟨w, hwv, hlast⟩
  have hw := Exec.writes_of_owed hwv
  obtain ⟨t0, h00⟩ : ∃ t : Th fill out, (t.2 : Nat) = 0 :=
    ⟨(⟨0, by simp [KLaunch.nctas, KLaunch.line]⟩, ⟨0, by simp [KLaunch.nthreads, KLaunch.line]⟩), rfl⟩
  have hF0 : Full ((launch fill out).env d t0.1 t0.2) t0.2 (runs t0) := by
    obtain ⟨s, g, hxs | ⟨t', i, r, j, hcan, -⟩⟩ := hc t0
    · exact th_full hd t0 g hxs
    · obtain ⟨s', g', -⟩ := hc t'
      have := (shape (th_ann hd t' g')).1 _ _ _ _ (ownAt_mem hcan)
      simp [Shape, Shape0, Shape1, SyncEv, BarEv] at this
  rw [h00] at hF0
  obtain ⟨jf, yf, hyf⟩ := full_free hF0
  have hbw := bar_word hA (fun _ => .refl) hx hd
  have h0 : ∀ t : Th fill out, (t.1 : Nat) = 0 := fun t => KLaunch.line_cta t.1
  cases hev : X.ev w with
  | init l v =>
    have hv := hx.initial_value hev
    simp only [Exec.wv, hev] at hwv
    subst hv
    exact Bool.false_ne_true ((KLaunch.init_owed _ _ _).symm.trans hwv)
  | own t r k y =>
    have hi : ¬X.IsInit w := not_init_own hev
    have Hgr : ∀ {g : E} {t0 : Th fill out} {b : Nat} {cs : List Loc} {u : Val},
        X.ev g = .own t0 (t0, 3) 3 (.acc ⟨cs, .rmw .weak (.alloc b 1) none u⟩) → (t0.2 : Nat) = 0 →
        ((launch fill out).env d t0.1 t0.2).span (32 * b) 128 32 = some cs → u = .unheld :=
      fun hg h00 hcs => grant_rv hA hx hd h hg h00 hcs
    have Hfr : ∀ {f : E} {t0 : Th fill out} {a : Nat} {cs : List Loc} {u : Val},
        X.ev f = .own t0 (t0, 28) 2 (.acc ⟨cs, .rmw .weak (.dealloc a 1) none u⟩) → (t0.2 : Nat) = 0 →
        ((launch fill out).env d t0.1 t0.2).span a 128 32 = some cs → ∃ n, u = .num n :=
      fun hf h00 hcs => free_rv hA hx hd h hf h00 hcs
    have Hfw : ∀ {t0 : Th fill out}, (t0.2 : Nat) = 0 → ∀ {f : E} {a : Nat} {v' : Val},
        X.ev f = .own t0 (t0, 28) 2 (.acc ⟨[.alloc 0], .rmw .weak (.dealloc a 1) none v'⟩) → (X.wv f).owed = false :=
      fun {_} h00 {_ _ _} hf => free_wv hA hx hd h h00 hf
    clear hd
    obtain ⟨n, j, rfl, hp, hsh⟩ := own_shape hA hx hev
    simp only [Shape, Shape0, Shape1, SyncEv, BarEv] at hsh
    cases_type* Or And Exists
    all_goals subst_vars
    all_goals first
      | (simp [Exec.Writes, Exec.acc?, hev, Op.writes] at hw; done)
      | (simp [Exec.wv, Exec.acc?, hev, Val.owed] at hwv; done)
      | (obtain ⟨nn, hnn⟩ := hmeet w _ _ _ _ _ hev
         subst hnn
         simp [Exec.wv, Exec.acc?, hev, Upd.eval, Val.owed] at hwv)
      | (obtain rfl := KLaunch.line_th_eq (‹(t.2 : Nat) = 0›.trans h00.symm)
         obtain ⟨w', hco⟩ := alloc_not_last hA hx h h00 hev hyf
         exact hlast w' hco)
      | exact Bool.false_ne_true ((Hfw ‹_› hev).symm.trans hwv)
      | (obtain rfl := Hgr hev ‹_› ‹_›
         simp [Exec.wv, Exec.acc?, hev, Upd.eval, Val.owed] at hwv)
      | (obtain ⟨nn, hnn⟩ := Hfr hev ‹_› ‹_›
         subst hnn
         simp [Exec.wv, Exec.acc?, hev, Upd.eval, Val.owed] at hwv)
      | (obtain ⟨s, hs', -⟩ := hbw.rv_bar h (b := w) (by simp [Exec.Reads, Exec.acc?, hev, Op.reads])
           (by simp [Exec.In, Exec.fp, hev, Ev.fp, (bar_env t).1])
         simp [Exec.rv, Exec.acc?, hev, Op.rv?] at hs'
         subst hs'
         simp only [Exec.wv, Exec.acc?, hev, Upd.eval] at hwv
         cases hsa : BarState.arrive (0, none) 0 ((launch fill out).env d t.1 t.2).ctaSize
           (weight ((launch fill out).env d t.1 t.2)) s <;> simp [hsa, Val.owed] at hwv)
  | unit i b =>
    obtain ⟨t, n, x, hxi, ⟨-, rfl, a', rd, ds, vs, ws, -, -, ⟨p, -, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨h32, rfl, v, rfl⟩ |
      ⟨-, -, a', ls, x', m, -, -, l, -, rfl⟩⟩ := unit_shape hA hx hev
    · simp [Exec.Writes, Exec.acc?, hev, Op.writes] at hw
    · simp [Exec.wv, Exec.acc?, hev, Val.owed] at hwv
    · obtain rfl := arrive_rv hA hx hd h h32 hxi hev
      simp only [Exec.wv, Exec.acc?, hev, Access.signal, Upd.eval, Upd.mbStep] at hwv
      split_ifs at hwv <;> simp [Val.owed] at hwv
    · simp [Exec.Writes, Exec.acc?, hev, Op.writes] at hw

/-- **Nothing went wrong** (`Exec.Wrong`), in runs stopped anywhere: no race (`no_race`), no read of leftover contents
(`no_leftover`), no update outside its phase window (`no_window`), no access outside its definition (`valid`), no
`ld.global.nc` of written data (`no_nc`), no `try_cancel` after an observed failure (`noRetryCancel`). -/
theorem not_wrong (hd : decodeKernelText text = .ok d)
    (hrun : ∀ th, ∃ s, Run (((launch fill out).prog d).env th) (((launch fill out).prog d).env th).start (runs th) s)
    (h : X.Admitted) : ¬X.Wrong := by
  rintro (hr | hl | hw | hi | hn | hc)
  exacts [no_race hA hx hd h hr, no_leftover hA hx hd h hl, no_window hA hx hd h hw, valid hA hx hd h hi,
    no_nc hA hx hn, hx.noRetryCancel ((KDecoded.is_of decoded hd).noCancel (by simp [body])) hrun hc]

/-- **No fault** (`Exec.Faulty`), in complete runs: nothing went wrong (`not_wrong`), no remote access outside its CTA's
lifetime (`no_lifetime`), no Tensor Memory held (`no_leak`). -/
theorem not_faulty (hd : decodeKernelText text = .ok d)
    (hrun : ∀ th, ∃ s, Run (((launch fill out).prog d).env th) (((launch fill out).prog d).env th).start (runs th) s)
    (h : X.Admitted) (hc : ((launch fill out).prog d).Complete runs) :
    ¬X.Faulty := by
  rintro (hw | hl | hk)
  exacts [not_wrong hA hx hd hrun h hw,
    no_lifetime hA hx hd (hx.noCancelIn ((KDecoded.is_of decoded hd).noCancel (by simp [body])) hrun) hl, no_leak hA hx hd h hc hk]

end Leak

/-- **Every admitted execution of the multiply is bounded, and nothing in it goes wrong or is faulty**: `Prog.Safe`'s
second conjunct, for every fill word and output allocation (`launch fill out`). The bound is `bounded`'s, 89 records a
thread; in every admitted execution of runs stopped anywhere nothing went wrong (`not_wrong`), and where the runs are
complete nothing is faulty (`not_faulty`). -/
theorem safe_runs {d : KDecoded} (hd : decodeKernelText text = .ok d) {fill : Nat} {out : Alloc} :
    ∃ n, ∀ runs, ((launch fill out).prog d).Runs runs →
      ∀ (E : Type) (X : Exec (ids (Th fill out) Nat Nat Loc) E), ((launch fill out).prog d).Executes runs X →
        X.Admitted → (∀ t, (runs t).length ≤ n) ∧ ¬X.Wrong ∧
          (((launch fill out).prog d).Complete runs → ¬X.Faulty) :=
  ⟨89, fun runs ⟨hrun, _⟩ _ _ hx h =>
    have hA : ∀ th, ∃ k s, ann ((launch fill out).env d th.1 th.2) th.2 k s (runs th) := fun th =>
      let ⟨s, g⟩ := hrun th; ⟨s.pc, s, th_ann hd th g⟩
    ⟨fun th => let ⟨_, g⟩ := hrun th; bounded hd th g, not_wrong hA hx hd hrun h, not_faulty hA hx hd hrun h⟩⟩

#print axioms no_leak
#print axioms safe_runs

end Lachesis.MmaHandoff
