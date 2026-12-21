import Proofs.Small.MmaHandoff.Leftover

/-!
# The multiply hand-off: every access is defined on what it read

`defined_reads` (`Exec.Invalid`'s first arm), for `Kernel.lean`'s kernel and every launch of it, in every admitted
execution of runs stopped anywhere: every access is defined on what it read (`Op.defined`).

- **An access that reads nothing** is (`unread_defined`).
- **A read of no object's step** returns a number, every source of it writing one (`plain_src`), and a value returned
  or fed is data (`plain_defined`).
- **An object's step** acts at the barrier's word, a warp's meeting word, the allocator's word, a Tensor Memory cell or
  `full` (`obj_word`), and is defined at each (`obj_defined`):
  - at the barrier's word, an arrival or a wait reads a barrier state an arrival is defined on (`bar_defined`,
    `Exec.BarWord.rv_bar`);
  - at a warp's meeting word, which is counted (`word_counted`), an arrival or a wait reads a count (`meet_defined`,
    `meet_rv`);
  - at the allocator's word, the allocation reads the launch's state and the free the allocation's (`alloc_defined`);
  - at a cell, an object's step writes (a read of a cell that writes nothing is a lane's `tcgen05.ld`, `cell_reader`):
    the grant reads cells nobody holds, the free a number (`cell_defined`, `tmem_writes_defined`);
  - at `full`, a warp-0 lane's wait loop tests and waits for parity 0 (`wait_shape`) on an mbarrier state, the init's
    or the commit's arrive-on's, never `full`'s initial bytes (`wait_mbar`), and the commit's arrive-on reads the
    init's fresh state (`full_defined`, `arrive_rv`).
-/

namespace Lachesis.MmaHandoff

open Lachesis Lachesis.Front Lachesis.Exec

set_option linter.unusedSectionVars false

/-- A launch thread's warp meeting word: CTA 0's, at its warp. -/
theorem meet_env {d : KDecoded} {fill : Nat} {out : Alloc} (th : Th fill out) (m : Nat) :
    ((launch fill out).env d th.1 th.2).meet m = .meet 0 ((th.2 : Nat) / 32) m := by
  have : (th.1 : Nat) = 0 := KLaunch.line_cta th.1
  simp [KLaunch.env, Front.threadEnv, this]

/-- **An allocation's span holds a cell**: its 128 lanes by 32 columns. -/
theorem span_cell {d : KDecoded} {fill : Nat} {out : Alloc} {c t a : Nat} {cs : List Loc}
    (hcs : ((launch fill out).env d c t).span a 128 32 = some cs) : ∃ c' ln col, Loc.cell c' ln col ∈ cs := by
  obtain ⟨l, hl⟩ : ∃ l, l ∈ cs := List.exists_mem_of_length_pos (by rw [(mapM_getElem? hcs).1]; simp)
  obtain ⟨c', ln, col, rfl⟩ := span_cells hcs l hl
  exact ⟨c', ln, col, hl⟩

section Exec

variable {d : KDecoded} {fill : Nat} {out : Alloc} {runs : Th fill out → List (StepOut Loc)}
  (hA : ∀ th, ∃ k s, ann ((launch fill out).env d th.1 th.2) th.2 k s (runs th))
  {E : Type} {X : Exec (ids (Th fill out) Nat Nat Loc) E} (hx : ((launch fill out).prog d).Executes runs X)
include hA hx

set_option maxRecDepth 10000 in
set_option maxHeartbeats 10000000 in
/-- **A warp's meeting word is counted** (`Exec.Counted`): its initial value counts no arrival, and its events are
arrivals, meetings and waits for a count (`Shape`; no unit reaches it). -/
theorem word_counted (hd : decodeKernelText text = .ok d) (w m : Nat) : X.Counted (.meet 0 w m) := by
  have h0 : ∀ t : Th fill out, (t.1 : Nat) = 0 := fun t => KLaunch.line_cta t.1
  refine ⟨fun w0 hw hwl => ?_, fun e hl hi => ?_⟩
  · obtain ⟨l', v, he⟩ := hw
    obtain rfl : Loc.meet 0 w m = l' := by simpa [Exec.In, Exec.fp, he] using hwl
    rw [Exec.wv, he, hx.initial_value he]
    simp [KLaunch.prog, KLaunch.init, Loc.init]
  · cases hev : X.ev e with
    | init l v => exact absurd ⟨l, v, hev⟩ hi
    | own t r k y =>
      clear hd
      obtain ⟨i, jj, rfl, -, hsh⟩ := own_shape hA hx hev
      simp only [Exec.In, Exec.fp, hev] at hl
      simp only [Shape, Shape0, Shape1, SyncEv, BarEv, (bar_env t).1, meet_env t] at hsh
      cases_type* Or And Exists
      all_goals subst_vars
      all_goals first
        | (simp [Ev.fp, ta4, tile4, tileB, full8, q4, p8] at hl; done)
        | (exact absurd (KLaunch.bytes_plain _ _ _ _ _ _ _ ‹_› _ (by simpa [Ev.fp] using hl)) (by simp))
        | (exact absurd (span_cells ‹_› _ (by simpa [Ev.fp] using hl)) (by simp))
        | (simp only [Ev.fp, List.mem_singleton] at hl; rw [hl]; exact .inl ⟨_, _, _, _, _, hev⟩)
        | (simp only [Ev.fp, List.mem_singleton] at hl; rw [hl]; exact .inr (.inl ⟨_, _, _, _, _, rfl⟩))
        | (simp only [Ev.fp, List.mem_singleton] at hl; rw [hl]; exact .inr (.inr ⟨_, _, _, _, _, _, rfl⟩))
    | unit i b =>
      exfalso
      simp only [Exec.In, Exec.fp, hev] at hl
      obtain ⟨t, n, x, -, ⟨-, -, a, rd, ds, vs, ws, hok, -, ⟨p, hp, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, -, v, rfl⟩ |
        ⟨-, -, a, ls, x', m', hc, -, l, hl', rfl⟩⟩ := unit_shape hA hx hev
      · obtain ⟨-, f, -, hrd, -⟩ := hok
        rw [h0 t] at hrd
        obtain ⟨j', -, hj'⟩ := mma_reads_tile hd hrd p.1 (List.of_mem_zip hp).1 _ hl
        simp [tileB] at hj'
      · obtain ⟨-, -, -, -, hds, -⟩ := hok
        obtain ⟨c', ln, col, hc⟩ := mmaCells_cells hds _ hl
        simp at hc
      · simp [Access.signal, full8] at hl
      · obtain ⟨c', ln, col, rfl⟩ := tcCells_cells hc l hl'
        simp at hl

/-- **A warp meeting word's reads return a count** (`Exec.Counted.rv_arrived`): the word is counted (`word_counted`)
and its arrivals are finitely many (`Prog.ExecutesUpTo.finite_own`). -/
theorem meet_rv (hd : decodeKernelText text = .ok d) (h : X.Admitted) {b : E} {w m : Nat} (hb : X.Reads b)
    (hbi : ¬X.IsInit b) (hbl : X.In b (.meet 0 w m)) : ∃ k, X.rv b = .arrived k := by
  classical
  have hfin := hx.upTo.finite_own (Q := X.Arrival (.meet 0 w m)) fun a ⟨t, r, k, s, u, he⟩ => ⟨t, r, k, _, he⟩
  exact (word_counted hA hx hd w m).rv_arrived h (A := hfin.toFinset) (fun a => by simp) hb hbl

omit hA hx in
/-- **An access that reads nothing is defined** (`Op.defined`). -/
theorem unread_defined {e : E} (hr : ¬X.Reads e) : ∀ x ∈ X.acc? e, x.2.defined = true := by
  rintro ⟨p, op⟩ hx'
  have h' : X.acc? e = some ⟨p, op⟩ := hx'
  simp only [Exec.Reads, h', Option.any_some] at hr
  cases op <;> simp_all [Op.defined, Op.reads]

/-- **A read of no object's step is defined**: every source of it writes a number (`plain_src`), so it returns one
(`Exec.Returns`), and each such read (`plain_read`: a load's, the multiply's operand read, a lane's `tcgen05.ld` read)
returns it to a register or feeds it to an operand. -/
theorem plain_defined (hd : decodeKernelText text = .ok d) (h : X.Admitted) {e : E} (hr : X.Reads e)
    (hobj : X.obj e = false) : ∀ x ∈ X.acc? e, x.2.defined = true := by
  have hi : ¬X.IsInit e := fun ⟨l, v, h'⟩ => by simp [Exec.Reads, Exec.acc?, h'] at hr
  obtain ⟨m, hm⟩ := (h.wf.rv_wf e hr).number fun w l hrf => by
    obtain ⟨n, hn⟩ := plain_src hA hx hd h hr hi hobj hrf
    simp [hn, Val.obj]
  rcases plain_read hA hx hd hr hi hobj with ⟨t, v, he⟩ | ⟨t, n, v, he⟩ | ⟨t, n, v, -, he⟩ |
      ⟨t32, j, a, fp, op, v, -, hj, he, -⟩ | ⟨t, j, l, v, -, -, he⟩
  case' inr.inr.inr.inl =>
    obtain rfl : op = .src := by
      obtain ⟨t', _, _, hxi, ⟨-, -, _, rd, _, _, _, hok, -, ⟨p, hp, hb⟩ | ⟨-, hb⟩⟩ | ⟨-, -, _, hb⟩ |
        ⟨-, hn, _, _, _, _, -, -, _, -, -⟩⟩ := unit_shape hA hx he
      · obtain ⟨-, -, -, hrd, -⟩ := hok
        rw [KLaunch.line_cta t'.1] at hrd
        obtain ⟨as, bs, rfl, -⟩ := mma_reads_at hd hrd
        rcases List.mem_pair.mp (List.of_mem_zip hp).1 with h | h <;> rw [h] at hb <;> cases hb <;> rfl
      · simp at hb
      · simp [Access.signal] at hb
      · simp only [hj, Event.own.injEq, Prod.mk.injEq] at hxi
        omega
  all_goals
    intro x hx'
    simp only [Exec.acc?, he, Option.mem_def, Option.some.injEq] at hx'
    subst hx'
    simp [Exec.rv, Exec.acc?, he, Op.rv?, Op.mapR] at hm
    subst hm
    simp [Op.mapR, Op.defined, Val.obj]

/-- **Where an object's step acts**: at the barrier's word, a warp's meeting word, the allocator's word, a Tensor
Memory cell or `full` (`Shape`: a thread's arrivals and waits, lane 0's allocation, grant and frees, a warp-0 lane's
wait loop; `unit_shape`: the commit's arrive-on). -/
theorem obj_word {e : E} (hi : ¬X.IsInit e) (hobj : X.obj e = true) :
    ∃ l, X.In e l ∧ (l = .bar 0 0 ∨ (∃ w m, l = .meet 0 w m) ∨ l = .alloc 0 ∨ (∃ c ln col, l = .cell c ln col) ∨
      l ∈ full8) := by
  cases hev : X.ev e with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own t r k y =>
    simp only [Exec.obj, Exec.acc?, hev] at hobj
    simp only [Exec.In, Exec.fp, hev]
    obtain ⟨i, j, rfl, -, hsh⟩ := own_shape hA hx hev
    clear hev
    simp only [Shape, Shape0, Shape1, SyncEv, BarEv, (bar_env t).1, meet_env t] at hsh
    cases_type* Or And Exists
    all_goals subst_vars
    all_goals first
      | (simp [Op.mapR, Op.obj, Upd.obj, Cond.obj] at hobj; done)
      | (refine ⟨_, List.mem_singleton_self _, ?_⟩
         first | exact .inl rfl | exact .inr (.inl ⟨_, _, rfl⟩) | exact .inr (.inr (.inl rfl)))
      | exact ⟨_, (by simp [full8] : Loc.byte "full" (some (0, none)) 0 ∈ full8), .inr (.inr (.inr (.inr (by simp [full8]))))⟩
      | (obtain ⟨c, ln, col, hm⟩ := span_cell ‹_›
         exact ⟨_, hm, .inr (.inr (.inr (.inl ⟨c, ln, col, rfl⟩)))⟩)
  | unit i b =>
    obtain ⟨t, n, x, -, ⟨-, -, a, rd, ds, vs, ws, -, -, ⟨p, -, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, -, v, rfl⟩ |
      ⟨-, -, a, ls, x', m, -, -, l, -, rfl⟩⟩ := unit_shape hA hx hev
    · simp [Exec.obj, Exec.acc?, hev, Op.obj] at hobj
    · simp [Exec.obj, Exec.acc?, hev, Op.obj] at hobj
    · exact ⟨.byte "full" (some (0, none)) 0, by simp [Exec.In, Exec.fp, hev, Access.signal, full8],
        .inr (.inr (.inr (.inr (by simp [full8]))))⟩
    · simp [Exec.obj, Exec.acc?, hev, Op.obj] at hobj

/-- **A step at the barrier's word is defined** on what it read: an arrival or a wait (`Exec.BarWord.acc`) reads a
barrier state an arrival is defined on (`Exec.BarWord.rv_bar`), and a wait for a phase is defined on any barrier
state. -/
theorem bar_defined (hd : decodeKernelText text = .ok d) (h : X.Admitted) {e : E} (hr : X.Reads e) (hi : ¬X.IsInit e)
    (hl : X.In e (.bar 0 0)) : ∀ x ∈ X.acc? e, x.2.defined = true := by
  have hbw := bar_word hA (fun _ => .refl) hx hd
  obtain ⟨s, hs, hst⟩ := hbw.rv_bar h hr hl
  obtain ⟨t, -, ⟨r, k, u, he⟩ | ⟨p, r, k, v, he⟩⟩ := hbw.acc e hl hi <;>
  · simp only [Exec.rv, Exec.acc?, he, Op.mapR, Op.rv?, Option.bind_some, Option.getD_some] at hs
    subst hs
    intro x hx'
    simp only [Exec.acc?, he, Option.mem_def, Option.some.injEq] at hx'
    subst hx'
    simp [Op.mapR, Op.defined, Upd.eval, Cond.eval, BarState.arrive, hst]

/-- **A step at a warp's meeting word is defined** on what it read: the word is counted (`word_counted`), so the step
is an arrival or a wait for a count, and it reads a count (`meet_rv`). -/
theorem meet_defined (hd : decodeKernelText text = .ok d) (h : X.Admitted) {e : E} (hr : X.Reads e) (hi : ¬X.IsInit e)
    {w m : Nat} (hl : X.In e (.meet 0 w m)) : ∀ x ∈ X.acc? e, x.2.defined = true := by
  obtain ⟨n, hn⟩ := meet_rv hA hx hd h hr hi hl
  rcases (word_counted hA hx hd w m).acc e hl hi with ⟨t, r, k, s, u, he⟩ | ⟨t, r, k, o, i, he⟩ |
      ⟨t, r, k, s, n', v, he⟩
  · simp only [Exec.rv, Exec.acc?, he, Op.mapR, Op.rv?, Option.bind_some, Option.getD_some] at hn
    subst hn
    intro x hx'
    simp only [Exec.acc?, he, Option.mem_def, Option.some.injEq] at hx'
    subst hx'
    simp [Op.mapR, Op.defined, Upd.eval]
  · intro x hx'
    simp [Exec.acc?, he] at hx'
  · simp only [Exec.rv, Exec.acc?, he, Op.mapR, Op.rv?, Option.bind_some, Option.getD_some] at hn
    subst hn
    intro x hx'
    simp only [Exec.acc?, he, Option.mem_def, Option.some.injEq] at hx'
    subst hx'
    simp [Op.mapR, Op.defined, Cond.eval]

/-- **A step at a Tensor Memory cell is defined** on what it read: it writes, a read of a cell that writes nothing
being a lane's `tcgen05.ld` (`cell_reader`), no object's step, so it is the grant or the free of the cells
(`tmem_writes_defined`). -/
theorem cell_defined (hd : decodeKernelText text = .ok d) (h : X.Admitted) {e : E} (hr : X.Reads e) (hi : ¬X.IsInit e)
    (hobj : X.obj e = true) {c ln col : Nat} (hl : X.In e (.cell c ln col)) : ∀ x ∈ X.acc? e, x.2.defined = true := by
  by_cases hw : X.Writes e
  · exact tmem_writes_defined hA hx hd h hi hw (.inr ⟨c, ln, col, hl⟩)
  · obtain ⟨t, i, v, -, -, he⟩ := cell_reader hA hx hd hr hw hi hl
    simp [Exec.obj, Exec.acc?, he, Op.obj] at hobj

/-- **A warp-0 lane's events at record `15 + o0 t`** are its wait loop's: the parity test (stage 0) and the parity
wait (stage 1) on `full`. -/
theorem wait_shape {e : E} {t : Th fill out} {k : Nat} {y : Ev Loc} (ht : (t.2 : Nat) < 32)
    (he : X.ev e = .own t (t, 15 + o0 t.2) k y) :
    ∃ v, y = .acc ⟨full8, .read (.strong .relaxed .cta) (.test (.parity false)) v⟩ ∨
      y = .acc ⟨full8, .read (.strong .acquire .cta) (.wait (.parity false)) v⟩ := by
  obtain ⟨i, j, hr, -, hsh⟩ := own_shape hA hx he
  obtain rfl := (Prod.mk.inj hr).2
  have ho : o0 t.2 ≤ 1 := by unfold o0; split_ifs <;> omega
  clear he hr
  simp only [Shape, Shape0, Shape1, SyncEv, BarEv] at hsh
  cases_type* Or And Exists
  all_goals first
    | omega
    | (subst_vars; exact ⟨_, .inl rfl⟩)
    | (subst_vars; exact ⟨_, .inr rfl⟩)

/-- **A warp-0 lane's read of `full` in its wait loop returns an mbarrier state**: lane 0's init is caused before it
(`init_cause`), so `full`'s initial bytes are no source (`no_read_init`); every other write of them is the init, a
fresh state, or the commit's arrive-on, an update of the fresh state (`full_writer`, `arrive_rv`); the read returns a
source's state (`Exec.Returns`). -/
theorem wait_mbar (hd : decodeKernelText text = .ok d) (h : X.Admitted) {e : E} {t : Th fill out} {k : Nat}
    {a : Op Empty .thread} (ht : (t.2 : Nat) < 32) (he : X.ev e = .own t (t, 15 + o0 t.2) k (.acc ⟨full8, a⟩))
    (hr : X.Reads e) (hi : ¬X.IsInit e) (hn : ¬X.IsNc e) : ∃ s, X.rv e = .mbar s := by
  classical
  have hfp : X.fp e = full8 := by simp [Exec.fp, he, Ev.fp]
  have ho : o0 t.2 ≤ 1 := by unfold o0; split_ifs <;> omega
  obtain ⟨t0, i0, h00, hi0⟩ := lead_init hA hx hd h (t := t) (by
    have := hx.upTo.own_lt he; simp only [bp, ht, ↓reduceIte]; omega)
  have hfp0 : X.fp i0 = full8 := by simp [Exec.fp, hi0, Ev.fp]
  have hcause : X.Cause i0 e :=
    init_cause hA hx hd h hi0 h00 e hr (fun l => by simp only [Exec.In, hfp, hfp0]) hi
  have hne : i0 ≠ e := fun h' => by
    subst h'
    rw [he] at hi0
    injection hi0 with h1 h2 h3 h4
    have := (Prod.mk.inj h2).2
    omega
  have hsrc : ∀ w l, X.rf w l e → ∃ s, X.wv w = .mbar s := fun w l hrf => by
    obtain ⟨hww, -, hwl, hel⟩ := h.wf.rf_wf w l e hrf
    have hl8 : l ∈ full8 := by simpa [Exec.In, hfp] using hel
    by_cases hwi : X.IsInit w
    · exact (h.no_read_init hrf hn hwi (by simp [Exec.Writes, Exec.acc?, hi0, Op.writes])
        (by simp [Exec.In, hfp0, hl8]) (not_init_own hi0) hne hcause).elim
    rcases full_writer hA hx hww hwi hwl hl8 with ⟨t', -, hw'⟩ | ⟨t32, i', x', v', h32, hi', hw'⟩
    · simp [Exec.wv, Exec.acc?, hw', Op.mapR]
    · obtain rfl := arrive_rv hA hx hd h h32 hi' hw'
      simp [Exec.wv, Exec.acc?, hw', Access.signal, Upd.eval, Upd.mbStep, MbState.fresh, c1, MbState.txOk]
  have ret := h.wf.rv_wf e hr
  obtain ⟨w0, hrf0⟩ := h.wf.rf_total e (.byte "full" (some (0, none)) 0) hr (by simp [Exec.In, hfp, full8])
  obtain ⟨s0, hs0⟩ := hsrc _ _ hrf0
  obtain ⟨w, l, hrf, hv⟩ := ret.object_source (ret.obj_of hrf0 (by simp [hs0, Val.obj]))
  obtain ⟨s, hs⟩ := hsrc w l hrf
  exact ⟨s, hv.symm.trans hs⟩

/-- **Every read of `full` is defined** on what it read: a warp-0 lane's wait loop (its parity test and wait) reads an
mbarrier state, `full`'s init or the commit's arrive-on, never its initial bytes (`init_cause`); the commit's arrive-on
reads `full`'s fresh state (`arrive_rv`). -/
theorem full_defined (hd : decodeKernelText text = .ok d) (h : X.Admitted) {e : E} (hr : X.Reads e) (hi : ¬X.IsInit e)
    {l : Loc} (hl : X.In e l) (h8 : l ∈ full8) : ∀ x ∈ X.acc? e, x.2.defined = true := by
  rcases full_read_at hA hx hd hr hi hl h8 with ⟨t, k, a, ht, he, -⟩ | ⟨t32, i, x, v, h32, hi', hc⟩
  · obtain ⟨v, hy | hy⟩ := wait_shape hA hx ht he <;> rw [hy] at he <;>
      obtain ⟨s, hs⟩ := wait_mbar hA hx hd h ht he hr hi (not_nc_acc he) <;>
      simp only [Exec.rv, Exec.acc?, he, Op.mapR, Op.rv?, Option.bind_some, Option.getD_some] at hs <;>
      subst hs <;> intro x hx' <;> simp only [Exec.acc?, he, Option.mem_def, Option.some.injEq] at hx' <;>
      subst hx' <;> simp [Op.mapR, Op.defined, Cond.eval]
  · obtain rfl := arrive_rv hA hx hd h h32 hi' hc
    intro x hx'; simp only [Exec.acc?, hc, Option.mem_def, Option.some.injEq] at hx'; subst hx'
    simp [Access.signal, Op.defined, Upd.eval, Upd.mbStep, MbState.fresh, c1, MbState.txOk]

/-- **An object's step is defined** on what it read, at whichever word it acts (`obj_word`): the barrier's
(`bar_defined`), a warp's meeting word (`meet_defined`), the allocator's (`alloc_defined`), a cell (`cell_defined`) or
`full` (`full_defined`). -/
theorem obj_defined (hd : decodeKernelText text = .ok d) (h : X.Admitted) {e : E} (hr : X.Reads e)
    (hobj : X.obj e = true) : ∀ x ∈ X.acc? e, x.2.defined = true := by
  have hi : ¬X.IsInit e := fun ⟨l, v, h'⟩ => by simp [Exec.Reads, Exec.acc?, h'] at hr
  obtain ⟨l, hl, rfl | ⟨w, m, rfl⟩ | rfl | ⟨c, ln, col, rfl⟩ | h8⟩ := obj_word hA hx hi hobj
  · exact bar_defined hA hx hd h hr hi hl
  · exact meet_defined hA hx hd h hr hi hl
  · exact alloc_defined hA hx hd h hi hl
  · exact cell_defined hA hx hd h hr hi hobj hl
  · exact full_defined hA hx hd h hr hi hl h8

/-- **Every access is defined on what it read** (`Exec.Invalid`'s first arm): an access that reads nothing
(`unread_defined`), a read of no object's step (`plain_defined`), an object's step (`obj_defined`). -/
theorem defined_reads (hd : decodeKernelText text = .ok d) (h : X.Admitted) :
    ¬∃ e, ∃ a ∈ X.acc? e, a.2.defined = false := by
  rintro ⟨e, a, ha, hdef⟩
  have key : ∀ x ∈ X.acc? e, x.2.defined = true := by
    by_cases hr : X.Reads e
    · cases hobj : X.obj e
      · exact plain_defined hA hx hd h hr hobj
      · exact obj_defined hA hx hd h hr hobj
    · exact unread_defined hr
  simp [key a ha] at hdef

end Exec

#print axioms word_counted
#print axioms meet_rv
#print axioms obj_word
#print axioms defined_reads

end Lachesis.MmaHandoff
