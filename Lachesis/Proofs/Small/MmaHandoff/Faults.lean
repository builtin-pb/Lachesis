import Proofs.Small.MmaHandoff.Output

/-!
# The multiply hand-off: toward `no_fault`

`no_fault`'s parts, over an admitted execution of runs stopped anywhere (`Facts.lean`'s section `Exec`). So far, every
write of Tensor Memory or its allocator is defined (`tmem_writes_defined`: `Exec.Invalid`'s first arm on them):

- **Who touches the allocator's word** (`allocator_acc`): lane 0's allocation (record 4) and free (record 29), each
  one read-modify-write of `.alloc 0`.
- **What each reads** (`alloc_rv`, `dealloc_rv`): the allocation reads the launch's state (`TmemState.init`): no write
  but the free could give it another, and the free is caused after it (`Exec.CohCause`); the free reads the
  allocation's state: the launch's is coherence-before the allocation, which is atomic with the free
  (`Exec.Admitted.rmw_source`).
- **So each is defined** (`alloc_defined`): the allocation of one unit at `b` fits (`Val.fits`, the step's premise:
  `b < 16`) and the launch's state has room; the free is at the address lane 0 loaded, `32·b` (`taddr_val`), the
  unit the allocation took.
- **The grant of the cells** (`grant_rv`, `grant_defined`): it reads cells nobody holds (`Val.unheld`, their launch
  state), every other write of them being caused after it (the multiply's, `grant_cause`; the free, program order), so
  it is defined.
- **The free of the cells** (`free_rv`, `free_defined`): it covers the cells the grant took, at the address lane 0
  loaded, and is caused after the grant, so it reads the grant's `Val.leftover` or the multiply's number, never the
  launch's state: a number, which it frees.
- **The multiply's write of D** reads nothing, so is defined.
- **What each event touches** (`loc_kind`): a global or parameter byte, a byte of the CTA's `tile`, `full` or
  `taddr`, a Tensor Memory cell, the CTA barrier's word, a warp instance's word or the allocator's word. So no event
  acts outside its CTA's lifetime (`no_lifetime`: one CTA, whose own shared bytes are the only ones touched), and none
  touches a `.local` byte (`no_local`: `Exec.Invalid`'s third arm).
- **No `ld.global.nc`** (`no_nc`: `Exec.NcWritten`).
- **The phase window** (`no_window`: `Exec.UnwaitedPhase`): the only mbarrier update is the commit's arrive-on, which reads
  `full`'s first phase (`arrive_rv`): lane 0's init is its only source.

The rest is proved over these: the reads defined (the rest of `Exec.Invalid`'s first arm, `DefinedReads.lean`),
no plain write over an object's state (its second arm, `Valid.lean`), no read of an unwritten or unheld cell
(`Exec.ReadsLeftover`, `Leftover.lean`), no Tensor Memory held at the end (`Exec.Leak`, `Leak.lean`), no race
(`Exec.Race`, `Race.lean`).
-/

namespace Lachesis.MmaHandoff

open Lachesis Lachesis.Front Lachesis.Exec

/-- **Lane 0's free**, where its run reaches an event at stage 2 of record 29: its load of the address (record
`bp 0 0 + 1`), and the free at the address loaded, of the unit (index 0) and of its cells (index 1). The free's failed
meeting has no stage 2. -/
theorem run_free {env : Env Reg Loc} {k : Nat} {s : TState Reg} {rs : List (StepOut Loc)} (hA : ann env 0 k s rs)
    {j : Nat} {y : Ev Loc} (hy : (28, 2, j, y) ∈ positions rs) :
    ∃ va a, Loaded 4 va a ∧ (bp 0 0 + 1, 0, 0, Ev.acc ⟨ta4, .read .weak .ret va⟩) ∈ positions rs ∧
      (∃ v', (28, 2, 0, Ev.acc ⟨[.alloc 0], .rmw .weak (.dealloc a 1) none v'⟩) ∈ positions rs) ∧
      ∃ cs u, env.span a 128 32 = some cs ∧ (28, 2, 1, Ev.acc ⟨cs, .rmw .weak (.dealloc a 1) none u⟩) ∈ positions rs := by
  have hl := (positions_prefix (List.prefix_refl _) hy).2
  rcases (upto0 hA (by norm_num)).free (by simp [o0]; omega) with ⟨a, rs0, hD, hp⟩ |
    ⟨a, rs0, i, u0, w0, u, w, i', hS, rfl⟩
  · obtain ⟨rs1, i, u0, w0, u, w, i', u0', w0', v, u', cs, hS, hcs, rfl⟩ := hD
    have h27 := (hS.shaped (by norm_num)).2
    obtain ⟨rs2, m, i2, u2, w2, vp, np, ls, hL, -, -, rfl⟩ := hS
    obtain ⟨rs3, vw, ww, i3, u3, w3, ls3, x, hB, -, -, rfl⟩ := hL
    obtain ⟨rs4, i4, u4, w4, u4', w4', va, hF, hva, rfl⟩ := hB
    have h14 := hF.shaped.2
    simp only [show (0 : Nat) < 32 by norm_num, ↓reduceIte, o0] at h14 h27
    have hpB := (((List.prefix_append _ _).trans (List.prefix_append _ _)).trans (List.prefix_append _ _)).trans hp
    exact ⟨va, a, hva, pos_of (rs0 := rs4 ++ [barRec env (m14 0) 13 i4 u4 w4 u4' w4']) (by simpa using hpB)
      (by rw [List.length_append, h14]; simp [posFrom, ld, bp, o0]),
      ⟨v, pos_of hp (by rw [h27]; simp [posFrom, barRec, fn, dealloc, sync])⟩, cs, u', hcs rfl,
      pos_of hp (by rw [h27]; simp [posFrom, barRec, fn, dealloc, sync])⟩
  · have h27 := (hS.shaped (by norm_num)).2
    simp only [o0, ↓reduceIte] at h27
    rw [positions, posFrom_append, List.mem_append] at hy
    rcases hy with hy | hy
    · have := (positions_prefix (List.prefix_refl _) hy).2
      omega
    · rw [Nat.zero_add, h27] at hy
      simp [posFrom, barRec, fn, met1] at hy

section Exec

variable {d : KDecoded} {fill : Nat} {out : Alloc} {runs : Th fill out → List (StepOut Loc)}
  (hA : ∀ th, ∃ k s, ann ((launch fill out).env d th.1 th.2) th.2 k s (runs th))
  {E : Type} {X : Exec (ids (Th fill out) Nat Nat Loc) E} (hx : ((launch fill out).prog d).Executes runs X)
include hA hx

/-- **Who touches an allocator's word**: lane 0's allocation (record 4, stage 2) and free (record 29, stage 2). -/
theorem allocator_acc (hd : decodeKernelText text = .ok d) {e : E} {c : Nat} (hi : ¬X.IsInit e)
    (hl : X.In e (.alloc c)) : ∃ t : Th fill out, (t.2 : Nat) = 0 ∧
      ((∃ b v, X.ev e = .own t (t, 3) 2 (.acc ⟨[.alloc 0], .rmw .weak (.alloc b 1) (some (.wait (.room 1))) v⟩)) ∨
        ∃ a v, X.ev e = .own t (t, 28) 2 (.acc ⟨[.alloc 0], .rmw .weak (.dealloc a 1) none v⟩)) := by
  cases hev : X.ev e with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own t r k y =>
    clear hd
    simp only [Exec.In, Exec.fp, hev] at hl
    obtain ⟨i, j, rfl, -, hsh⟩ := own_shape hA hx hev
    simp only [Shape, Shape0, Shape1, SyncEv, BarEv] at hsh
    cases_type* Or And Exists
    all_goals subst_vars
    all_goals first
      | (simp [Ev.fp, Op.mapR, ta4, tile4, tileB, q4, p8, full8, KLaunch.env, Front.threadEnv] at hl; done)
      | (exact absurd (KLaunch.bytes_plain _ _ _ _ _ _ _ ‹_› _ (by simpa [Ev.fp] using hl)) (by simp))
      | (exact absurd (span_cells ‹_› _ (by simpa [Ev.fp] using hl)) (by simp))
      | (exact ⟨t, by omega, .inl ⟨_, _, rfl⟩⟩)
      | (exact ⟨t, by omega, .inr ⟨_, _, rfl⟩⟩)
  | unit i b' =>
    simp only [Exec.In, Exec.fp, hev] at hl
    have h0 : ∀ t : Th fill out, (t.1 : Nat) = 0 := fun t => KLaunch.line_cta t.1
    obtain ⟨t, n, x, hxi, ⟨-, rfl, a, rd, ds, vs, ws, hok, -, ⟨p, hp, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, -, v, rfl⟩ |
      ⟨-, -, a, ls, x', m, hc, -, l, hl', rfl⟩⟩ := unit_shape hA hx hev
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

omit hA in
/-- **What the allocation reads**: the launch's state, every other write of the allocator's word being caused after
it. -/
theorem alloc_rv (h : X.Admitted) {t0 : Th fill out} {g : E} {b : Nat} {v : Val}
    (hg : X.ev g = .own t0 (t0, 3) 2 (.acc ⟨[.alloc 0], .rmw .weak (.alloc b 1) (some (.wait (.room 1))) v⟩))
    (hw : ∀ w, X.Writes w → X.In w (.alloc 0) → X.IsInit w ∨ w = g ∨ X.Cause g w) : v = .tmem TmemState.init := by
  classical
  have hlg : X.In g (.alloc 0) := by simp [Exec.In, Exec.fp, hg, Ev.fp]
  have hallg : ∀ l, X.In g l → l = .alloc 0 := fun l hl => by simpa [Exec.In, Exec.fp, hg, Ev.fp] using hl
  have hgr : X.Reads g := by simp [Exec.Reads, Exec.acc?, hg, Op.reads]
  have hgi : ¬X.IsInit g := fun ⟨_, _, h'⟩ => by rw [hg] at h'; cases h'
  have hgnc : ¬X.IsNc g := fun ⟨_, _, _, _, _, h'⟩ => by rw [hg] at h'; cases h'
  have hrvg : X.rv g = v := by simp [Exec.rv, Exec.acc?, hg, Op.rv?]
  obtain ⟨w, hrf⟩ := h.wf.rf_total g (.alloc 0) hgr hlg
  obtain ⟨hww, -, hwl, -⟩ := h.wf.rf_wf w _ g hrf
  rcases hw w hww hwl with hwi | rfl | hc
  · obtain ⟨l, v0, he⟩ := hwi
    have hl' : Loc.alloc 0 = l := by simpa [Exec.In, Exec.fp, he] using hwl
    subst hl'
    have hinit : X.wv w = .tmem TmemState.init := by
      simp only [Exec.wv, he, hx.initial_value he]
      simp [KLaunch.prog, KLaunch.init, Loc.init]
    rw [← hrvg, h.rv_eq hgr (fun l hl => (hallg l hl) ▸ hrf) (by simp [Exec.fp, he, hg, Ev.fp])
      (Or.inl ⟨by rw [hinit]; simp [Val.obj], by simp [Exec.fp, hg, Ev.fp]⟩), hinit]
  · exact (h.rf_self hrf hgi).elim
  · exact (h.not_cause_rf hrf hgnc hc).elim

omit hA in
/-- **What the free reads**: the allocation's state, the allocation having read the launch's: the launch's state is
coherence-before the allocation, which is atomic with the free (`Exec.Admitted.rmw_source`). -/
theorem dealloc_rv (h : X.Admitted) {t0 : Th fill out} {g f : E} {b a : Nat} {v v' : Val}
    (hg : X.ev g = .own t0 (t0, 3) 2 (.acc ⟨[.alloc 0], .rmw .weak (.alloc b 1) (some (.wait (.room 1))) v⟩))
    (hf : X.ev f = .own t0 (t0, 28) 2 (.acc ⟨[.alloc 0], .rmw .weak (.dealloc a 1) none v'⟩))
    (hv : v = .tmem TmemState.init) (hw : ∀ w, X.Writes w → X.In w (.alloc 0) → X.IsInit w ∨ w = g ∨ w = f) :
    v' = ((Upd.alloc b 1).eval (.tmem TmemState.init)).getD (.tmem TmemState.init) := by
  classical
  have hro : X.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2 := by obtain ⟨-, -, -, -, hro, -⟩ := hx; exact hro
  have hcgf : X.Cause g f := cause_of_po hro hg hf (.inl (by norm_num))
  have hlg : X.In g (.alloc 0) := by simp [Exec.In, Exec.fp, hg, Ev.fp]
  have hlf : X.In f (.alloc 0) := by simp [Exec.In, Exec.fp, hf, Ev.fp]
  have hallf : ∀ l, X.In f l → l = .alloc 0 := fun l hl => by simpa [Exec.In, Exec.fp, hf, Ev.fp] using hl
  have hfr : X.Reads f := by simp [Exec.Reads, Exec.acc?, hf, Op.reads]
  have hgw : X.Writes g := by simp [Exec.Writes, Exec.acc?, hg, Op.writes]
  have hfw : X.Writes f := by simp [Exec.Writes, Exec.acc?, hf, Op.writes]
  have hgi : ¬X.IsInit g := fun ⟨_, _, h'⟩ => by rw [hg] at h'; cases h'
  have hfi : ¬X.IsInit f := fun ⟨_, _, h'⟩ => by rw [hf] at h'; cases h'
  have hgf : g ≠ f := by rintro rfl; rw [hg] at hf; cases hf
  have hrvf : X.rv f = v' := by simp [Exec.rv, Exec.acc?, hf, Op.rv?]
  have hwvg : X.wv g = ((Upd.alloc b 1).eval (.tmem TmemState.init)).getD (.tmem TmemState.init) := by
    simp [Exec.wv, hg, Exec.acc?, hv]
  obtain ⟨w', hrf'⟩ := h.wf.rf_total f (.alloc 0) hfr hlf
  obtain ⟨hww', -, hwl', -⟩ := h.wf.rf_wf w' _ f hrf'
  rcases hw w' hww' hwl' with hwi | rfl | rfl
  · have hwg : w' ≠ g := fun e => hgi (e ▸ hwi)
    have hco1 : X.co w' g := h.wf.co_init w' g hwi hgw ⟨_, hwl', hlg⟩ hwg
    have hco2 : X.co g f := h.co_of_cause hgw hfw ⟨_, hlg, hlf⟩ hgf hcgf
    have hat : X.AtomicWith g f := .inr ⟨by simp [Exec.obj, Exec.acc?, hg, Op.obj, Upd.obj],
      by simp [Exec.obj, Exec.acc?, hf, Op.obj, Upd.obj], fun l => by simp [Exec.In, Exec.fp, hg, hf, Ev.fp]⟩
    exact ((h.rmw_source hrf' hfw).2 g hat ⟨hco1, hco2⟩).elim
  · rw [← hrvf, h.rv_eq hfr (fun l hl => (hallf l hl) ▸ hrf') (by simp [Exec.fp, hg, hf, Ev.fp])
      (Or.inl ⟨by rw [hwvg]; simp [Upd.eval, TmemState.init, allocUnits, tmemCols, unitCols, Val.obj],
        by simp [Exec.fp, hf, Ev.fp]⟩), hwvg]
  · exact (h.rf_self hrf' hfi).elim

/-- **Lane 0's accesses of the allocator's word at one record are one** (stage 2: its allocation's, its free's). -/
theorem alloc_one {t0 : Th fill out} (h00 : (t0.2 : Nat) = 0) {e e' : E} {i : Nat} {y y' : Ev Loc}
    (he : X.ev e = .own t0 (t0, i) 2 y) (he' : X.ev e' = .own t0 (t0, i) 2 y') (hy : ∃ u, y = .acc ⟨[.alloc 0], u⟩)
    (hy' : ∃ u, y' = .acc ⟨[.alloc 0], u⟩) : e = e' :=
  own_unique hA (fun _ => .refl) hx he he' (hx.upTo.own_lt he) 0 fun jj z hz hzy => by
    rw [h00] at hz
    simp only [Shape, Shape0, Shape1, SyncEv, BarEv] at hz
    unfold o0 o32 at hz
    have hz' : ∃ u, z = .acc ⟨[.alloc 0], u⟩ := by rcases hzy with rfl | rfl <;> assumption
    obtain ⟨u, rfl⟩ := hz'
    split_ifs at hz <;> cases_type* Or And Exists <;>
      first
        | omega
        | (simp_all; done)
        | (exact absurd (span_cells ‹_› (.alloc 0) (by simp_all)) (by simp))

/-- **The allocator's updates are defined** on what they read (`Exec.Invalid`'s first arm, on the allocator's word):
the allocation of one unit at `b`, which fits (`b < 16`), on the launch's state, which has room; the free, at the
address `32·b` lane 0 loaded (`taddr_val`), on the allocation's state, whose allocation it names. -/
theorem alloc_defined (hd : decodeKernelText text = .ok d) (h : X.Admitted) {e : E} {c : Nat} (hi : ¬X.IsInit e)
    (hl : X.In e (.alloc c)) : ∀ x ∈ X.acc? e, x.2.defined = true := by
  classical
  have hro : X.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2 := by obtain ⟨-, -, -, -, hro, -⟩ := hx; exact hro
  obtain ⟨t0, h00, hk⟩ := allocator_acc hA hx hd hi hl
  obtain ⟨k0, s0, hs0⟩ := hA t0
  rw [h00] at hs0
  have hpos : ∃ i j y, 3 ≤ i ∧ (i, 2, j, y) ∈ positions (runs t0) := by
    rcases hk with ⟨b', u, he⟩ | ⟨a', u, he⟩ <;> obtain ⟨i, j, hr, hp, -⟩ := own_shape hA hx he <;>
      obtain rfl := (Prod.mk.inj hr).2 <;> exact ⟨_, j, _, by norm_num, hp⟩
  obtain ⟨i, j, y, hi4, hp⟩ := hpos
  obtain ⟨b, v, -, -, hfit, -, h42, -, h44⟩ := run_alloc hs0 hp hi4
  obtain ⟨g, hg⟩ := hx.own_event (ownAt_of_mem h42)
  obtain ⟨g4, hg4⟩ := hx.own_event (ownAt_of_mem h44)
  -- the allocation reads the launch's state: every other write of the word is the free, after it
  have hv : v = .tmem TmemState.init := alloc_rv hx h hg fun w _ hwl => by
    by_cases hwi : X.IsInit w
    · exact .inl hwi
    obtain ⟨t, ht, ⟨b', u, he⟩ | ⟨a', u, he⟩⟩ := allocator_acc hA hx hd hwi hwl
    · obtain rfl := KLaunch.line_th_eq (ht.trans h00.symm)
      exact .inr (.inl (alloc_one hA hx h00 he hg ⟨_, rfl⟩ ⟨_, rfl⟩))
    · obtain rfl := KLaunch.line_th_eq (ht.trans h00.symm)
      exact .inr (.inr (cause_of_po hro hg he (.inl (by norm_num))))
  -- the unit fits (`b < 16`)
  rw [hv] at hfit
  have hb : b < 16 := by simp [Val.fits, TmemState.fits, allocUnits, tmemCols, unitCols] at hfit; omega
  intro x hx'
  rcases hk with ⟨b', u, he⟩ | ⟨a', u, he⟩
  · obtain rfl : e = g := alloc_one hA hx h00 he hg ⟨_, rfl⟩ ⟨_, rfl⟩
    simp only [Exec.acc?, hg, Option.mem_def, Option.some.injEq] at hx'
    subst hx'
    simp [Op.defined, hv, Upd.eval, Cond.eval, TmemState.init, allocUnits, tmemCols, unitCols]
  -- the free reads the allocation's state, at the address lane 0 loaded, `32·b`
  obtain ⟨i', j', hr', hp', -⟩ := own_shape hA hx he
  obtain rfl := (Prod.mk.inj hr').2
  obtain ⟨va, a, hva, hld, ⟨v', h29⟩, -⟩ := run_free hs0 hp'
  obtain ⟨r, hr⟩ := hx.own_event (ownAt_of_mem hld)
  obtain ⟨f, hf⟩ := hx.own_event (ownAt_of_mem h29)
  obtain rfl : e = f := alloc_one hA hx h00 he hf ⟨_, rfl⟩ ⟨_, rfl⟩
  have hv' := dealloc_rv hx h hg hf hv fun w _ hwl => by
    by_cases hwi : X.IsInit w
    · exact .inl hwi
    obtain ⟨t, ht, ⟨b', u, he'⟩ | ⟨a', u, he'⟩⟩ := allocator_acc hA hx hd hwi hwl
    · obtain rfl := KLaunch.line_th_eq (ht.trans h00.symm)
      exact .inr (.inl (alloc_one hA hx h00 he' hg ⟨_, rfl⟩ ⟨_, rfl⟩))
    · obtain rfl := KLaunch.line_th_eq (ht.trans h00.symm)
      exact .inr (.inr (alloc_one hA hx h00 he' hf ⟨_, rfl⟩ ⟨_, rfl⟩))
  have e15 : bp 0 0 + 1 = bp 0 t0.2 + 1 := by rw [h00]
  rw [e15] at hr
  obtain rfl : va = .num (32 * b) := taddr_val hA (fun _ => .refl) hx hd h h00 hg4 hr
  have ha : a = 32 * b := by simp only [Loaded, Nat.reduceMul, Nat.reducePow] at hva; omega
  subst ha
  simp only [Exec.acc?, hf, Option.mem_def, Option.some.injEq] at hx'
  subst hx'
  simp [Op.defined, hv', Upd.eval, TmemState.holds, TmemState.init, List.getElem?_set, hb, allocUnits, tmemCols, unitCols]

/-- **The grant reads cells nobody holds** (`Val.unheld`, their launch state): no other write of a cell it covers comes
before it, the multiply's write of D being caused after it (`grant_cause`) and the free too (program order). -/
theorem grant_rv (hd : decodeKernelText text = .ok d) (h : X.Admitted) {g : E} {t0 : Th fill out} {b : Nat}
    {cs : List Loc} {u : Val} (hg : X.ev g = .own t0 (t0, 3) 3 (.acc ⟨cs, .rmw .weak (.alloc b 1) none u⟩))
    (h00 : (t0.2 : Nat) = 0) (hcs : ((launch fill out).env d t0.1 t0.2).span (32 * b) 128 32 = some cs) :
    u = .unheld := by
  classical
  have hro : X.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2 := by obtain ⟨-, -, -, -, hro, -⟩ := hx; exact hro
  have hgr : X.Reads g := by simp [Exec.Reads, Exec.acc?, hg, Op.reads]
  have hgi : ¬X.IsInit g := fun ⟨_, _, h'⟩ => by rw [hg] at h'; cases h'
  have hgnc : ¬X.IsNc g := fun ⟨_, _, _, _, _, h'⟩ => by rw [hg] at h'; cases h'
  have hrvg : X.rv g = u := by simp [Exec.rv, Exec.acc?, hg, Op.rv?]
  have hcell : ∀ l, X.In g l → ∃ c ln col, l = .cell c ln col := fun l hl =>
    span_cells hcs l (by simpa [Exec.In, Exec.fp, hg, Ev.fp] using hl)
  -- every source of the grant is a launch state
  have hsrc : ∀ w l, X.rf w l g → X.IsInit w := fun w l hrf => by
    by_contra hwi
    obtain ⟨hww, -, hwl, hgl⟩ := h.wf.rf_wf w l g hrf
    obtain ⟨c, ln, col, rfl⟩ := hcell _ hgl
    rcases cell_writer hA hx hww hwi hwl with ⟨t, b', cs', u', ht, -, he⟩ | ⟨t, a', cs', u', ht, -, he⟩ |
      ⟨t, i, x, a, rd, ds, vs, ws, h32, hi, -, -, he⟩
    · obtain rfl := KLaunch.line_th_eq (ht.trans h00.symm)
      obtain rfl : w = g := own_unique hA (fun _ => .refl) hx he hg (hx.upTo.own_lt he) 0 fun jj z hz _ => by
        simp only [Shape, Shape0, Shape1, SyncEv, BarEv, o0, h00, ↓reduceIte] at hz
        cases_type* Or And Exists <;> omega
      exact h.rf_self hrf hgi
    · obtain rfl := KLaunch.line_th_eq (ht.trans h00.symm)
      exact h.not_cause_rf hrf hgnc (cause_of_po hro hg he (.inl (by norm_num)))
    · obtain ⟨ii, jj, hr, -, hsh⟩ := own_shape hA hx hi
      obtain rfl : (15 : Nat) = ii := (Prod.mk.inj hr).2
      obtain ⟨a'', rfl⟩ : ∃ a'', x = .issue (.mma a'' (128, 8) []) := by
        simp only [Shape, Shape1, o32, h32, ↓reduceIte] at hsh
        rcases hsh with ⟨h1, -⟩ | ⟨-, h⟩
        · omega
        rcases h with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨-, h1, -⟩ | ⟨-, -, -, -, a'', rfl⟩ | ⟨-, h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
        all_goals first | exact ⟨_, rfl⟩ | omega
      have hlx : Loc.cell c ln col ∈ ds := by simpa [Exec.In, Exec.fp, he] using hwl
      exact h.not_cause_rf hrf hgnc (grant_cause hA hx hd h hg h00 h32 hi he hlx ⟨_, _, _, rfl⟩)
  -- so what it reads is a cell's launch state
  have hlen := (mapM_getElem? hcs).1
  obtain ⟨l0, hl0⟩ : ∃ l, l ∈ cs := List.exists_mem_of_length_pos (by rw [hlen]; simp)
  have hgl0 : X.In g l0 := by simp [Exec.In, Exec.fp, hg, Ev.fp, hl0]
  have hunheld : ∀ w l, X.rf w l g → X.wv w = .unheld := fun w l hrf => by
    obtain ⟨l', v0, he⟩ := hsrc w l hrf
    obtain ⟨-, -, hwl, hgl⟩ := h.wf.rf_wf w l g hrf
    have hl' : l = l' := by simpa [Exec.In, Exec.fp, he] using hwl
    subst hl'
    obtain ⟨c, ln, col, rfl⟩ := hcell _ hgl
    simp only [Exec.wv, he, hx.initial_value he]
    simp [KLaunch.prog, KLaunch.init, Loc.init]
  obtain ⟨w0, hrf0⟩ := h.wf.rf_total g l0 hgr hgl0
  have ret := h.wf.rv_wf g hgr
  obtain ⟨w', l', hw', hv⟩ := ret.object_source (ret.obj_of hrf0 (by rw [hunheld w0 l0 hrf0]; rfl))
  rw [← hrvg, ← hv, hunheld w' l' hw']

/-- **The grant is defined** on what it reads: an allocation on a cell nobody holds is its grant (`Upd.eval`). -/
theorem grant_defined (hd : decodeKernelText text = .ok d) (h : X.Admitted) {g : E} {t0 : Th fill out} {b : Nat}
    {cs : List Loc} {u : Val} (hg : X.ev g = .own t0 (t0, 3) 3 (.acc ⟨cs, .rmw .weak (.alloc b 1) none u⟩))
    (h00 : (t0.2 : Nat) = 0) (hcs : ((launch fill out).env d t0.1 t0.2).span (32 * b) 128 32 = some cs) :
    ∀ x ∈ X.acc? g, x.2.defined = true := by
  obtain rfl := grant_rv hA hx hd h hg h00 hcs
  intro x hx'
  simp only [Exec.acc?, hg, Option.mem_def, Option.some.injEq] at hx'
  subst hx'
  simp [Op.defined, Upd.eval]

/-- **Lane 0's frees of cells are one event**: the shape places one at its record and stage, at index 1. -/
theorem free_unique {e e' : E} {t0 : Th fill out} (h00 : (t0.2 : Nat) = 0) {a1 a2 : Nat} {cs1 cs2 : List Loc}
    {u1 u2 : Val} (h1 : ((launch fill out).env d t0.1 t0.2).span a1 128 32 = some cs1)
    (h2 : ((launch fill out).env d t0.1 t0.2).span a2 128 32 = some cs2)
    (he : X.ev e = .own t0 (t0, 28) 2 (.acc ⟨cs1, .rmw .weak (.dealloc a1 1) none u1⟩))
    (he' : X.ev e' = .own t0 (t0, 28) 2 (.acc ⟨cs2, .rmw .weak (.dealloc a2 1) none u2⟩)) : e = e' := by
  refine own_unique hA (fun _ => .refl) hx he he' (hx.upTo.own_lt he) 1 fun jj z hz hzy => ?_
  have hc1 : Loc.alloc 0 ∉ cs1 := fun hm => by obtain ⟨_, _, _, h'⟩ := span_cells h1 _ hm; cases h'
  have hc2 : Loc.alloc 0 ∉ cs2 := fun hm => by obtain ⟨_, _, _, h'⟩ := span_cells h2 _ hm; cases h'
  rw [h00] at hz
  simp only [Shape, Shape0, Shape1, SyncEv, BarEv] at hz
  unfold o0 o32 at hz
  rcases hzy with rfl | rfl <;> split_ifs at hz <;> cases_type* Or And Exists <;> first | omega | simp_all

/-- **The free of the cells reads a number**: it is the run's, at the address lane 0 loaded, `32·b` (`taddr_val`), so
it covers the cells the grant took, and the grant is caused before it (program order). So no cell's source is the
launch's state, which is coherence-before the grant (`Exec.CohCause`): each is the grant, leaving `Val.leftover`
(`grant_rv`), or the multiply's write of D, a number; neither an object's state, so the free reads a number
(`Exec.Returns`). -/
theorem free_rv (hd : decodeKernelText text = .ok d) (h : X.Admitted) {f : E} {t0 : Th fill out} {a : Nat}
    {cs : List Loc} {u : Val} (hf : X.ev f = .own t0 (t0, 28) 2 (.acc ⟨cs, .rmw .weak (.dealloc a 1) none u⟩))
    (h00 : (t0.2 : Nat) = 0) (hcs : ((launch fill out).env d t0.1 t0.2).span a 128 32 = some cs) :
    ∃ n, u = .num n := by
  classical
  have hro : X.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2 := by obtain ⟨-, -, -, -, hro, -⟩ := hx; exact hro
  obtain ⟨k0, s0, hs0⟩ := hA t0
  rw [h00] at hs0
  obtain ⟨i, j, hr, hpf, -⟩ := own_shape hA hx hf
  obtain rfl := (Prod.mk.inj hr).2
  obtain ⟨b, v, cg, ug, hfit, hcg, h42, h43, h44⟩ := run_alloc hs0 hpf (by norm_num)
  obtain ⟨va, a', hva, hld, -, cs', u', hcs', h29⟩ := run_free hs0 hpf
  -- The allocation's wait answered, so it read a Tensor Memory state, where its unit fits.
  obtain ⟨g2, hg2⟩ := hx.own_event (ownAt_of_mem h42)
  have hb : b < 16 := by
    have ans := h.blocks_answers hg2 rfl
    cases v <;> simp [Op.answers, Cond.eval, Val.fits, TmemState.fits, allocUnits, tmemCols, unitCols] at ans hfit ⊢
    omega
  rw [← h00] at hcg hcs'
  obtain ⟨g4, hg4⟩ := hx.own_event (ownAt_of_mem h44)
  obtain ⟨r, hr⟩ := hx.own_event (ownAt_of_mem hld)
  obtain ⟨g, hg⟩ := hx.own_event (ownAt_of_mem h43)
  obtain ⟨f', hf'⟩ := hx.own_event (ownAt_of_mem h29)
  -- the free is the run's, at `32·b`: on the grant's cells
  have e15 : bp 0 0 + 1 = bp 0 t0.2 + 1 := by rw [h00]
  rw [e15] at hr
  obtain rfl : va = .num (32 * b) := taddr_val hA (fun _ => .refl) hx hd h h00 hg4 hr
  have ha : a' = 32 * b := by simp only [Loaded, Nat.reduceMul, Nat.reducePow] at hva; omega
  subst ha
  obtain rfl : f = f' := free_unique hA hx h00 hcs hcs' hf hf'
  have hy := hf.symm.trans hf'
  simp only [Event.own.injEq, Ev.acc.injEq, true_and] at hy
  obtain ⟨rfl, hy⟩ := hy
  obtain rfl : cg = cs := Option.some.inj (hcg.symm.trans hcs')
  have hgi : ¬X.IsInit g := fun ⟨_, _, h'⟩ => by rw [hg] at h'; cases h'
  have hfi : ¬X.IsInit f := fun ⟨_, _, h'⟩ => by rw [hf] at h'; cases h'
  have hfnc : ¬X.IsNc f := fun ⟨_, _, _, _, _, h'⟩ => by rw [hf] at h'; cases h'
  have hfr : X.Reads f := by simp [Exec.Reads, Exec.acc?, hf, Op.reads]
  have hgw : X.Writes g := by simp [Exec.Writes, Exec.acc?, hg, Op.writes]
  have hgf : g ≠ f := fun e => by rw [e, hf] at hg; simp at hg
  have hcgf : X.Cause g f := cause_of_po hro hg hf (.inl (by norm_num))
  have hrvf : X.rv f = u := by simp [Exec.rv, Exec.acc?, hf, Op.rv?]
  -- no source of the free holds an object's state
  have hsrc : ∀ w l, X.rf w l f → (X.wv w).obj = false := fun w l hrf => by
    obtain ⟨hww, -, hwl, hfl⟩ := h.wf.rf_wf w l f hrf
    have hgl : X.In g l := by simpa [Exec.In, Exec.fp, hg, hf, Ev.fp] using hfl
    by_cases hwi : X.IsInit w
    · exact absurd hwi (rf_not_init h hgw hgl hgi hcgf hfi hfnc hgf hrf)
    obtain ⟨c, ln, col, rfl⟩ := span_cells hcs _ (by simpa [Exec.In, Exec.fp, hf, Ev.fp] using hfl)
    rcases cell_writer hA hx hww hwi hwl with ⟨t, b', cs'', u'', ht, hcs'', he⟩ | ⟨t, a'', cs'', u'', ht, hcs'', he⟩ |
      ⟨t, i, x, a, rd, ds, vs, ws, -, -, -, -, he⟩
    · obtain rfl := KLaunch.line_th_eq (ht.trans h00.symm)
      obtain rfl := grant_rv hA hx hd h he h00 hcs''
      simp [Exec.wv, Exec.acc?, he, Upd.eval, Val.obj]
    · obtain rfl := KLaunch.line_th_eq (ht.trans h00.symm)
      obtain rfl : w = f := free_unique hA hx h00 hcs'' hcs he hf
      exact (h.rf_self hrf hfi).elim
    · simp [Exec.wv, Exec.acc?, he, Val.obj]
  obtain ⟨n, hn⟩ := (h.wf.rv_wf f hfr).number hsrc
  exact ⟨n, hrvf.symm.trans hn⟩

/-- **The free of the cells is defined** on what it reads: a free of cells holding a number (`Upd.eval`). -/
theorem free_defined (hd : decodeKernelText text = .ok d) (h : X.Admitted) {f : E} {t0 : Th fill out} {a : Nat}
    {cs : List Loc} {u : Val} (hf : X.ev f = .own t0 (t0, 28) 2 (.acc ⟨cs, .rmw .weak (.dealloc a 1) none u⟩))
    (h00 : (t0.2 : Nat) = 0) (hcs : ((launch fill out).env d t0.1 t0.2).span a 128 32 = some cs) :
    ∀ x ∈ X.acc? f, x.2.defined = true := by
  obtain ⟨n, rfl⟩ := free_rv hA hx hd h hf h00 hcs
  intro x hx'
  simp only [Exec.acc?, hf, Option.mem_def, Option.some.injEq] at hx'
  subst hx'
  simp [Op.defined, Upd.eval]

/-- **Every write of Tensor Memory or its allocator is defined** on what it reads (`Exec.Invalid`'s first arm on
them): the allocator's word's updates (`alloc_defined`), the grant and the free of the cells (`grant_defined`,
`free_defined`), and the multiply's write of D, which reads nothing (`Op.defined`). -/
theorem tmem_writes_defined (hd : decodeKernelText text = .ok d) (h : X.Admitted) {e : E} (hi : ¬X.IsInit e)
    (hw : X.Writes e) (hl : (∃ c, X.In e (.alloc c)) ∨ ∃ c ln col, X.In e (.cell c ln col)) :
    ∀ x ∈ X.acc? e, x.2.defined = true := by
  rcases hl with ⟨c, hl⟩ | ⟨c, ln, col, hl⟩
  · exact alloc_defined hA hx hd h hi hl
  rcases cell_writer hA hx hw hi hl with ⟨t, b, cs, u, ht, hcs, he⟩ | ⟨t, a, cs, u, ht, hcs, he⟩ |
      ⟨t, i, x, a, rd, ds, vs, ws, -, -, -, -, he⟩
  · exact grant_defined hA hx hd h he ht hcs
  · exact free_defined hA hx hd h he ht hcs
  · intro y hy
    simp only [Exec.acc?, he, Option.mem_def, Option.some.injEq] at hy
    subst hy
    rfl


/-! ### What each event touches, and the arms it decides -/

/-- **What an event touches**: a global or parameter byte, a byte of the CTA's `tile`, `full` or `taddr`, a Tensor
Memory cell, a CTA barrier's word, a warp instance's word or an allocator's word. -/
theorem loc_kind (hd : decodeKernelText text = .ok d) {e : E} {l : Loc} (hl : X.In e l) (hi : ¬X.IsInit e) :
    l.ByteAt none ∨ (∃ nm b, l = .byte nm (some (0, none)) b) ∨ (∃ ln col, l = .cell 0 ln col) ∨
      ∃ c, l = .bar c 0 ∨ (∃ w m, l = .meet c w m) ∨ l = .alloc c := by
  cases hev : X.ev e with
  | init l' v => exact absurd ⟨l', v, hev⟩ hi
  | own t r k y =>
    clear hd
    have h0 : ∀ t : Th fill out, (t.1 : Nat) = 0 := fun t => KLaunch.line_cta t.1
    simp only [Exec.In, Exec.fp, hev] at hl
    obtain ⟨i, j, rfl, -, hsh⟩ := own_shape hA hx hev
    simp only [Shape, Shape0, Shape1, SyncEv, BarEv] at hsh
    cases_type* Or And Exists
    all_goals subst_vars
    all_goals try simp only [Ev.fp, Op.mapR, ta4, tile4, tileB, q4, p8, full8, KLaunch.env, Front.threadEnv, List.mem_map,
      List.mem_range, List.mem_cons, List.not_mem_nil, or_false] at hl
    all_goals first
      | (obtain ⟨_, _, rfl⟩ := hl; first | exact .inl rfl | exact .inr (.inl ⟨_, _, rfl⟩))
      | (subst hl; first
          | exact .inr (.inr (.inr ⟨_, .inl rfl⟩))
          | exact .inr (.inr (.inr ⟨_, .inr (.inl ⟨_, _, rfl⟩)⟩))
          | exact .inr (.inr (.inr ⟨_, .inr (.inr rfl)⟩)))
      | exact .inl (KLaunch.bytes_plain _ _ _ _ _ _ _ ‹_› _ hl)
      | (obtain ⟨ln, col, rfl⟩ := span_cta ‹_› _ hl; exact .inr (.inr (.inl ⟨ln, col, by simp [h0]⟩)))
      | (simp at hl; done)
  | unit i b' =>
    simp only [Exec.In, Exec.fp, hev] at hl
    have h0 : ∀ t : Th fill out, (t.1 : Nat) = 0 := fun t => KLaunch.line_cta t.1
    obtain ⟨t, n, x, hxi, ⟨-, rfl, a, rd, ds, vs, ws, hok, -, ⟨p, hp, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, -, v, rfl⟩ |
      ⟨-, -, a, ls, x', m, hc, -, l', hl', rfl⟩⟩ := unit_shape hA hx hev
    · obtain ⟨-, f, -, hrd, -⟩ := hok
      rw [h0 t] at hrd
      obtain ⟨j', -, rfl⟩ := mma_reads_tile hd hrd p.1 (List.of_mem_zip hp).1 _ hl
      exact .inr (.inl ⟨_, _, rfl⟩)
    · obtain ⟨-, -, -, -, hds, -⟩ := hok
      obtain ⟨ln, col, rfl⟩ := mmaCells_cta hds _ hl
      exact .inr (.inr (.inl ⟨ln, col, by simp [h0]⟩))
    · simp only [Access.signal, full8, List.mem_map, List.mem_range] at hl
      obtain ⟨_, _, rfl⟩ := hl
      exact .inr (.inl ⟨_, _, rfl⟩)
    · simp only [List.mem_singleton] at hl
      subst hl
      obtain ⟨ln, col, rfl⟩ := tcCells_cta hc _ hl'
      exact .inr (.inr (.inl ⟨ln, col, by simp [h0]⟩))

/-- **No access outside its CTA's lifetime**: every event acts for the launch's one CTA, and every shared byte it
touches is that CTA's (`loc_kind`). -/
theorem no_lifetime (hd : decodeKernelText text = .ok d) (hc : ∀ y l, ¬X.CancelIn y l) : ¬X.OutsideLifetime := by
  have hx' := hx
  obtain ⟨-, -, -, -, -, -, -, hsp, hho, -⟩ := hx'
  rintro ⟨y, l, hr, -⟩
  have remote := hr.resolve_right (hc y l)
  have hi := remote.not_init
  obtain ⟨-, hl, hsh, hor⟩ := remote
  apply hor
  have hy0 : X.originCta y = 0 := by
    cases hev : X.ev y with
    | init l v => exact absurd ⟨l, v, hev⟩ hi
    | own t r k x => simp [Exec.originCta, hev, (hx.own_cta hev).trans (KLaunch.one_cta _)]
    | unit i bd =>
      obtain ⟨t, n, x, hxi, -⟩ := unit_shape hA hx hev
      simp [Exec.originCta, hev, (hx.own_cta hxi).trans (KLaunch.one_cta _)]
  rw [hy0, hho]
  rw [hsp] at hsh
  rcases loc_kind hA hx hd hl hi with hp | ⟨nm, b, rfl⟩ | ⟨ln, col, rfl⟩ | ⟨c, rfl | ⟨w, m, rfl⟩ | rfl⟩
  · exact (Loc.home_gridByte hp).symm
  all_goals simp [KLaunch.prog, Vars.spaceOf, Loc.home] at hsh ⊢

/-- **No strong access of a `.local` byte** (`Exec.Invalid`'s third arm): no event touches a `.local` byte
(`loc_kind`). -/
theorem no_local (hd : decodeKernelText text = .ok d) : ¬∃ e l, X.strong e ∧ X.In e l ∧ X.space l = .local := by
  have hx' := hx
  obtain ⟨-, -, -, -, -, -, -, hsp, -⟩ := hx'
  rintro ⟨e, l, hst, hl, hloc⟩
  by_cases hi : X.IsInit e
  · obtain ⟨l', v, he⟩ := hi; simp [Exec.strong, Exec.scope?, he, Exec.acc?] at hst
  rw [hsp] at hloc
  rcases loc_kind hA hx hd hl hi with hp | ⟨nm, b, rfl⟩ | ⟨ln, col, rfl⟩ | ⟨c, rfl | ⟨w, m, rfl⟩ | rfl⟩
  · rcases d.V.spaceOf_gridByte hp with h | h <;> simp [KLaunch.prog, h] at hloc
  all_goals simp [KLaunch.prog, Vars.spaceOf] at hloc

/-- **No `ld.global.nc`**, so none of written data (`Exec.NcWritten`). -/
theorem no_nc : ¬X.NcWritten := by
  rintro ⟨i, w, ⟨t, r, k, fp, v, he⟩, -⟩
  obtain ⟨i', j, rfl, -, hsh⟩ := own_shape hA hx he
  simp [Shape, Shape0, Shape1, SyncEv, BarEv] at hsh

/-- **The commit's arrive-on reads `full`'s fresh state** (its first phase): lane 0's init (record 13) comes before its first arrival,
where thread 32 waited before its commit (`arr_at`), so the init is caused before the arrive-on (`init_cause`), and
`full`'s initial values are coherence-before the init; the init is so the arrive-on's only source (`full_writer`), and
it reads the init's state (`Admitted.rv_eq`). -/
theorem arrive_rv (hd : decodeKernelText text = .ok d) (h : X.Admitted) {c i : E} {t32 : Th fill out} {x : Ev Loc}
    {v : Val} (h32 : (t32.2 : Nat) = 32) (hi : X.ev i = .own t32 (t32, 16) 0 x)
    (hc : X.ev c = .unit i (.signal full8 (.mb 1 0) v)) : v = .mbar (MbState.fresh c1.1) := by
  classical
  -- lane 0's run passed its init: thread 32 waited at the first `bar.sync 0`, where lane 0 arrived (record 14)
  obtain ⟨t0, h00⟩ : ∃ t : Th fill out, (t.2 : Nat) = 0 :=
    ⟨(⟨0, by simp [KLaunch.nctas, KLaunch.line]⟩, ⟨0, by simp [KLaunch.nthreads, KLaunch.line]⟩), rfl⟩
  have h17 := hx.upTo.own_lt hi
  obtain ⟨-, bw, w, -, -, hbw'⟩ := bar_at hA (fun _ => .refl) hx hd h t32 (m := 0) (by norm_num)
    (by rw [show bp 0 t32.2 = 3 by simp [bp, h32]]; omega)
  obtain ⟨a0, ha0, -⟩ := arr_at hA (fun _ => .refl) hx hd h (m := 0) (by norm_num) ⟨_, _, _, hbw'⟩ t0 (.inr rfl)
  have h14 := hx.upTo.own_lt ha0
  rw [show bp 0 t0.2 = 13 by simp [bp, o0, h00]] at h14
  obtain ⟨k0, s0, hs0⟩ := hA t0
  rw [h00] at hs0
  obtain ⟨-, -, hi13⟩ := run_lead hs0 (by omega)
  obtain ⟨i0, hi0⟩ := hx.own_event (ownAt_of_mem hi13)
  -- the init is caused before the arrive-on
  have hcr : X.Reads c := by simp [Exec.Reads, Exec.acc?, hc, Access.signal, Op.reads]
  have hci : ¬X.IsInit c := fun ⟨_, _, h'⟩ => by rw [hc] at h'; cases h'
  have hcnc : ¬X.IsNc c := fun ⟨_, _, _, _, _, h'⟩ => by rw [hc] at h'; cases h'
  have hfp : X.fp c = full8 := by simp [Exec.fp, hc, Access.signal]
  have hfp0 : X.fp i0 = full8 := by simp [Exec.fp, hi0, Ev.fp]
  have hcause : X.Cause i0 c :=
    init_cause hA hx hd h hi0 h00 c hcr (fun l => by simp only [Exec.SameFp, Exec.In, hfp, hfp0]) hci
  have hiw : X.Writes i0 := by simp [Exec.Writes, Exec.acc?, hi0, Op.writes]
  have hii : ¬X.IsInit i0 := fun ⟨_, _, h'⟩ => by rw [hi0] at h'; cases h'
  have hic : i0 ≠ c := fun e => by rw [e, hc] at hi0; cases hi0
  -- every source of the arrive-on is the init
  have hsrc : ∀ w l, X.rf w l c → w = i0 := fun w l hrf => by
    obtain ⟨hww, -, hwl, hcl⟩ := h.wf.rf_wf w l c hrf
    have hl8 : l ∈ full8 := by simpa [Exec.In, hfp] using hcl
    have hil : X.In i0 l := by simp [Exec.In, hfp0, hl8]
    by_cases hwi : X.IsInit w
    · exact absurd hwi (rf_not_init h hiw hil hii hcause hci hcnc hic hrf)
    rcases full_writer hA hx hww hwi hwl hl8 with ⟨t, ht, hw'⟩ | ⟨t, i', x', v', ht, hi', hw'⟩
    · obtain rfl := KLaunch.line_th_eq (ht.trans h00.symm)
      exact own_unique hA (fun _ => .refl) hx hw' hi0 (hx.upTo.own_lt hw') 0 fun j z hz _ => by
        rw [h00] at hz
        simp only [Shape, Shape0, Shape1, SyncEv, BarEv] at hz
        unfold o0 o32 at hz
        split_ifs at hz <;> cases_type* Or And Exists <;> omega
    · obtain rfl := KLaunch.line_th_eq (ht.trans h32.symm)
      obtain rfl : i' = i := own_unique hA (fun _ => .refl) hx hi' hi (hx.upTo.own_lt hi') 0 fun j z hz _ => by
        rw [h32] at hz
        simp only [Shape, Shape0, Shape1, SyncEv, BarEv] at hz
        unfold o0 o32 at hz
        split_ifs at hz <;> cases_type* Or And Exists <;> omega
      obtain rfl := commit_unique hA hx hw' hc hi h32
      exact (h.rf_self hrf hci).elim
  -- so it reads the init's state, `full`'s first phase
  have hall : ∀ l, X.In c l → X.rf i0 l c := fun l hl => by
    obtain ⟨w, hrf⟩ := h.wf.rf_total c l hcr hl
    rwa [← hsrc w l hrf]
  have hrv := h.rv_eq hcr hall (by rw [hfp, hfp0])
    (Or.inl ⟨by simp [Exec.wv, hi0, Exec.acc?, Val.obj], by rw [hfp]; simp [full8]⟩)
  have hv : X.rv c = v := by simp [Exec.rv, Exec.acc?, hc, Access.signal, Op.rv?]
  rw [← hv, hrv]
  simp [Exec.wv, hi0, Exec.acc?]

/-- **No update outside its phase window** (`Exec.UnwaitedPhase`): the only mbarrier update is the commit's arrive-on, which
reads `full`'s first phase (`arrive_rv`); every other update is the allocator's, a barrier's or a warp instance's. -/
theorem no_window (hd : decodeKernelText text = .ok d) (h : X.Admitted) : ¬X.UnwaitedPhase := by
  rintro ⟨a, hu, hph, -⟩
  cases hev : X.ev a with
  | init l v => simp [Exec.mbUpdate, Exec.upd?, hev, Exec.acc?] at hu
  | own t r k y =>
    clear hd h
    obtain ⟨i, j, rfl, -, hsh⟩ := own_shape hA hx hev
    simp only [Shape, Shape0, Shape1, SyncEv, BarEv] at hsh
    cases_type* Or And Exists
    all_goals subst_vars
    all_goals simp [Exec.mbUpdate, Exec.upd?, hev, Exec.acc?, Op.mapR] at hu
  | unit i b =>
    obtain ⟨t, n, x, hxi, ⟨-, rfl, a', rd, ds, vs, ws, -, -, ⟨p, -, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨h32, rfl, v, rfl⟩ |
      ⟨-, -, a', ls, x', m, -, -, l, -, rfl⟩⟩ := unit_shape hA hx hev
    · simp [Exec.mbUpdate, Exec.upd?, hev, Exec.acc?] at hu
    · simp [Exec.mbUpdate, Exec.upd?, hev, Exec.acc?] at hu
    · have hv : X.rv a = v := by simp [Exec.rv, Exec.acc?, hev, Access.signal, Op.rv?]
      rw [hv, arrive_rv hA hx hd h h32 hxi hev] at hph
      simp [Val.phase, MbState.fresh] at hph
    · simp [Exec.mbUpdate, Exec.upd?, hev, Exec.acc?] at hu

end Exec

#print axioms allocator_acc
#print axioms alloc_rv
#print axioms dealloc_rv
#print axioms alloc_defined
#print axioms grant_rv
#print axioms grant_defined
#print axioms free_rv
#print axioms free_defined
#print axioms tmem_writes_defined
#print axioms loc_kind
#print axioms no_lifetime
#print axioms no_local
#print axioms no_nc
#print axioms arrive_rv
#print axioms no_window

end Lachesis.MmaHandoff
