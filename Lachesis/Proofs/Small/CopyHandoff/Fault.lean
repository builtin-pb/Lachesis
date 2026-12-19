import Proofs.Small.CopyHandoff.Facts
import Proofs.Kit.Faults

/-!
# The bulk copy hand-off has no fault

`Kernel.lean`'s kernel, in every admitted execution of runs of its threads stopped anywhere, for every launch
`defined` covers whose input's 16 bytes the launch initializes (`no_fault`). A thread past its wait loop means the copy
was issued: the wait returned, which needs `flag`'s updates to complete its first phase (`Copy.tx_wait` over `f8_tx`),
and only the arrive and the complete-tx together do (`wait_copy`); so every access that needs the copy's facts
(`Facts.lean`'s section `Copy`) has them (`copy_ctx`). The arms are then `Proofs/Kit/Faults.lean`'s: the race
table (`Exec.no_race_of`): `flag`'s init before its reads (`f8_cause`), its other accesses atomic, the barrier words'
accesses atomic, the copy's write before each slot load and its read before each store (`copy_cause`), the stores of
distinct threads at distinct bytes (`store_fp`), a parameter no allocation; the leftover table
(`Exec.no_leftover_of`): a parameter load reads its argument, the copy the input, initialized (`hin`, as `output`'s:
reading leftover contents faults, D-LO), and a slot load the copy's write, caused before it; and `flag`'s history
(`Copy.tx_read`, `tx_state`, `tx_defined`) for `UnwaitedPhase` and `Invalid`. `OutsideLifetime`, `Leak` and `NcWritten` follow from
the events' kinds (`mem_kind`, `loc_kind`, `wv_val`).
-/

namespace Lachesis.CopyHandoff

open Lachesis Lachesis.Front Lachesis.Exec

set_option linter.unusedSectionVars false

section Fault

variable {d : KDecoded} {B src dst : Nat} {allocs : List Alloc} {runs : Th B src dst allocs → List (StepOut Loc)}
  (hA : ∀ th, ∃ k s, ann ((launch B src dst allocs).env d th.1 th.2) th.2 k s (runs th))
  {E : Type} {X : Exec (ids (Th B src dst allocs) Nat Nat Loc) E}
  (hx : ((launch B src dst allocs).prog d).Executes runs X)
include hA hx

/-! ### The copy, wherever a thread is past its wait -/

/-- **Thread 0's init, before any thread is past the barrier**: every thread arrived at the barrier's word (`BarWord.arrived`),
thread 0 at its record 6, after its init (`stop_ini`). -/
theorem ini_of (h : X.Admitted) {y : E} {t : Th B src dst allocs} {i k : Nat} {x : Ev Loc}
    (hy : X.ev y = .own t (t, i) k x) (hi : 5 < i) :
    ∃ (t0 : Th B src dst allocs) (i0 : E), (t0.2 : Nat) = 0 ∧ X.ev i0 = .own t0 (t0, 4) 0 (.acc ⟨f8, .fresh c1⟩) := by
  classical
  have hB0 : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (KLaunch.tid_lt t.2)
  let t0 := th0 (src := src) (dst := dst) (allocs := allocs) hB0
  obtain ⟨b, q, w, hb⟩ := bar_wait hA hx hy hi
  obtain ⟨a, ⟨r, ka, u, ha⟩, -⟩ := (bar_word hA hx).arrived h ⟨_, _, _, hb⟩ t0
    (by obtain ⟨-, -, -, -, -, hcta, -⟩ := hx; rw [hcta]; exact KLaunch.one_cta t0)
  obtain ⟨ia, ja, rfl, hsh⟩ := (ev_shape hA).own hx.upTo ha
  obtain ⟨rfl, rfl⟩ := round_at hsh
  have hx' := hx
  obtain ⟨name, -, -, hn, -⟩ := hx'
  obtain ⟨n, jj, hr, -, hj⟩ := Prog.own_name hn ha
  obtain rfl := (Prod.mk.inj hr).2
  simp only [ownAt, Option.bind_eq_some_iff] at hj
  obtain ⟨rr, hrr, -⟩ := hj
  obtain ⟨kk, s, hAt⟩ := hA t0
  have h4 := stop_ini (k := kk) (s := s) (env := (launch B src dst allocs).env d t0.1 t0.2) hAt (by norm_num) hrr
  obtain ⟨i0, hi0⟩ := hx.own_of h4 (k := 0) (j := 0) rfl
  exact ⟨t0, i0, rfl, hi0⟩

/-- **A wait that returned means the copy was issued**: the wait read a completed first phase of `flag`, so its updates
count one arrival and no transaction (`Copy.tx_wait` over `f8_tx`), which the arrive alone (16 bytes expected) does not:
the copy's complete-tx is an update. -/
theorem wait_copy (h : X.Admitted) {q : E} {t : Th B src dst allocs} {w : Val}
    (hq : X.ev q = .own t (t, 7 + off t.2) 1 (.acc ⟨f8, .read (.strong .acquire .cta) (.wait (.parity false)) w⟩)) :
    ∃ (t0 : Th B src dst allocs) (ls : List Loc) (v w' : Val), (t0.2 : Nat) = 0 ∧ (runs t0)[8]? = some (cp ls v w') := by
  classical
  obtain ⟨t0, i0, ht0, hi0⟩ := ini_of hA hx h hq (by omega)
  obtain ⟨A, hAc, hw, harr, hs, hok, hlast⟩ := f8_tx hA hx ht0 hi0
  have hql : X.SameFp q i0 := fun l => by simp [Exec.In, Exec.fp, hq, hi0, Ev.fp]
  obtain ⟨h1, h2⟩ := Copy.tx_wait h hw hi0 (l0 := .byte "flag" (some (0, none)) 0) (by simp [f8])
    (fun b hr hl hi => f8_cause hA hx h ht0 hi0 hr hl hi) harr hs hok hlast hq hql
  by_cases hsg : ∃ a ∈ A, ∃ j w, X.ev a = .unit j (.signal f8 (.mb 0 (-16)) w)
  · obtain ⟨a, -, j, w, ha⟩ := hsg
    obtain ⟨t1, ls, v, w', -, -, -, ht1, h8, -⟩ := unit_of hA hx ha
    exact ⟨t1, ls, v, w', ht1, h8⟩
  · push Not at hsg
    have harr16 : ∀ a ∈ A, arrOf X a = 1 ∧ txOf X a = 16 := fun a ha => by
      rcases (hAc a).1 ha with ⟨va, h⟩ | ⟨j, w, h⟩
      · simp [arrOf, txOf, Exec.upd?, h, Exec.acc?]
      · exact absurd h (hsg a ha j w)
    rw [Finset.sum_congr rfl fun a ha => (harr16 a ha).2] at h2
    rw [Finset.sum_congr rfl fun a ha => (harr16 a ha).1] at h1
    simp only [Finset.sum_const, nsmul_eq_mul, Nat.cast_id, mul_one] at h1 h2
    have : A.card = 0 := by omega
    simp [this, c1] at h1

/-- **The copy's events**, where thread 0 issued it: thread 0's init and arrive before it (`stop_copy`), its issue
and its unit's three events (`Prog.Executes.tile_events`), every unit's event one of them (`unit_of`): `Facts.lean`'s
section `Copy`'s premises. -/
theorem copy_ctx (hB0 : 0 < B) {t0 : Th B src dst allocs} (ht0 : (t0.2 : Nat) = 0) {ls : List Loc} {v w : Val}
    (h8 : (runs t0)[8]? = some (cp ls v w)) :
    ∃ (i0 am j rd c sg : E) (va : Val), X.ev i0 = .own (th0 hB0) (th0 hB0, 4) 0 (.acc ⟨f8, .fresh c1⟩) ∧
      X.ev am = .own (th0 hB0) (th0 hB0, 7) 0 (.acc ⟨f8, .rmw (.strong (.relaxed, .release) .cta) (.mb 1 16) (some .ret) va⟩) ∧
      X.ev j = .own (th0 hB0) (th0 hB0, 8) 0 (.issue .bulkMb) ∧ X.ev rd = .unit j ⟨ls, .read .weak (.feed .src) v⟩ ∧
      X.ev c = .unit j ⟨s16, .copy rd⟩ ∧ X.ev sg = .unit j (.signal f8 (.mb 0 (-16)) w) ∧
      (∀ e i b, X.ev e = .unit i b → i = j ∧ (e = rd ∨ e = c ∨ e = sg)) ∧ (∀ l ∈ ls, l.ByteAt none) := by
  obtain rfl : t0 = th0 hB0 := KLaunch.line_th_eq ht0
  obtain ⟨kk, s, hAt⟩ := hA (th0 hB0)
  obtain ⟨q0, ls', w0, v', va, w'', hb0, -, -, h4, h7, he⟩ := stop_copy (k := kk) (s := s) hAt h8
  obtain rfl : ls = ls' := by
    simp only [cp, tileRec, List.isEmpty_nil, ↓reduceIte, List.append_nil, StepOut.mk.injEq] at he
    simp at he; exact he.1.1
  obtain ⟨i0, hi0⟩ := hx.own_of h4 (k := 0) (j := 0) rfl
  obtain ⟨am, ham⟩ := hx.own_of h7 (k := 0) (j := 0) rfl
  obtain ⟨j, rd, c, sg, z, hj, hrd, hc, hsg, -, h1, hu⟩ := hx.tile_events (show (runs (th0 hB0))[8]? = some
    (tileRec ls s16 f8 [] 16 v w) from h8)
  simp only [ne_eq, not_true_eq_false, eq_self_iff_true, false_and, or_false] at hu
  refine ⟨i0, am, j, rd, c, sg, va, hi0, ham, hj, hrd, hc, hsg, fun e i b he => ?_,
    KLaunch.bytes_plain _ _ _ _ _ _ _ hb0⟩
  obtain ⟨t1, -, -, -, -, -, -, ht1, -, -, hi, -, -, -, -⟩ := unit_of hA hx he
  obtain rfl : t1 = th0 hB0 := KLaunch.line_th_eq ht1
  obtain rfl := h1 i _ hi
  exact ⟨rfl, hu e b he⟩

/-! ### The barrier's words -/

/-- **A barrier word's events**: a location no byte is the CTA's barrier word (`bar_word`) or a warp's meeting word,
whose events are arrivals, meetings and waits for a count (`Counted`). -/
theorem word_ev {e : E} {l : Loc} (hl : X.In e l) (hb : ∀ p, ¬l.ByteAt p) (hi : ¬X.IsInit e) :
    l = .bar 0 0 ∨ ∃ w : Nat, l = .meet 0 w 0 ∧ (X.Arrival l e ∨
      (∃ t r k o i, X.ev e = .own t r k (.meet l o i)) ∨
      ∃ t r k s n v, X.ev e = .own t r k (.acc ⟨[l], .read s (.wait (.reached n)) v⟩)) := by
  cases hev : X.ev e with
  | init l' v => exact absurd ⟨l', v, hev⟩ hi
  | own t r k x =>
    obtain ⟨i, jj, rfl, hsh⟩ := (ev_shape hA).own hx.upTo hev
    simp only [Exec.In, Exec.fp, hev] at hl
    simp only [Shape, (bar_env t).1, meet_env t] at hsh
    rcases hsh with ⟨rfl, rfl, rfl, v, rfl⟩ | ⟨rfl, rfl, rfl, v, rfl⟩ | ⟨ht, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, ins, rfl⟩ | ⟨rfl, rfl, rfl, u0, rfl⟩ | ⟨rfl, rfl, rfl, v, rfl⟩ | ⟨rfl, rfl, rfl, u, rfl⟩ |
      ⟨rfl, rfl, rfl, q, v, rfl⟩ | ⟨ht, rfl, rfl, rfl, v, rfl⟩ | ⟨ht, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, v, rfl⟩ |
      ⟨rfl, rfl, rfl, v, rfl⟩ | ⟨rfl, rfl, rfl, v, rfl⟩ | ⟨rfl, rfl, rfl, q, ls, n, hls, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    all_goals try (simp only [Ev.fp, p0, p1, f8, sw, List.mem_map] at hl; obtain ⟨_, _, rfl⟩ := hl
                   exact (hb _ rfl).elim)
    all_goals try (simp [Ev.fp] at hl; done)
    · simp only [Ev.fp, List.mem_singleton] at hl; subst hl
      exact .inr ⟨_, rfl, .inr (.inl ⟨t, _, _, _, _, rfl⟩)⟩
    · simp only [Ev.fp, List.mem_singleton] at hl; subst hl
      exact .inr ⟨_, rfl, .inl ⟨t, _, _, _, _, hev⟩⟩
    · simp only [Ev.fp, List.mem_singleton] at hl; subst hl
      exact .inr ⟨_, rfl, .inr (.inr ⟨t, _, _, _, _, _, rfl⟩)⟩
    · simp only [Ev.fp, List.mem_singleton] at hl; exact .inl hl
    · simp only [Ev.fp, List.mem_singleton] at hl; exact .inl hl
    · exact (hb none (KLaunch.bytes_plain _ _ _ _ _ _ _ hls _ (by simpa [Ev.fp] using hl))).elim
  | unit i bd =>
    obtain ⟨-, ls, v, w, rd, c, sg, -, -, hls, -, hrd, hc, hsg, hu⟩ := unit_of hA hx hev
    rcases hu e bd hev with rfl | rfl | rfl
    · exact (hb none (hls _ (by simpa [Exec.In, Exec.fp, hrd] using hl))).elim
    · simp only [Exec.In, Exec.fp, hc, s16, List.mem_map] at hl
      obtain ⟨_, _, rfl⟩ := hl
      exact (hb _ rfl).elim
    · simp only [Exec.In, Exec.fp, hsg, Access.signal, f8, List.mem_map] at hl
      obtain ⟨_, _, rfl⟩ := hl
      exact (hb _ rfl).elim

/-- **A thread arrives at a counted word at most once**: at its warp's meeting word, at record 6's first stage. -/
theorem word_one {l : Loc} (t : Th B src dst allocs) (a a' : E)
    (ha : ∃ r k s u, X.ev a = .own t r k (.acc ⟨[l], .rmw s .rendezvousArrive none u⟩))
    (ha' : ∃ r k s u, X.ev a' = .own t r k (.acc ⟨[l], .rmw s .rendezvousArrive none u⟩)) : a = a' := by
  obtain ⟨r, k, s, u, he⟩ := ha
  obtain ⟨r', k', s', u', he'⟩ := ha'
  have hx' := hx
  obtain ⟨name, hinj, -, hn, -⟩ := hx'
  obtain ⟨n, j, rfl, hnm, hj⟩ := Prog.own_name hn he
  obtain ⟨n', j', rfl, hnm', hj'⟩ := Prog.own_name hn he'
  have hs := shape (hA t).choose_spec.choose_spec (ownAt_mem hj)
  have hs' := shape (hA t).choose_spec.choose_spec (ownAt_mem hj')
  simp only [Shape] at hs hs'
  have key : ∀ {n k j s u}, Shape ((launch B src dst allocs).env d t.1 t.2) t.2 n k j
      (.acc ⟨[l], .rmw s .rendezvousArrive none u⟩) → n = 5 ∧ k = 0 ∧ j = 1 := by
    intro n k j s u h
    simp only [Shape] at h
    rcases h with ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨h1, h2, h3, _, h⟩ |
      ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
      ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ | ⟨_, _, _, _, _, _, _, h⟩ | ⟨_, _, _, h⟩
    all_goals try simp only [Ev.acc.injEq, Access.mk.injEq, reduceCtorEq, and_false, List.cons.injEq] at h
    all_goals try (simp [Op.rmw.injEq] at h; done)
    exact ⟨h1, h2, h3⟩
  obtain ⟨rfl, rfl, rfl⟩ := key hs
  obtain ⟨rfl, rfl, rfl⟩ := key hs'
  exact hinj (hnm.trans hnm'.symm)

/-- **A warp's meeting word is counted** (`Exec.Counted`): its initial value counts no arrival, and its events are
arrivals, meetings and waits for a count (`word_ev`). -/
theorem word_counted (w : Nat) : X.Counted (.meet 0 w 0) := by
  refine ⟨fun w0 hw hwl => ?_, fun e he hei => ?_⟩
  · obtain ⟨l', v, he⟩ := hw
    obtain rfl : Loc.meet 0 w 0 = l' := by simpa [Exec.In, Exec.fp, he] using hwl
    rw [Exec.wv, he, hx.initial_value he]
    simp [KLaunch.prog, KLaunch.init, Loc.init]
  · rcases word_ev hA hx he (fun _ h => h) hei with h | ⟨_, -, h⟩
    · cases h
    · exact h

/-- **A warp's meeting word's reads return a count** (`Exec.Counted.rv_arrived`). -/
theorem word_rv (h : X.Admitted) {b : E} {w : Nat} (hr : X.Reads b) (hl : X.In b (.meet 0 w 0))
    (hi : ¬X.IsInit b) : ∃ k, X.rv b = .arrived k := by
  classical
  obtain ⟨A, hA', -⟩ := arrivals (fun t a => ∃ r k s u, X.ev a = .own t r k (.acc ⟨[.meet 0 w 0], .rmw s .rendezvousArrive none u⟩)) (word_one hA hx)
  exact (word_counted hA hx w).rv_arrived h hA' hr hl

/-! ### The accesses -/

/-- **A memory access**: a parameter load (records 1, 2), thread 0's init and arrive, a barrier word's arrival or wait
(record 6), a test or wait of `flag` (record `7 + off`), a slot load, a store, or the copy's read, write or
complete-tx. -/
theorem mem_kind {e : E} (hm : X.IsMemOp e) (hi : ¬X.IsInit e) :
    (∃ (t : Th B src dst allocs) (i : Nat) (ps : List Loc) (v : Val), i < 5 ∧ (ps = p0 ∨ ps = p1) ∧
      X.ev e = .own t (t, i) 0 (.acc ⟨ps, .read .weak .ret v⟩)) ∨
    (∃ t : Th B src dst allocs, (t.2 : Nat) = 0 ∧ X.ev e = .own t (t, 4) 0 (.acc ⟨f8, .fresh c1⟩)) ∨
    (∃ (t : Th B src dst allocs) (k : Nat) (l : Loc) (x : Op Empty .thread), X.ev e = .own t (t, 5) k (.acc ⟨[l], x⟩) ∧ x.obj = true ∧
      ∀ p, ¬l.ByteAt p) ∨
    (∃ (t : Th B src dst allocs) (va : Val), (t.2 : Nat) = 0 ∧
      X.ev e = .own t (t, 7) 0 (.acc ⟨f8, .rmw (.strong (.relaxed, .release) .cta) (.mb 1 16) (some .ret) va⟩)) ∨
    (∃ (t : Th B src dst allocs) (v : Val),
      X.ev e = .own t (t, 7 + off t.2) 0 (.acc ⟨f8, .read (.strong .relaxed .cta) (.test (.parity false)) v⟩)) ∨
    (∃ (t : Th B src dst allocs) (w : Val),
      X.ev e = .own t (t, 7 + off t.2) 1 (.acc ⟨f8, .read (.strong .acquire .cta) (.wait (.parity false)) w⟩)) ∨
    (∃ (t : Th B src dst allocs) (v : Val), X.ev e = .own t (t, 12 + off t.2) 0 (.acc ⟨(sw (t.2 % 4)), .read .weak .ret v⟩)) ∨
    (∃ (t : Th B src dst allocs) (q : Nat) (ls : List Loc) (n : Nat), X.ev e = .own t (t, 15 + off t.2) 0 (.acc ⟨ls, .write .weak n⟩) ∧
      ((launch B src dst allocs).env d t.1 t.2).bytes (.sp .global) 4 4 (gaddr q t.2 % 2 ^ 64) = some ls) ∨
    (∃ i ls v, X.ev e = .unit i ⟨ls, .read .weak (.feed .src) v⟩) ∨ (∃ i rd, X.ev e = .unit i ⟨s16, .copy rd⟩) ∨
    ∃ i w, X.ev e = .unit i (.signal f8 (.mb 0 (-16)) w) := by
  cases hev : X.ev e with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own t r k x =>
    obtain ⟨i, jj, rfl, hsh⟩ := (ev_shape hA).own hx.upTo hev
    have hnb : ∀ l p, (l = ((launch B src dst allocs).env d t.1 t.2).meet 0 ∨
        l = ((launch B src dst allocs).env d t.1 t.2).bar 0) → ¬l.ByteAt p := by
      rintro l p (rfl | rfl) <;> simp [KLaunch.env, Front.threadEnv]
    simp only [Shape] at hsh
    rcases hsh with ⟨rfl, rfl, rfl, v, rfl⟩ | ⟨rfl, rfl, rfl, v, rfl⟩ | ⟨ht, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, ins, rfl⟩ | ⟨rfl, rfl, rfl, u0, rfl⟩ | ⟨rfl, rfl, rfl, v, rfl⟩ | ⟨rfl, rfl, rfl, u, rfl⟩ |
      ⟨rfl, rfl, rfl, q, v, rfl⟩ | ⟨ht, rfl, rfl, rfl, v, rfl⟩ | ⟨ht, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, v, rfl⟩ |
      ⟨rfl, rfl, rfl, v, rfl⟩ | ⟨rfl, rfl, rfl, v, rfl⟩ | ⟨rfl, rfl, rfl, q, ls, n, hls, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    all_goals try (simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, hev] at hm; done)
    · exact .inl ⟨t, 0, p0, v, by norm_num, .inl rfl, rfl⟩
    · exact .inl ⟨t, 1, p1, v, by norm_num, .inr rfl, rfl⟩
    · exact .inr (.inl ⟨t, ht, rfl⟩)
    · exact .inr (.inr (.inl ⟨t, 0, _, _, rfl, rfl, fun p => hnb _ p (.inl rfl)⟩))
    · exact .inr (.inr (.inl ⟨t, 1, _, _, rfl, rfl, fun p => hnb _ p (.inl rfl)⟩))
    · exact .inr (.inr (.inl ⟨t, 2, _, _, rfl, rfl, fun p => hnb _ p (.inr rfl)⟩))
    · exact .inr (.inr (.inl ⟨t, 3, _, _, rfl, rfl, fun p => hnb _ p (.inr rfl)⟩))
    · exact .inr (.inr (.inr (.inl ⟨t, v, ht, rfl⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨t, v, rfl⟩))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨t, v, rfl⟩)))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨t, v, rfl⟩))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨t, q, ls, n, rfl, hls⟩)))))))
  | unit i bd =>
    obtain ⟨-, ls, v, w, rd, c, sg, -, -, -, -, hrd, hc, hsg, hu⟩ := unit_of hA hx hev
    rcases hu e bd hev with rfl | rfl | rfl
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, ls, v, hev.symm.trans hrd⟩))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨i, rd, hev.symm.trans hc⟩)))))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨i, w, hev.symm.trans hsg⟩)))))))))

/-- **A thread past its wait loop waited**: its record `7 + off`'s wait is an event (`stop_wait`). -/
theorem past_wait {y : E} {t : Th B src dst allocs} {i k : Nat} {x : Ev Loc} (hy : X.ev y = .own t (t, i) k x)
    (hi : 7 + off t.2 < i) :
    ∃ q w, X.ev q = .own t (t, 7 + off t.2) 1 (.acc ⟨f8, .read (.strong .acquire .cta) (.wait (.parity false)) w⟩) := by
  have hx' := hx
  obtain ⟨name, -, -, hn, -⟩ := hx'
  obtain ⟨n, j, hr, -, hj⟩ := Prog.own_name hn hy
  obtain rfl := (Prod.mk.inj hr).2
  simp only [ownAt, Option.bind_eq_some_iff] at hj
  obtain ⟨rr, hrr, -⟩ := hj
  obtain ⟨kk, s, hAt⟩ := hA t
  obtain ⟨v, w, h7⟩ := stop_wait hAt hi hrr
  obtain ⟨q, hq⟩ := hx.own_event (t := t) (i := 7 + off t.2) (k := 1) (j := 0)
    (x := .acc ⟨f8, .read (.strong .acquire .cta) (.wait (.parity false)) w⟩) (by simp [ownAt, h7, wt])
  exact ⟨q, w, hq⟩

/-- **The copy's write and its source read, and a thread's access past its wait**: the copy was issued
(`wait_copy`, `copy_ctx`) and its accesses are caused before the access (`copy_cause`). -/
theorem past_copy (h : X.Admitted) {y : E} {t : Th B src dst allocs} {i k : Nat} {fp : List Loc} {a : Op Empty .thread}
    (hy : X.ev y = .own t (t, i) k (.acc ⟨fp, a⟩)) (hi : 7 + off t.2 < i) :
    ∃ (hB0 : 0 < B) (i0 am j rd c sg : E) (va vr w' : Val) (ls0 : List Loc),
      X.ev i0 = .own (th0 hB0) (th0 hB0, 4) 0 (.acc ⟨f8, .fresh c1⟩) ∧
      X.ev am = .own (th0 hB0) (th0 hB0, 7) 0 (.acc ⟨f8, .rmw (.strong (.relaxed, .release) .cta) (.mb 1 16) (some .ret) va⟩) ∧
      X.ev j = .own (th0 hB0) (th0 hB0, 8) 0 (.issue .bulkMb) ∧ X.ev rd = .unit j ⟨ls0, .read .weak (.feed .src) vr⟩ ∧
      X.ev c = .unit j ⟨s16, .copy rd⟩ ∧ X.ev sg = .unit j (.signal f8 (.mb 0 (-16)) w') ∧
      (∀ e i b, X.ev e = .unit i b → i = j ∧ (e = rd ∨ e = c ∨ e = sg)) ∧ (∀ l ∈ ls0, l.ByteAt none) ∧
      X.Cause c y ∧ X.Cause rd y := by
  obtain ⟨q, w, hq⟩ := past_wait hA hx hy hi
  obtain ⟨t0, ls, v, w', ht0, h8⟩ := wait_copy hA hx h hq
  have hB0 : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (KLaunch.tid_lt t.2)
  obtain ⟨i0, am, j, rd, c, sg, va, hi0, ham, hj, hrd, hc, hsg, hu, hls⟩ := copy_ctx hA hx hB0 ht0 h8
  exact ⟨hB0, i0, am, j, rd, c, sg, va, v, w', ls, hi0, ham, hj, hrd, hc, hsg, hu, hls,
    copy_cause hA hx hB0 hi0 ham hj hrd hc hsg hu hls h hq hy hi⟩

/-- **The locations the events touch**: a global or parameter byte, a byte of CTA 0's shared memory, the CTA's barrier
word or a warp's meeting word. -/
theorem loc_kind {e : E} {l : Loc} (hl : X.In e l) (hi : ¬X.IsInit e) :
    l.ByteAt none ∨ (∃ nm b, l = .byte nm (some (0, none)) b) ∨ l = .bar 0 0 ∨
      ∃ w, l = .meet 0 w 0 := by
  by_cases hb : ∃ p, l.ByteAt p
  swap
  · push Not at hb
    rcases word_ev hA hx hl hb hi with h | ⟨w, h, -⟩
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr ⟨w, h⟩))
  cases hev : X.ev e with
  | init l v => exact absurd ⟨l, v, hev⟩ hi
  | own t r k x =>
    obtain ⟨i, jj, rfl, hsh⟩ := (ev_shape hA).own hx.upTo hev
    simp only [Exec.In, Exec.fp, hev] at hl
    simp only [Shape] at hsh
    rcases hsh with ⟨-, -, -, v, rfl⟩ | ⟨-, -, -, v, rfl⟩ | ⟨-, -, -, -, rfl⟩ | ⟨-, -, -, ins, rfl⟩ | ⟨-, -, -, u0, rfl⟩ |
      ⟨-, -, -, v, rfl⟩ | ⟨-, -, -, u, rfl⟩ | ⟨-, -, -, q, v, rfl⟩ | ⟨-, -, -, -, v, rfl⟩ | ⟨-, -, -, -, rfl⟩ |
      ⟨-, -, -, v, rfl⟩ | ⟨-, -, -, v, rfl⟩ | ⟨-, -, -, v, rfl⟩ | ⟨-, -, -, q, ls, n, hls, rfl⟩ | ⟨-, -, -, rfl⟩
    all_goals simp only [Ev.fp, p0, p1, f8, sw, List.mem_map, List.mem_singleton, List.not_mem_nil, KLaunch.env, Front.threadEnv,
      reduceCtorEq] at hl
    all_goals first
      | (obtain ⟨_, _, rfl⟩ := hl; exact .inl rfl)
      | (obtain ⟨_, _, rfl⟩ := hl; exact .inr (.inl ⟨_, _, rfl⟩))
      | (subst l; simp [KLaunch.env, Front.threadEnv] at hb)
      | exact .inl (KLaunch.bytes_plain _ _ _ _ _ _ _ ‹_› _ hl)
  | unit i bd =>
    obtain ⟨-, ls, v, w, rd, c, sg, -, -, hls, -, hrd, hc, hsg, hu⟩ := unit_of hA hx hev
    rcases hu e bd hev with rfl | rfl | rfl
    · exact .inl (hls _ (by simpa [Exec.In, Exec.fp, hrd] using hl))
    · simp only [Exec.In, Exec.fp, hc, s16, List.mem_map] at hl
      obtain ⟨_, _, h⟩ := hl; cases h; exact .inr (.inl ⟨_, _, rfl⟩)
    · simp only [Exec.In, Exec.fp, hsg, Access.signal, f8, List.mem_map] at hl
      obtain ⟨_, _, h⟩ := hl; cases h; exact .inr (.inl ⟨_, _, rfl⟩)

/-! ### The values -/

/-- **A write of a global or parameter byte writes no object's state**: an initial value (`KLaunch.init_byte_obj`) or
a store's number. -/
theorem glob_wv {w : E} (hw : X.Writes w) {l : Loc} (hb : l.ByteAt none) (hl : X.In w l) :
    (X.wv w).obj = false := by
  by_cases hi : X.IsInit w
  · obtain ⟨l', v, he⟩ := hi
    have h : l = l' := by simpa [Exec.In, Exec.fp, he] using hl
    subst l'
    simp only [Exec.wv, he, hx.initial_value he, Exec.acc?, Op.mapR]
    exact KLaunch.init_byte_obj (launch B src dst allocs) d hb
  rcases mem_kind hA hx (.inr hw) hi with ⟨t, i, ps, v, -, -, he⟩ | ⟨t, -, he⟩ | ⟨t, k, l, x, he, -, hnb⟩ |
    ⟨t, va, -, he⟩ | ⟨t, v, he⟩ | ⟨t, v, he⟩ | ⟨t, v, he⟩ | ⟨t, q, ls, n, he, -⟩ | ⟨i, ls, v, he⟩ | ⟨i, rd, he⟩ |
    ⟨i, v, he⟩
  all_goals try (simp [Exec.Writes, Exec.acc?, he, Op.writes] at hw; done)
  all_goals try (simp [Exec.In, Exec.fp, he, Ev.fp, Access.signal, f8, s16] at hl; done)
  all_goals try (simp only [Exec.In, Exec.fp, he, Ev.fp, Access.signal, f8, s16, List.mem_map] at hl
                 obtain ⟨_, _, rfl⟩ := hl; simp at hb; done)
  · simp only [Exec.In, Exec.fp, he, Ev.fp, List.mem_singleton] at hl
    subst hl
    exact (hnb none hb).elim
  · simp [Exec.wv, he, Val.obj, Exec.acc?]

/-- **A read of global or parameter bytes returns a number** (`glob_wv`, `Returns`). -/
theorem glob_rv (h : X.Admitted) {r : E} (hr : X.Reads r)
    (hl : ∀ l, X.In r l → l.ByteAt none) : ∃ n, X.rv r = .num n :=
  (h.wf.rv_wf r hr).number fun w l hrf => by
    obtain ⟨hw, -, hwl, hrl⟩ := h.wf.rf_wf w l r hrf
    exact glob_wv hA hx hw (hl l hrl) hwl

/-- **The copy writes a number**: what it read of global bytes (`glob_rv`). -/
theorem copy_wv (h : X.Admitted) {w i rd : E} (he : X.ev w = .unit i ⟨s16, .copy rd⟩) : ∃ n, X.wv w = .num n := by
  obtain ⟨-, ls, v, w', rd', c, sg, -, -, hls, -, hrd, hc, hsg, hu⟩ := unit_of hA hx he
  obtain rfl : w = c := by
    rcases hu w _ he with rfl | rfl | rfl
    · rw [hrd] at he; simp at he
    · rfl
    · rw [hsg] at he; simp [Access.signal] at he
  obtain rfl : rd = rd' := by rw [hc] at he; cases he; rfl
  obtain ⟨n, hn⟩ := glob_rv hA hx h (r := rd) (by simp [Exec.Reads, Exec.acc?, hrd, Op.reads])
    (fun l hl' => hls l (by simpa [Exec.In, Exec.fp, hrd] using hl'))
  exact ⟨n, by simp [Exec.wv, hc, hn, Exec.acc?]⟩

/-- **A write of a byte not `flag`'s writes no object's state**: a global or parameter byte's (`glob_wv`), a shared
byte's initial value, or the copy's write of what it read, a number (`glob_rv`). -/
theorem byte_wv (h : X.Admitted) {w : E} (hw : X.Writes w) {l : Loc} {p : Option (Nat × Option Nat)}
    (hb : l.ByteAt p) (hl : X.In w l) (hf : l ∉ f8) : (X.wv w).obj = false := by
  by_cases hi : X.IsInit w
  · obtain ⟨l', v, he⟩ := hi
    have h : l = l' := by simpa [Exec.In, Exec.fp, he] using hl
    subst l'
    simp only [Exec.wv, he, hx.initial_value he, Exec.acc?, Op.mapR]
    exact KLaunch.init_byte_obj (launch B src dst allocs) d hb
  rcases mem_kind hA hx (.inr hw) hi with ⟨t, i, ps, v, -, -, he⟩ | ⟨t, -, he⟩ | ⟨t, k, l, x, he, -, hnb⟩ |
    ⟨t, va, -, he⟩ | ⟨t, v, he⟩ | ⟨t, v, he⟩ | ⟨t, v, he⟩ | ⟨t, q, ls, n, he, -⟩ | ⟨i, ls, v, he⟩ | ⟨i, rd, he⟩ |
    ⟨i, v, he⟩
  all_goals try (simp [Exec.Writes, Exec.acc?, he, Op.writes] at hw; done)
  all_goals try (exact absurd (by simpa [Exec.In, Exec.fp, he, Ev.fp, Access.signal] using hl) hf)
  · simp only [Exec.In, Exec.fp, he, Ev.fp, List.mem_singleton] at hl
    subst hl
    exact (hnb p hb).elim
  · simp [Exec.wv, he, Val.obj, Exec.acc?]
  · obtain ⟨n, hn⟩ := copy_wv hA hx h he
    simp [hn, Val.obj]

/-- **A read of bytes not `flag`'s returns a number** (`byte_wv`, `Returns`). -/
theorem byte_rv (h : X.Admitted) {r : E} (hr : X.Reads r)
    (hl : ∀ l, X.In r l → (∃ p, l.ByteAt p) ∧ l ∉ f8) : ∃ n, X.rv r = .num n :=
  (h.wf.rv_wf r hr).number fun w l hrf => by
    obtain ⟨hw, -, hwl, hrl⟩ := h.wf.rf_wf w l r hrf
    obtain ⟨⟨p, hp⟩, hf⟩ := hl l hrl
    exact byte_wv hA hx h hw hp hwl hf

/-- **No `ld.global.nc`.** -/
theorem no_nc {i : E} : ¬X.IsNc i := by
  rintro ⟨t, r, k, fp, v, he⟩
  obtain ⟨i', j, rfl, hsh⟩ := (ev_shape hA).own hx.upTo he
  simp [Shape] at hsh

/-! ### `flag`'s states -/

/-- **`flag`'s accesses touch all of it**, and thread 0's init precedes them (`ini_of`; the copy's: `stop_copy`). -/
theorem f8_init {b : E} {l : Loc} (h : X.Admitted) (hl : X.In b l) (hl8 : l ∈ f8) (hi : ¬X.IsInit b) :
    X.fp b = f8 ∧ ∃ (t0 : Th B src dst allocs) (i0 : E), (t0.2 : Nat) = 0 ∧
      X.ev i0 = .own t0 (t0, 4) 0 (.acc ⟨f8, .fresh c1⟩) := by
  rcases f8_acc hA hx hl hl8 hi with ⟨t, ht, hb⟩ | ⟨t, va, -, hb⟩ | ⟨j, w, hb⟩ | ⟨t, v, hb⟩ | ⟨t, w, hb⟩
  · exact ⟨by simp [Exec.fp, hb, Ev.fp], t, b, ht, hb⟩
  · exact ⟨by simp [Exec.fp, hb, Ev.fp], ini_of hA hx h hb (by norm_num)⟩
  · refine ⟨by simp [Exec.fp, hb, Access.signal], ?_⟩
    obtain ⟨t1, ls, v, w', -, -, -, ht1, h8, -⟩ := unit_of hA hx hb
    obtain ⟨kk, s, hAt⟩ := hA t1
    rw [show (t1.2 : Nat) = 0 from ht1] at hAt
    obtain ⟨-, -, -, -, -, -, -, -, -, h4, -⟩ := stop_copy hAt h8
    obtain ⟨i0, hi0⟩ := hx.own_of h4 (k := 0) (j := 0) rfl
    exact ⟨t1, i0, ht1, hi0⟩
  · exact ⟨by simp [Exec.fp, hb, Ev.fp], ini_of hA hx h hb (by omega)⟩
  · exact ⟨by simp [Exec.fp, hb, Ev.fp], ini_of hA hx h hb (by omega)⟩

/-- **A read of `flag` returns a state** (`Copy.tx_read` over `f8_tx`). -/
theorem f8_rv (h : X.Admitted) {b : E} {l : Loc} (hr : X.Reads b) (hl : X.In b l) (hl8 : l ∈ f8) (hi : ¬X.IsInit b) :
    ∃ s, X.rv b = .mbar s := by
  classical
  obtain ⟨hfp, t0, i0, ht0, hi0⟩ := f8_init hA hx h hl hl8 hi
  obtain ⟨A, -, hw, harr, hs, -, -⟩ := f8_tx hA hx ht0 hi0
  exact Copy.tx_read h hw hi0 (l0 := .byte "flag" (some (0, none)) 0) (by simp [f8])
    (fun b hr hl hi => f8_cause hA hx h ht0 hi0 hr hl hi) harr hs hr
    (fun l => by simp only [Exec.In, hfp]; simp [Exec.fp, hi0, Ev.fp]) hi (no_nc hA hx)

/-- **`flag`'s updates read the first phase and are defined on it** (`Copy.tx_state`, `Copy.tx_defined`). -/
theorem f8_upd (h : X.Admitted) {a : E}
    (ha : (∃ (t : Th B src dst allocs) (va : Val), (t.2 : Nat) = 0 ∧
      X.ev a = .own t (t, 7) 0 (.acc ⟨f8, .rmw (.strong (.relaxed, .release) .cta) (.mb 1 16) (some .ret) va⟩)) ∨
      ∃ j w, X.ev a = .unit j (.signal f8 (.mb 0 (-16)) w)) :
    (X.rv a).phase = 0 ∧ (Upd.mbStep (arrOf X a) (txOf X a) (X.rv a)).isSome := by
  classical
  have hl : X.In a (.byte "flag" (some (0, none)) 0) := by
    rcases ha with ⟨t, va, -, he⟩ | ⟨j, w, he⟩ <;> simp [Exec.In, Exec.fp, he, Ev.fp, Access.signal, f8]
  have hi : ¬X.IsInit a := fun ⟨_, _, h'⟩ => by rcases ha with ⟨t, va, -, he⟩ | ⟨j, w, he⟩ <;> rw [he] at h' <;> cases h'
  obtain ⟨-, t0, i0, ht0, hi0⟩ := f8_init hA hx h hl (by simp [f8]) hi
  obtain ⟨A, hAc, hw, harr, hs, hok, hlast⟩ := f8_tx hA hx ht0 hi0
  have haA : a ∈ A := by
    refine (hAc a).2 ?_
    rcases ha with ⟨t, va, ht, he⟩ | ⟨j, w, he⟩
    · obtain rfl : t = t0 := KLaunch.line_th_eq (ht.trans ht0.symm)
      exact .inl ⟨va, he⟩
    · exact .inr ⟨j, w, he⟩
  have hci := fun b hr hl hi => f8_cause hA hx h ht0 hi0 (b := b) hr hl hi
  obtain ⟨S, -, -, hs'⟩ := Copy.tx_state h hw hi0 (l0 := .byte "flag" (some (0, none)) 0) (by simp [f8]) hci harr
    hs hok hlast haA
  exact ⟨by rw [hs']; rfl, Copy.tx_defined h hw hi0 (l0 := .byte "flag" (some (0, none)) 0) (by simp [f8]) hci
    harr hs hok hlast haA⟩

/-- **A write writes a number, an mbarrier's state, a count or a barrier's state**: a store's or the copy's number
(`glob_rv`), `flag`'s states (`f8_rv`), a warp word's count (`word_rv`), the barrier word's state (`BarWord.wv_bar`). -/
theorem wv_val (h : X.Admitted) {w : E} (hw : X.Writes w) (hi : ¬X.IsInit w) :
    (∃ n, X.wv w = .num n) ∨ (∃ s, X.wv w = .mbar s) ∨ (∃ k, X.wv w = .arrived k) ∨ ∃ s, X.wv w = .bar s := by
  rcases mem_kind hA hx (.inr hw) hi with ⟨t, i, ps, v, -, -, he⟩ | ⟨t, -, he⟩ | ⟨t, k, l, x, he, -, hnb⟩ |
    ⟨t, va, -, he⟩ | ⟨t, v, he⟩ | ⟨t, v, he⟩ | ⟨t, v, he⟩ | ⟨t, q, ls, n, he, -⟩ | ⟨i, ls, v, he⟩ | ⟨i, rd, he⟩ |
    ⟨i, v, he⟩
  all_goals try (simp [Exec.Writes, Exec.acc?, he, Op.writes] at hw; done)
  · exact .inr (.inl ⟨MbState.fresh c1.1, by simp [Exec.wv, he, Exec.acc?]⟩)
  · have hl : X.In w l := by simp [Exec.In, Exec.fp, he, Ev.fp]
    rcases word_ev hA hx hl hnb hi with rfl | ⟨wp, rfl, h3⟩
    · obtain ⟨s, hs, -⟩ := (bar_word hA hx).wv_bar h hw hl
      exact .inr (.inr (.inr ⟨s, hs⟩))
    rcases h3 with ⟨t', r', k', s', u', he'⟩ | ⟨t', r', k', o, ins, he'⟩ | ⟨t', r', k', s', n', v', he'⟩
    · obtain ⟨m, hm⟩ := word_rv hA hx h (by simp [Exec.Reads, Exec.acc?, he', Op.reads]) hl hi
      simp only [Exec.rv, he', Op.rv?, Option.getD_some, Exec.acc?, Op.mapR, Option.bind_some, Option.bind_none, Option.getD_none] at hm
      subst hm
      exact .inr (.inr (.inl ⟨m + 1, by simp [Exec.wv, he', Upd.eval, Exec.acc?]⟩))
    all_goals simp [Exec.Writes, Exec.acc?, he', Op.writes] at hw
  · obtain ⟨s, hs⟩ := f8_rv hA hx h (by simp [Exec.Reads, Exec.acc?, he, Op.reads])
      (l := .byte "flag" (some (0, none)) 0) (by simp [Exec.In, Exec.fp, he, Ev.fp, f8]) (by simp [f8]) hi
    simp only [Exec.rv, he, Op.rv?, Option.getD_some, Exec.acc?, Op.mapR, Option.bind_some, Option.bind_none, Option.getD_none] at hs
    subst hs
    obtain ⟨s', hs'⟩ := Upd.mbStep_getD 1 16 s
    exact .inr (.inl ⟨s', by simpa [Exec.wv, he, Upd.eval, c1, Exec.acc?] using hs'⟩)
  · exact .inl ⟨n, by simp [Exec.wv, he, Exec.acc?]⟩
  · exact .inl (copy_wv hA hx h he)
  · obtain ⟨s, hs⟩ := f8_rv hA hx h (by simp [Exec.Reads, Exec.acc?, he, Access.signal, Op.reads])
      (l := .byte "flag" (some (0, none)) 0) (by simp [Exec.In, Exec.fp, he, Access.signal, f8]) (by simp [f8]) hi
    simp only [Exec.rv, he, Access.signal, Exec.acc?, Op.mapR, Option.bind_some, Option.getD_some, Option.bind_none, Option.getD_none] at hs
    subst hs
    obtain ⟨s', hs'⟩ := Upd.mbStep_getD 0 (-16) s
    exact .inr (.inl ⟨s', by simpa [Exec.wv, he, Upd.eval, Access.signal, Exec.acc?] using hs'⟩)

/-! ### The arms -/

/-- **No access outside its CTA's lifetime**: every event acts for CTA 0, and every location it touches is CTA 0's or
global (`loc_kind`). -/
theorem no_lifetime (hc : ∀ y l, ¬X.CancelIn y l) : ¬X.OutsideLifetime := by
  have hx' := hx
  obtain ⟨-, -, -, -, -, -, -, -, hho, -⟩ := hx'
  rintro ⟨y, l, hr, -⟩
  have remote := hr.resolve_right (hc y l)
  have hi := remote.not_init
  obtain ⟨-, hl, -, hor⟩ := remote
  apply hor
  have hy0 : X.originCta y = 0 := by
    cases hev : X.ev y with
    | init l v => exact absurd ⟨l, v, hev⟩ hi
    | own t r k x => simp [Exec.originCta, hev, (hx.own_cta hev).trans (KLaunch.one_cta _)]
    | unit i bd =>
      obtain ⟨t0, -, -, -, -, -, -, -, -, -, hj, -⟩ := unit_of hA hx hev
      simp [Exec.originCta, hev, (hx.own_cta hj).trans (KLaunch.one_cta _)]
  rw [hy0, hho]
  rcases loc_kind hA hx hl hi with hbyte | ⟨nm, b, rfl⟩ | rfl | ⟨w, rfl⟩
  · exact (Loc.home_gridByte hbyte).symm
  all_goals simp [KLaunch.prog, Loc.home]

/-- **No Tensor Memory held**: the allocator's initial state is all free, and no other write writes an allocator's
state (`wv_val`). -/
theorem no_leak (h : X.Admitted) : ¬X.Leak := by
  rintro ⟨w, hwv, -⟩
  have hw := Exec.writes_of_owed hwv
  by_cases hi : X.IsInit w
  · obtain ⟨l, v, he⟩ := hi
    simp only [Exec.wv, he, hx.initial_value he, Exec.acc?, Op.mapR] at hwv
    exact Bool.false_ne_true ((KLaunch.init_owed (launch B src dst allocs) d l).symm.trans hwv)
  · rcases wv_val hA hx h hw hi with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] at hwv <;> cases hwv

/-- An update reads, and is no initial value. -/
theorem upd_reads {a : E} {u : Upd} (hu : X.upd? a = some u) : X.Reads a ∧ ¬X.IsInit a := by
  refine ⟨?_, fun ⟨l, v, he⟩ => by simp [Exec.upd?, he, Exec.acc?] at hu⟩
  unfold Exec.upd? at hu
  split at hu <;> rename_i heq
  · unfold Exec.Reads; rw [heq]; rfl
  · cases hu

/-- **No update outside its phase window**: `flag`'s updates read its first phase (`f8_upd`); a barrier arrival is no
mbarrier update. -/
theorem no_window (h : X.Admitted) : ¬X.UnwaitedPhase := by
  rintro ⟨a, hu, hph, -⟩
  obtain ⟨hr, hi⟩ := hu.elim (fun ⟨_, _, h⟩ => upd_reads hA hx h) (upd_reads hA hx)
  rcases mem_kind hA hx (.inl hr) hi with ⟨t, i, ps, v, -, -, he⟩ | ⟨t, -, he⟩ | ⟨t, k, l, x, he, -, hnb⟩ |
    ⟨t, va, ht, he⟩ | ⟨t, v, he⟩ | ⟨t, v, he⟩ | ⟨t, v, he⟩ | ⟨t, q, ls, n, he, -⟩ | ⟨i, ls, v, he⟩ | ⟨i, rd, he⟩ |
    ⟨i, v, he⟩
  all_goals try (simp [Exec.mbUpdate, Exec.upd?, he, Exec.acc?] at hu; done)
  · have hl : X.In a l := by simp [Exec.In, Exec.fp, he, Ev.fp]
    rcases word_ev hA hx hl hnb hi with rfl | ⟨wp, rfl, h3⟩
    · obtain ⟨t', -, ⟨r', k', u', he'⟩ | ⟨p', r', k', v', he'⟩⟩ := (bar_word hA hx).acc a hl hi
      all_goals simp [Exec.mbUpdate, Exec.upd?, he', Exec.acc?] at hu
    rcases h3 with ⟨t', r', k', s', u', he'⟩ | ⟨t', r', k', o, ins, he'⟩ | ⟨t', r', k', s', n', v', he'⟩
    all_goals simp [Exec.mbUpdate, Exec.upd?, he', Exec.acc?] at hu
  · have := (f8_upd hA hx h (.inl ⟨t, va, ht, he⟩)).1; omega
  · have := (f8_upd hA hx h (.inr ⟨i, v, he⟩)).1; omega

/-- **Every access is defined on what it read**, and the other arms of `Invalid` fail: a load of data returns a number
(`glob_rv`, `byte_rv`), a barrier word's access a count (`word_rv`), an access of `flag` a state it is defined on
(`f8_rv`, `f8_upd`); there is no `.nc` load; the copy reads numbers; the only plain write of `flag` is its init, over
initial bytes, every other write of `flag` being caused after it (`f8_cause`); no byte is `.local`. -/
theorem valid (h : X.Admitted) : ¬X.Invalid := by
  have hx' := hx
  obtain ⟨-, -, -, -, -, -, -, hsp, -⟩ := hx'
  rintro (⟨e, a, ha, hdef⟩ | ⟨w, w', hco, -, hobj, hrw'⟩ | ⟨e, l, hst, hl, hloc⟩)
  · -- an access defined on what it read
    rcases acc_cases ha with ⟨t, r, k, fp, a, he, rfl⟩ | ⟨i, b, he, rfl⟩
    swap
    · -- a unit's: the copy's read returns numbers, the copy is defined, the complete-tx is defined on `flag`'s state
      obtain ⟨-, ls, v', w, rd, c, sg, -, -, hls, -, hrd, hc, hsg, hun⟩ := unit_of hA hx he
      rcases hun e _ he with h1 | h1 | h1 <;> subst h1
      · obtain ⟨n, hn⟩ := glob_rv hA hx h (r := e) (by simp [Exec.Reads, Exec.acc?, hrd, Op.reads])
          (fun l hl => hls l (by simpa [Exec.In, Exec.fp, hrd] using hl))
        rw [hrd] at he; cases he
        simp [Exec.rv, hrd, Exec.acc?, Op.rv?] at hn; subst hn; simp [Op.defined, Val.obj] at hdef
      · rw [hc] at he; cases he; simp [Op.defined] at hdef
      · rw [hsg] at he; cases he
        have := (f8_upd hA hx h (.inr ⟨_, w, hsg⟩)).2
        simp [arrOf, txOf, Exec.upd?, Exec.rv, hsg, Access.signal, Exec.acc?, Op.rv?] at this
        simp [Access.signal, Op.defined, Upd.eval] at hdef; simp [hdef] at this
    simp only [Op.defined_mapR] at hdef
    have hi : ¬X.IsInit e := fun ⟨_, _, h'⟩ => by rw [he] at h'; cases h'
    have hm : X.IsMemOp e := by
      cases a <;> simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, he, Op.reads, Op.writes]
    have hr : ∀ {s l v}, a = .read s l v → X.Reads e := fun ha => by
      simp [Exec.Reads, Exec.acc?, he, ha, Op.reads]
    rcases mem_kind hA hx hm hi with ⟨t, i, ps, v, -, hps, he'⟩ | ⟨t, -, he'⟩ | ⟨t, k, l, x, he', -, hnb⟩ |
      ⟨t, va, ht, he'⟩ | ⟨t, v, he'⟩ | ⟨t, v, he'⟩ | ⟨t, v, he'⟩ | ⟨t, q, ls, n, he', -⟩ | ⟨i, ls, v, he'⟩ |
      ⟨i, rd, he'⟩ | ⟨i, v, he'⟩
    all_goals rw [he'] at he
    all_goals try (cases he; done)
    all_goals obtain ⟨-, -, -, -, rfl⟩ : _ ∧ _ ∧ _ ∧ _ ∧ _ := by simpa using he
    all_goals try (simp [Op.defined] at hdef; done)
    · -- a parameter load
      obtain ⟨n, hn⟩ := glob_rv hA hx h (hr rfl) fun l hl => by
        rcases hps with rfl | rfl <;> simp only [Exec.In, Exec.fp, he', Ev.fp, p0, p1, List.mem_map] at hl <;>
          obtain ⟨b, -, rfl⟩ := hl <;> rfl
      simp [Exec.rv, he', Op.rv?, Exec.acc?] at hn; subst hn; simp [Op.defined, Val.obj] at hdef
    · -- a barrier word's arrival or wait
      have hl : X.In e l := by simp [Exec.In, Exec.fp, he', Ev.fp]
      rcases word_ev hA hx hl hnb hi with rfl | ⟨wp, rfl, h3⟩
      · obtain ⟨t', -, ⟨r', k', u', he''⟩ | ⟨p', r', k', v', he''⟩⟩ := (bar_word hA hx).acc e hl hi <;>
          rw [he''] at he' <;> cases he'
        · obtain ⟨st, hk, hst⟩ := (bar_word hA hx).rv_bar h (by simp [Exec.Reads, Exec.acc?, he'', Op.reads]) hl
          simp [Exec.rv, he'', Op.rv?, Exec.acc?] at hk; subst hk; simp [Op.defined, Upd.eval, BarState.arrive, hst] at hdef
        · obtain ⟨st, hk, -⟩ := (bar_word hA hx).rv_bar h (by simp [Exec.Reads, Exec.acc?, he'', Op.reads]) hl
          simp [Exec.rv, he'', Op.rv?, Exec.acc?] at hk; subst hk; simp [Op.defined, Cond.eval] at hdef
      rcases h3 with ⟨t', r', k', s', u', he''⟩ | ⟨t', r', k', o, ins, he''⟩ |
        ⟨t', r', k', s', n', v', he''⟩ <;> rw [he''] at he' <;> cases he'
      all_goals
        obtain ⟨m, hm⟩ := word_rv hA hx h (by simp [Exec.Reads, Exec.acc?, he'', Op.reads]) hl hi
        simp [Exec.rv, he'', Op.rv?, Exec.acc?] at hm; subst hm; simp [Op.defined, Upd.eval, Cond.eval] at hdef
    · -- `flag`'s arrive
      have := (f8_upd hA hx h (.inl ⟨t, va, ht, he'⟩)).2
      simp [arrOf, txOf, Exec.upd?, Exec.rv, he', Op.rv?, c1, Exec.acc?] at this
      simp [Op.defined, Upd.eval, c1, this] at hdef
    · -- `flag`'s test
      obtain ⟨s, hs⟩ := f8_rv hA hx h (hr rfl) (l := .byte "flag" (some (0, none)) 0)
        (by simp [Exec.In, Exec.fp, he', Ev.fp, f8]) (by simp [f8]) hi
      simp [Exec.rv, he', Op.rv?, Exec.acc?] at hs; subst hs; simp [Op.defined, Cond.eval] at hdef
    · -- `flag`'s wait
      obtain ⟨s, hs⟩ := f8_rv hA hx h (hr rfl) (l := .byte "flag" (some (0, none)) 0)
        (by simp [Exec.In, Exec.fp, he', Ev.fp, f8]) (by simp [f8]) hi
      simp [Exec.rv, he', Op.rv?, Exec.acc?] at hs; subst hs; simp [Op.defined, Cond.eval] at hdef
    · -- a slot load
      obtain ⟨n, hn⟩ := byte_rv hA hx h (hr rfl) fun l hl => by
        simp only [Exec.In, Exec.fp, he', Ev.fp, sw, List.mem_map] at hl
        obtain ⟨b, -, rfl⟩ := hl
        exact ⟨⟨_, rfl⟩, by simp [f8]⟩
      simp [Exec.rv, he', Op.rv?, Exec.acc?] at hn; subst hn; simp [Op.defined, Val.obj] at hdef
  · -- a plain write over an object's state
    obtain ⟨hw, hw', l, hwl, hwl'⟩ := h.wf.co_wf w w' hco
    have hne : w ≠ w' := fun e => h.wf.co_irrefl w (e ▸ hco)
    by_cases hi' : X.IsInit w'
    · exact h.co_cycle hco (h.wf.co_init w' w hi' hw ⟨l, hwl', hwl⟩ hne.symm)
    have hbyte : ∀ nm p b, l = .byte nm p b → X.IsInit w → False := by
      rintro nm p b rfl ⟨l', v, he⟩
      obtain rfl : Loc.byte nm p b = l' := by simpa [Exec.In, Exec.fp, he] using hwl
      simp only [Exec.wv, he, hx.initial_value he, Exec.acc?, Op.mapR] at hobj
      exact absurd ((KLaunch.init_byte_obj (launch B src dst allocs) d (l := .byte nm p b) (p := p) rfl).symm.trans hobj) (by simp)
    rcases loc_kind hA hx hwl' hi' with hp | ⟨nm, b, rfl⟩ | rfl | ⟨wp, rfl⟩
    · rw [glob_wv hA hx hw hp hwl] at hobj; cases hobj
    · by_cases hf : Loc.byte nm (some (0, none)) b ∈ f8
      swap
      · rw [byte_wv hA hx h hw (l := .byte nm (some (0, none)) b) (p := some (0, none)) rfl hwl hf] at hobj; cases hobj
      have hwi : ¬X.IsInit w := hbyte _ _ _ rfl
      obtain ⟨hfp', t0, i0, ht0, hi0⟩ := f8_init hA hx h hwl' hf hi'
      rcases f8_acc hA hx hwl' hf hi' with ⟨t', ht', he'⟩ | ⟨t', va, -, he'⟩ | ⟨j, v, he'⟩ | ⟨t', v, he'⟩ | ⟨t', v, he'⟩
      all_goals try (simp [Exec.Reads, Exec.acc?, he', Op.reads, Access.signal] at hrw'; done)
      obtain ⟨hfp, -⟩ := f8_init hA hx h hwl hf hwi
      rcases f8_acc hA hx hwl hf hwi with ⟨t, ht, he⟩ | ⟨t, va, -, he⟩ | ⟨j, v, he⟩ | ⟨t, v, he⟩ | ⟨t, v, he⟩
      · obtain rfl := KLaunch.line_th_eq (ht.trans ht'.symm)
        exact hne ((ev_shape hA).acc_unique hx.upTo he he')
      all_goals try (simp [Exec.Writes, Exec.acc?, he, Op.writes] at hw; done)
      all_goals
        refine h.co_cycle hco (h.co_of_cause hw' hw ⟨_, hwl', hwl⟩ hne.symm
          (f8_cause hA hx h ht' he' (by simp [Exec.Reads, Exec.acc?, he, Op.reads, Access.signal])
            (fun l => by simp only [Exec.In, hfp, hfp']) hwi))
    · obtain ⟨t', -, ⟨r', k', u', he'⟩ | ⟨p', r', k', v', he'⟩⟩ := (bar_word hA hx).acc w' hwl' hi'
      · simp [Exec.Reads, Exec.acc?, he', Op.reads] at hrw'
      · simp [Exec.Writes, Exec.acc?, he', Op.writes] at hw'
    · rcases word_ev hA hx hwl' (fun _ h => h) hi' with h3 | ⟨_, -, h3⟩
      · cases h3
      rcases h3 with ⟨t', r', k', s', u', he'⟩ | ⟨t', r', k', o, ins, he'⟩ | ⟨t', r', k', s', n', v', he'⟩
      all_goals first
        | (simp [Exec.Reads, Exec.acc?, he', Op.reads] at hrw'; done)
        | simp [Exec.Writes, Exec.acc?, he'] at hw'
  · -- no `.local` byte
    by_cases hi : X.IsInit e
    · obtain ⟨l', v, he⟩ := hi; simp [Exec.strong, Exec.scope?, he, Exec.acc?] at hst
    rw [hsp] at hloc
    rcases loc_kind hA hx hl hi with hbyte | ⟨nm, b, rfl⟩ | rfl | ⟨wp, rfl⟩
    · rcases d.V.spaceOf_gridByte hbyte with h | h <;> simp [KLaunch.prog, h] at hloc
    all_goals simp [KLaunch.prog, Vars.spaceOf] at hloc

/-- **The copy's source is the input**: the 16 bytes at `src`, the pointer thread 0 loaded (`stop_copy`, `param_num`,
`src_bytes`). -/
theorem src_fp (hd : decodeKernelText text = .ok d) (h : X.Admitted) (hℓ : (launch B src dst allocs).Admits d)
    {ai oi : Nat} {Ai : Alloc} (hAi : allocs[ai]? = some Ai) (hsrc : src = Ai.base + oi) (hoi : oi + 16 ≤ Ai.size)
    (hsal : src % 16 = 0) {r i : E} {ls : List Loc} {v : Val} (he : X.ev r = .unit i ⟨ls, .read .weak (.feed .src) v⟩) :
    ls = (List.range 16).map fun j => .heap ai (oi + j) := by
  obtain ⟨t0, ls', v', w', rd', c', sg', ht0, h8, -, -, hrd', hc', hsg', hu'⟩ := unit_of hA hx he
  obtain rfl : ls = ls' := by
    rcases hu' r _ he with rfl | rfl | rfl
    · rw [hrd'] at he; cases he; rfl
    · rw [hc'] at he; cases he
    · rw [hsg'] at he; cases he
  have hB0 : 0 < B := lt_of_le_of_lt (Nat.zero_le _) (KLaunch.tid_lt t0.2)
  obtain ⟨i0, am, j, rd, c, sg, va, hi0, ham, hj, hrd, hc, hsg, hu, hls0⟩ := copy_ctx hA hx hB0 ht0 h8
  obtain rfl : t0 = th0 hB0 := KLaunch.line_th_eq ht0
  obtain ⟨kk, s, hAt⟩ := hA (th0 hB0)
  obtain ⟨q0, ls'', w0, v'', va', w'', hb0, hl0, h1, -, -, he8⟩ := stop_copy (k := kk) (s := s) hAt h8
  obtain rfl : ls = ls'' := by
    simp only [cp, tileRec, List.isEmpty_nil, ↓reduceIte, List.append_nil, StepOut.mk.injEq] at he8
    simp at he8; exact he8.1.1
  obtain ⟨r1, hr1⟩ := hx.own_of h1 (k := 0) (j := 0) rfl
  have hs64 : src < 2 ^ 64 := by have := hℓ.2.2.2.2.1 Ai (List.mem_of_getElem? hAi); omega
  have hq0 : q0 = src := param_num hA hx hB0 hi0 ham hj hrd hc hsg hu hls0 h hr1 (by norm_num) (by simp [p0])
    (init_p0 hd) (by omega) hl0
  rw [hq0, Nat.mod_eq_of_lt hs64, src_bytes hd hℓ hAi hsrc hoi hsal] at hb0
  exact (Option.some.inj hb0).symm

/-- **No read of leftover contents**: no write but an initial value writes leftover contents (`wv_val`); a parameter
load reads its argument's bytes (`init_p0`, `init_p1`), the copy the input's, which the launch initializes (`hin`:
an allocation byte it leaves `none` is leftover, `KLaunch.init`, and reading it faults, D-LO), and a slot load bytes
the copy wrote, caused before it (`past_copy`); every other read is an object's. -/
theorem no_leftover (hd : decodeKernelText text = .ok d) (h : X.Admitted) (hℓ : (launch B src dst allocs).Admits d)
    {ai oi : Nat} {Ai : Alloc} (hAi : allocs[ai]? = some Ai) (hsrc : src = Ai.base + oi) (hoi : oi + 16 ≤ Ai.size)
    (hsal : src % 16 = 0)
    (hin : ∀ i < 16, (launch B src dst allocs).init d (.heap ai (oi + i)) ≠ .leftover)
    (i : E) : ¬X.ReadsLeftover i := by
  classical
  refine Exec.no_leftover_of h (fun w hw hi => ?_) (fun i w l hr hi hobj hrf hwi hwv => ?_) i
  · rcases wv_val hA hx h hw hi with ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ | ⟨_, e⟩ <;> rw [e] <;> simp
  refine ⟨no_nc hA hx, ?_⟩
  obtain ⟨-, -, hwl, hrl⟩ := h.wf.rf_wf w l i hrf
  have hinit : (launch B src dst allocs).init d l ≠ .leftover → False := fun hne => by
    obtain ⟨l', v, he⟩ := hwi
    obtain rfl : l = l' := by simpa [Exec.In, Exec.fp, he] using hwl
    simp only [Exec.wv, he, hx.initial_value he, Exec.acc?, Op.mapR] at hwv
    exact hne hwv
  rcases mem_kind hA hx (.inl hr) hi with ⟨t, i', ps, v, -, hps, he⟩ | ⟨t, -, he⟩ | ⟨t, k, l', x, he, hx1, -⟩ |
    ⟨t, va, -, he⟩ | ⟨t, v, he⟩ | ⟨t, v, he⟩ | ⟨t, v, he⟩ | ⟨t, q, ls, n, he, -⟩ | ⟨i', ls, v, he⟩ | ⟨i', rd, he⟩ |
    ⟨i', v, he⟩
  all_goals try (simp [Exec.Reads, Exec.acc?, he, Op.reads] at hr; done)
  all_goals try (simp [Exec.obj, he, Op.obj, Cond.obj, Upd.obj, Access.signal, Exec.acc?] at hobj; done)
  · -- a parameter load: its argument's bytes
    have hl : l ∈ ps := by simpa [Exec.In, Exec.fp, he, Ev.fp] using hrl
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hl
    rcases hps with rfl | rfl
    · exact (hinit (by rw [init_p0 hd j l hj]; simp)).elim
    · exact (hinit (by rw [init_p1 hd j l hj]; simp)).elim
  · simp [Exec.obj, he, hx1, Exec.acc?] at hobj
  · -- a slot load: the copy's bytes
    obtain ⟨_, _, _, _, _, c, _, _, _, _, _, -, -, -, -, hc, -, -, -, hcause, -⟩ := past_copy hA hx h he (by omega)
    have hl : l ∈ sw (t.2 % 4) := by simpa [Exec.In, Exec.fp, he, Ev.fp] using hrl
    simp only [sw, List.mem_map, List.mem_range] at hl
    obtain ⟨j, hj, rfl⟩ := hl
    refine ⟨c, by simp [Exec.Writes, Exec.acc?, hc, Op.writes], ?_, (fun ⟨_, _, h'⟩ => by rw [hc] at h'; cases h'),
      (fun e => by rw [e, he] at hc; cases hc), hcause⟩
    simp only [Exec.In, Exec.fp, hc, s16, List.mem_map, List.mem_range]
    exact ⟨4 * (t.2 % 4) + j, by omega, rfl⟩
  · -- the copy's read: the input's bytes, initialized
    rw [src_fp hA hx hd h hℓ hAi hsrc hoi hsal he] at he
    have hl : l ∈ (List.range 16).map fun j => Loc.heap ai (oi + j) := by
      simpa [Exec.In, Exec.fp, he] using hrl
    simp only [List.mem_map, List.mem_range] at hl
    obtain ⟨j, hj, rfl⟩ := hl
    exact (hinit (hin j hj)).elim

/-! ### Races -/

/-- **An access of a global or parameter byte**: a parameter load, a store or the copy's read. -/
theorem glob_acc {e : E} (hm : X.IsMemOp e) (hi : ¬X.IsInit e) {l : Loc} (hbyte : l.ByteAt none) (hl : X.In e l) :
    (∃ (t : Th B src dst allocs) (i : Nat) (ps : List Loc) (v : Val), (ps = p0 ∨ ps = p1) ∧
      X.ev e = .own t (t, i) 0 (.acc ⟨ps, .read .weak .ret v⟩)) ∨
    (∃ (t : Th B src dst allocs) (ls : List Loc) (n : Nat),
      X.ev e = .own t (t, 15 + off t.2) 0 (.acc ⟨ls, .write .weak n⟩)) ∨
    ∃ i ls v, X.ev e = .unit i ⟨ls, .read .weak (.feed .src) v⟩ := by
  rcases mem_kind hA hx hm hi with ⟨t, i, ps, v, -, hps, he⟩ | ⟨t, -, he⟩ | ⟨t, k, l, x, he, -, hnb⟩ |
    ⟨t, va, -, he⟩ | ⟨t, v, he⟩ | ⟨t, v, he⟩ | ⟨t, v, he⟩ | ⟨t, q, ls, n, he, -⟩ | ⟨i, ls, v, he⟩ | ⟨i, rd, he⟩ |
    ⟨i, v, he⟩
  all_goals try (simp [Exec.In, Exec.fp, he, Ev.fp, Access.signal, f8, s16, sw] at hl; done)
  all_goals try (simp only [Exec.In, Exec.fp, he, Ev.fp, Access.signal, f8, s16, sw, List.mem_map] at hl
                 obtain ⟨_, _, rfl⟩ := hl; simp at hbyte; done)
  · exact .inl ⟨t, i, ps, v, hps, he⟩
  · simp only [Exec.In, Exec.fp, he, Ev.fp, List.mem_singleton] at hl
    subst hl
    exact (hnb _ hbyte).elim
  · exact .inr (.inl ⟨t, ls, n, he⟩)
  · exact .inr (.inr ⟨i, ls, v, he⟩)

/-- **An access of a shared byte not `flag`'s**: a slot load or the copy's write. -/
theorem slot_acc {e : E} (hm : X.IsMemOp e) (hi : ¬X.IsInit e) {nm : String} {b : Nat}
    (hl : X.In e (.byte nm (some (0, none)) b)) (hf : Loc.byte nm (some (0, none)) b ∉ f8) :
    (∃ (t : Th B src dst allocs) (v : Val), X.ev e = .own t (t, 12 + off t.2) 0 (.acc ⟨(sw (t.2 % 4)), .read .weak .ret v⟩)) ∨
    ∃ i rd, X.ev e = .unit i ⟨s16, .copy rd⟩ := by
  rcases mem_kind hA hx hm hi with ⟨t, i, ps, v, -, hps, he⟩ | ⟨t, -, he⟩ | ⟨t, k, l, x, he, -, hnb⟩ |
    ⟨t, va, -, he⟩ | ⟨t, v, he⟩ | ⟨t, v, he⟩ | ⟨t, v, he⟩ | ⟨t, q, ls, n, he, hls⟩ | ⟨i, ls, v, he⟩ | ⟨i, rd, he⟩ |
    ⟨i, v, he⟩
  all_goals try (exact absurd (by simpa [Exec.In, Exec.fp, he, Ev.fp, Access.signal] using hl) hf)
  · rcases hps with rfl | rfl <;> simp [Exec.In, Exec.fp, he, Ev.fp, p0, p1] at hl
  · simp only [Exec.In, Exec.fp, he, Ev.fp, List.mem_singleton] at hl
    subst hl
    exact (hnb _ rfl).elim
  · exact .inl ⟨t, v, he⟩
  · have h' := KLaunch.bytes_plain _ _ _ _ _ _ _ hls _ (by simpa [Exec.In, Exec.fp, he, Ev.fp] using hl)
    simp at h'
  · obtain ⟨-, ls', v', w', rd', c', sg', -, -, hls, -, hrd', hc', hsg', hu'⟩ := unit_of hA hx he
    rcases hu' e _ he with rfl | rfl | rfl
    · rw [hrd'] at he; cases he
      have h' := hls _ (by simpa [Exec.In, Exec.fp, hrd'] using hl)
      simp at h'
    · rw [hc'] at he; cases he
    · rw [hsg'] at he; cases he
  · exact .inr ⟨i, rd, he⟩

/-- **One unit**: every unit's event belongs to thread 0's one issue (`unit_of`, `Prog.Executes.tile_events`). -/
theorem unit_same {a b i i' : E} {ba bb : Access Loc E .unit} (ha : X.ev a = .unit i ba) (hb : X.ev b = .unit i' bb) :
    X.SameUnit a b := by
  obtain ⟨t0, _, _, _, _, _, _, ht0, h9, -, hi, -⟩ := unit_of hA hx ha
  obtain ⟨t1, _, _, _, _, _, _, ht1, -, -, hi', -⟩ := unit_of hA hx hb
  obtain rfl := KLaunch.line_th_eq (ht0.trans ht1.symm)
  obtain ⟨j0, -, -, -, -, -, -, -, -, -, h1, -⟩ := hx.tile_events h9
  obtain rfl := (h1 i _ hi).trans (h1 i' _ hi').symm
  exact ⟨i, by simp [Exec.issueOf, ha], by simp [Exec.issueOf, hb]⟩

/-- **No data race** (`Exec.no_race_of`): two accesses of a byte, one a write, are ordered or atomic with each other. A
store and an access of its bytes: the store is its thread's (`store_fp`), the copy's read is caused before it
(`past_copy`), and a parameter is no allocation. `flag`'s: the init is caused before every read of it (`f8_cause`),
and its updates are morally strong with its reads (`f8_tx`). The slot's: the copy is caused before every load
(`past_copy`). A barrier word's: steps of one object. -/
theorem no_race (hd : decodeKernelText text = .ok d) (h : X.Admitted) (hℓ : (launch B src dst allocs).Admits d)
    {ao oo : Nat} {Ao : Alloc} (hAo : allocs[ao]? = some Ao) (hdst : dst = Ao.base + oo) (hoo : oo + 4 * B ≤ Ao.size)
    (hdal : dst % 4 = 0) : ¬X.Race := by
  classical
  refine Exec.no_race_of fun a b l hab hwa hmb hia hib hla hlb hsu => ?_
  rcases loc_kind hA hx hla hia with hbyte | ⟨nm, b', rfl⟩ | rfl | ⟨wp, rfl⟩
  · -- a global byte: `a` is a store
    rcases glob_acc hA hx (.inr hwa) hia hbyte hla with ⟨t, i, ps, v, -, ha⟩ | ⟨t, ls, n, ha⟩ | ⟨i, ls, v, ha⟩
    · simp [Exec.Writes, Exec.acc?, ha, Op.writes] at hwa
    swap
    · simp [Exec.Writes, Exec.acc?, ha, Op.writes] at hwa
    obtain ⟨hB0, i0, am, j, rd, c, sg, va, vr, w', ls0, hi0, ham, hj, hrd, hc, hsg, hu, hls0, -, hrdc⟩ :=
      past_copy hA hx h ha (by omega)
    have hls := store_fp hd hA hx hB0 hi0 ham hj hrd hc hsg hu hls0 h hℓ hAo hdst hoo hdal ha
    have hla' : l ∈ ls := by simpa [Exec.In, Exec.fp, ha, Ev.fp] using hla
    rw [hls, List.mem_map] at hla'
    obtain ⟨ja, hja, hja'⟩ := hla'
    rcases glob_acc hA hx hmb hib hbyte hlb with ⟨t', i', ps, v, hps, hb⟩ | ⟨t', ls', n', hb⟩ | ⟨i', ls', v', hb⟩
    · -- a parameter is no allocation
      exfalso
      have hlb' : l ∈ ps := by simpa [Exec.In, Exec.fp, hb, Ev.fp] using hlb
      rcases hps with rfl | rfl <;> simp only [p0, p1, List.mem_map] at hlb' <;> obtain ⟨_, _, hh⟩ := hlb' <;>
        exact Loc.noConfusion (hja'.trans hh.symm)
    · -- a store of the same byte is the same thread's, the same event
      exfalso
      have hls' := store_fp hd hA hx hB0 hi0 ham hj hrd hc hsg hu hls0 h hℓ hAo hdst hoo hdal hb
      have hlb' : l ∈ ls' := by simpa [Exec.In, Exec.fp, hb, Ev.fp] using hlb
      rw [hls', List.mem_map] at hlb'
      obtain ⟨jb, hjb, hjb'⟩ := hlb'
      rw [← hjb'] at hja'
      simp only [Loc.heap.injEq, true_and] at hja'
      simp only [List.mem_range] at hja hjb
      obtain rfl := KLaunch.line_th_eq (show (t.2 : Nat) = t'.2 by omega)
      exact hab ((ev_shape hA).acc_unique hx.upTo ha hb)
    · -- the copy's read is caused before the store
      rcases (hu b i' _ hb).2 with rfl | rfl | rfl
      · exact .inr (.inr hrdc)
      · rw [hc] at hb; cases hb
      · rw [hsg] at hb; cases hb
  · by_cases hf : Loc.byte nm (some (0, none)) b' ∈ f8
    · -- `flag`
      obtain ⟨hfa, t0, i0, ht0, hi0⟩ := f8_init hA hx h hla hf hia
      obtain ⟨hfb, -⟩ := f8_init hA hx h hlb hf hib
      obtain ⟨A, -, hwA, hA', hs, -, -⟩ := f8_tx hA hx ht0 hi0
      have hsame : ∀ e, X.fp e = f8 → X.SameFp e i0 := fun e he l => by
        simp only [Exec.In]; rw [he]; simp [Exec.fp, hi0, Ev.fp]
      have hwr : ∀ e, X.Writes e → X.fp e = f8 → e = i0 ∨ e ∈ A := fun e hw hfe =>
        (hwA e hw ⟨.byte "flag" (some (0, none)) 0, (hsame e hfe _).2 (by simp [Exec.In, Exec.fp, hi0, Ev.fp, f8]),
          by simp [Exec.In, Exec.fp, hi0, Ev.fp, f8]⟩).resolve_left
          (fun ⟨l', v, h'⟩ => absurd (congrArg List.length (show [l'] = f8 by simpa [Exec.fp, h'] using hfe))
            (by simp [f8]))
      have hci : ∀ e, X.Reads e → X.fp e = f8 → ¬X.IsInit e → X.Cause i0 e := fun e hr hfe hie =>
        f8_cause hA hx h ht0 hi0 hr (hsame e hfe) hie
      by_cases hrb : X.Reads b
      · rcases hwr a hwa hfa with rfl | haA
        · exact .inr (.inl (hci b hrb hfb hib))
        · exact .inl (.inl (hs a haA b hrb (hsame b hfb) hib))
      · have hwb : X.Writes b := hmb.resolve_left hrb
        rcases hwr b hwb hfb with rfl | hbA
        · rcases hwr a hwa hfa with rfl | haA
          · exact absurd rfl hab
          · exact .inr (.inr (hci a (hA' a haA).1 hfa hia))
        · exact absurd (hA' b hbA).1 hrb
    · -- the slot: the copy is caused before every load
      rcases slot_acc hA hx (.inr hwa) hia hla hf with ⟨t, v, ha⟩ | ⟨i, rd, ha⟩
      · simp [Exec.Writes, Exec.acc?, ha, Op.writes] at hwa
      rcases slot_acc hA hx hmb hib hlb hf with ⟨t', v', hb⟩ | ⟨i', rd', hb⟩
      · obtain ⟨_, _, _, _, rd0, c, sg, _, _, _, _, -, -, -, hrd, hc, hsg, hu, -, hcause, -⟩ :=
          past_copy hA hx h hb (by omega)
        rcases (hu a i _ ha).2 with rfl | rfl | rfl
        · rw [hrd] at ha; simp at ha
        · exact .inr (.inl hcause)
        · rw [hsg] at ha; simp [Access.signal] at ha
      · exact absurd (unit_same hA hx ha hb) hsu
  · -- the barrier's word: steps of one object (`BarWord.atomic`)
    exact .inl ((bar_word hA hx).atomic hla hlb hia hib)
  · -- a warp's word
    rcases word_ev hA hx hla (fun _ h => h) hia with h3 | ⟨_, -, h3⟩
    · cases h3
    rcases h3 with ⟨t, r, k, s, u, ha⟩ | ⟨t, r, k, o, ins, ha⟩ | ⟨t, r, k, s, n, v, ha⟩
    all_goals try (simp [Exec.Writes, Exec.acc?, ha, Op.writes] at hwa; done)
    rcases word_ev hA hx hlb (fun _ h => h) hib with h3 | ⟨_, -, h3⟩
    · cases h3
    rcases h3 with ⟨t', r', k', s', u', hb⟩ | ⟨t', r', k', o', ins', hb⟩ | ⟨t', r', k', s', n', v', hb⟩
    · exact .inl (Exec.AtomicWith.of_obj ha hb rfl rfl)
    · simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, hb] at hmb
    · exact .inl (Exec.AtomicWith.of_obj ha hb rfl rfl)

end Fault

/-- **No fault**, for every launch `defined` covers whose input's 16 bytes the launch initializes (`hin`: the copy
reads them, and reading leftover contents faults, D-LO), over runs stopped anywhere: no admitted execution races,
outlives its CTA, reads leftover contents, updates `flag` outside its phase window (every update of it reads its first
phase), steps outside its definition, writes what an `.nc` load reads, or holds Tensor Memory. -/
theorem no_fault {d : KDecoded} (hd : decodeKernelText text = .ok d) {B src dst : Nat} {allocs : List Alloc}
    (hℓ : (launch B src dst allocs).Admits d) {ai ao oi oo : Nat} {Ai Ao : Alloc}
    (hAi : allocs[ai]? = some Ai) (hsrc : src = Ai.base + oi) (hoi : oi + 16 ≤ Ai.size) (hsal : src % 16 = 0)
    (hin : ∀ i < 16, (launch B src dst allocs).init d (.heap ai (oi + i)) ≠ .leftover)
    (hAo : allocs[ao]? = some Ao) (hdst : dst = Ao.base + oo) (hoo : oo + 4 * B ≤ Ao.size) (hdal : dst % 4 = 0)
    {runs : Th B src dst allocs → List (StepOut Loc)}
    (hrun : ∀ th, ∃ s, Run (((launch B src dst allocs).prog d).env th)
      (((launch B src dst allocs).prog d).env th).start (runs th) s)
    {E : Type} {X : Exec (ids (Th B src dst allocs) Nat Nat Loc) E}
    (hx : ((launch B src dst allocs).prog d).Executes runs X) (hadm : X.Admitted) : ¬X.Faulty := by
  obtain ⟨-, -, -, hB⟩ := KLaunch.line_shape hℓ
  have hA : ∀ th, ∃ k s, ann ((launch B src dst allocs).env d th.1 th.2) th.2 k s (runs th) := fun th =>
    let ⟨s, g⟩ := hrun th
    let ⟨_, h⟩ := ((th_annot hd hB th).run g).1
    ⟨_, s, h⟩
  exact Exec.not_faulty (no_race hA hx hd hadm hℓ hAo hdst hoo hdal)
    (no_leftover hA hx hd hadm hℓ hAi hsrc hoi hsal hin) (no_window hA hx hadm) (valid hA hx hadm)
    (by rintro ⟨_, _, hnc, -⟩; exact no_nc hA hx hnc)
    (hx.noRetryCancel ((KDecoded.is_of decoded hd).noCancel (by simp [body])) hrun)
    (no_lifetime hA hx (hx.noCancelIn ((KDecoded.is_of decoded hd).noCancel (by simp [body])) hrun)) (no_leak hA hx hadm)

end Lachesis.CopyHandoff

