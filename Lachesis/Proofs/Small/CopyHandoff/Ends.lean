import Proofs.Small.CopyHandoff.Fault

/-!
# The bulk copy hand-off does not hang

`no_hang`, for `Kernel.lean`'s kernel and every launch of one CTA and a 1-D block the contract admits, its pointers
whatever they are: the program does not hang (`Prog.Hangs`): no execution of runs stopped anywhere, admitted or not,
stalls (`Exec.HangAt`) while each thread all of whose events are done has exited. That every run ends needs `bounded` and
`defined` beside it, under D-FAIR. A thread blocks only at its warp's word and the barrier's word (record 5) and at
`flag`'s wait (record `7 + off`) (`block_kind`), each waiting only for its thread's earlier events, and a thread with an
event not done waits, so every thread holds the barrier's record (it exited, or waits at or after it, `bar_at`). A
waiting event of least rank answers (`Exec.no_hang_least`), a warp wait ranked first, a barrier wait next, a wait on
`flag` last. Nothing blocks a thread before its warp arrival, so every warp arrival is done and a warp wait answers
(`Exec.Counted.answer`); then nothing but a warp wait blocks before a barrier arrival, so every thread's arrival is done,
and the barrier's wait, for the phase its arrival read, answers on the word's last write (`Exec.BarWord.answer`); then
thread 0 holds its copy
(it exited, or waits on `flag` after it), nothing blocks it before its init, arrive and copy issue, and the copy's
complete-tx is done with it (`Exec.HangAt`'s units). In the hang's execution the init is caused before
both updates, and the coherence-later of the two read the other, which read the init (`Copy.two_updates`): the phase
completed, and a wait of parity 0 answers.
-/

namespace Lachesis.CopyHandoff

open Lachesis Lachesis.Front Lachesis.Exec

set_option linter.unusedSectionVars false

/-- **The barrier's record before a position past its first stage**, in a run stopped anywhere: record 5 is `barRec` (a
failed meeting's record has its first stage alone). -/
theorem bar_at {env : Env Reg Loc} {t k : Nat} {s : TState Reg} {rs : List (StepOut Loc)} (hA : ann env t k s rs)
    {i kk j : Nat} {x : Ev Loc} (hp : (i, kk, j, x) ∈ positions rs) (hik : 5 < i ∨ (i = 5 ∧ 0 < kk)) :
    ∃ ins u0 w0 u w, rs[5]? = some (barRec env 0 5 ins u0 w0 u w) := by
  simp only [positions, posFrom, List.mem_flatMap, List.mem_map, Prod.exists, Prod.mk.injEq] at hp
  obtain ⟨r, i', hr, st, k', hst, x', j', -, rfl, rfl, rfl, rfl⟩ := hp
  simp only [List.mem_zipIdx_iff_getElem?] at hr hst
  rcases hik with hi | ⟨rfl, hk⟩
  · exact stop_bar hA hi hr
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals simp only [ann, Mid] at hA
  all_goals try casesm* _ ∧ _, ∃ _, _, _ ∨ _
  all_goals try subst_vars
  all_goals simp [pre, badRec] at hr ⊢
  all_goals first
    | exact ⟨_, _, _, _, _, rfl⟩
    | (subst hr; have := (List.getElem?_eq_some_iff.1 hst).1; simp at this; omega)

section Ends

variable {d : KDecoded} {B src dst : Nat} {allocs : List Alloc} {runs : Th B src dst allocs → List (StepOut Loc)}
  (hA : ∀ th, ∃ k s, ann ((launch B src dst allocs).env d th.1 th.2) th.2 k s (runs th))
  {E : Type} {X : Exec (ids (Th B src dst allocs) Nat Nat Loc) E}
  (hx : ((launch B src dst allocs).prog d).Executes runs X)
include hA hx

/-- **Where a thread blocks**: at its warp's word, at the barrier's word (record 5), or at `flag`'s wait (record
`7 + off`). -/
theorem block_kind {b : E} (hb : X.blocks b) : ∃ t w,
    X.ev b = .own t (t, 5) 1 (.acc ⟨[.meet 0 (t.2 / 32) 0], .read .weak (.wait (.reached (((launch B src dst allocs).env d t.1 t.2).peers))) w⟩) ∨
    (∃ q, X.ev b = .own t (t, 5) 3 (.acc ⟨[.bar 0 0], .read (.strong .acquire .cta) (.wait (.past q)) w⟩)) ∨
    X.ev b = .own t (t, 7 + off t.2) 1 (.acc ⟨f8, .read (.strong .acquire .cta) (.wait (.parity false)) w⟩) := by
  cases hev : X.ev b with
  | init l v => simp [Exec.blocks, hev, Exec.acc?] at hb
  | unit i bd => simp [Exec.blocks, hev, Exec.acc?] at hb
  | own t r k x =>
    obtain ⟨i, jj, rfl, hsh⟩ := (ev_shape hA).own hx.upTo hev
    simp only [Shape, (bar_env t).1, meet_env t] at hsh
    rcases hsh with ⟨rfl, rfl, rfl, v, rfl⟩ | ⟨rfl, rfl, rfl, v, rfl⟩ | ⟨ht, rfl, rfl, rfl, rfl⟩ |
      ⟨rfl, rfl, rfl, ins, rfl⟩ | ⟨rfl, rfl, rfl, u0, rfl⟩ | ⟨rfl, rfl, rfl, v, rfl⟩ | ⟨rfl, rfl, rfl, u, rfl⟩ |
      ⟨rfl, rfl, rfl, q, v, rfl⟩ | ⟨ht, rfl, rfl, rfl, v, rfl⟩ | ⟨ht, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, v, rfl⟩ |
      ⟨rfl, rfl, rfl, v, rfl⟩ | ⟨rfl, rfl, rfl, v, rfl⟩ | ⟨rfl, rfl, rfl, q, ls, n, hls, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
    all_goals try (simp [Exec.blocks, hev, Op.blocks, Exec.acc?] at hb; done)
    · exact ⟨t, v, .inl rfl⟩
    · exact ⟨t, v, .inr (.inl ⟨q, rfl⟩)⟩
    · exact ⟨t, v, .inr (.inr rfl)⟩

/-- **A counted arrival** is a thread's at its warp's word (record 5, stage 0). -/
theorem arrival_at {a : E} {l : Loc} (ha : X.Arrival l a) : ∃ t x,
    l = .meet 0 (t.2 / 32) 0 ∧ X.ev a = .own t (t, 5) 0 x := by
  obtain ⟨t, r, k, s, u, he⟩ := ha
  obtain ⟨i, jj, rfl, hsh⟩ := (ev_shape hA).own hx.upTo he
  simp only [Shape, meet_env t] at hsh
  rcases hsh with ⟨-, -, -, v, h⟩ | ⟨-, -, -, v, h⟩ | ⟨-, -, -, -, h⟩ | ⟨-, -, -, ins, h⟩ | ⟨rfl, rfl, -, u0, h⟩ |
    ⟨-, -, -, v, h⟩ | ⟨-, -, -, u', h⟩ | ⟨-, -, -, q, v, h⟩ | ⟨-, -, -, -, v, h⟩ | ⟨-, -, -, -, h⟩ | ⟨-, -, -, v, h⟩ |
    ⟨-, -, -, v, h⟩ | ⟨-, -, -, v, h⟩ | ⟨-, -, -, q, ls, n, hls, h⟩ | ⟨-, -, -, h⟩
  all_goals try (simp [Op.rmw.injEq] at h; done)
  have := congrArg Ev.fp h; simp [Ev.fp] at this
  exact ⟨t, _, this, he⟩

/-- **A thread holding the barrier's record arrives** at its warp's word and at the barrier's word, whose wait waits for
the phase its arrival read (record 5). -/
theorem arrives (t : Th B src dst allocs) (h6 : ∃ ins u0 w0 u w, (runs t)[5]? =
    some (barRec ((launch B src dst allocs).env d t.1 t.2) 0 5 ins u0 w0 u w)) :
    (∃ a r k s u, X.ev a = .own t r k (.acc ⟨[.meet 0 (t.2 / 32) 0], .rmw s .rendezvousArrive none u⟩)) ∧
      ∃ a b u w, X.ev a = .own t (t, 5) 2 (.acc ⟨[.bar 0 0], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 (32 * ((B + 31) / 32)) (weight ((launch B src dst allocs).env d t.1 t.2))) none u⟩) ∧
        X.ev b = .own t (t, 5) 3 (.acc ⟨[.bar 0 0], .read (.strong .acquire .cta) (.wait (.past u.phase)) w⟩) := by
  obtain ⟨i, u0, w0', u, w, hrs⟩ := h6
  obtain ⟨a1, e1⟩ := hx.own_event (t := t) (i := 5) (k := 0) (j := 1)
    (x := .acc ⟨[.meet 0 (t.2 / 32) 0], .rmw .weak .rendezvousArrive none u0⟩)
    (by simp [ownAt, hrs, barRec, meet_env t])
  obtain ⟨a2, e2⟩ := hx.own_event (t := t) (i := 5) (k := 2) (j := 0)
    (x := .acc ⟨[.bar 0 0], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 (32 * ((B + 31) / 32)) (weight ((launch B src dst allocs).env d t.1 t.2))) none u⟩)
    (by simp [ownAt, hrs, barRec, (bar_env t).1, (bar_env t).2])
  obtain ⟨b2, e3⟩ := hx.own_event (t := t) (i := 5) (k := 3) (j := 0)
    (x := .acc ⟨[.bar 0 0], .read (.strong .acquire .cta) (.wait (.past u.phase)) w⟩)
    (by simp [ownAt, hrs, barRec, (bar_env t).1])
  exact ⟨⟨a1, _, _, _, _, e1⟩, a2, b2, u, w, e2, e3⟩

/-- **No hang** (`Exec.HangAt`), admitted or not, when a thread all of whose events are done has its run's records
(`Full`): every thread holds the barrier's record (it is `Full`, or it waits at the record or after it); a least-ranked
waiting event answers (`Exec.no_hang_least`), by position a warp wait (its word's arrivals all done), then a barrier
wait, then a wait on `flag` (thread 0's init, arrive and copy done: it is `Full`, or it waits on `flag` after its
copy). -/
theorem hang_free {D : E → Prop}
    (hF : ∀ t, (∀ e, X.thOf e = some t → D e) → Full ((launch B src dst allocs).env d t.1 t.2) t.2 (runs t)) :
    ¬X.HangAt D := by
  classical
  have hx' := hx
  obtain ⟨name, -, hcov, hn, hro, -⟩ := hx'
  intro hh
  obtain ⟨hDi, -, hDu, hDt, -⟩ := id hh
  -- where a waiting event lies
  have hpos : ∀ b t ib kb z, X.WaitsAt D b → X.ev b = .own t (t, ib) kb z →
      (ib = 5 ∧ kb = 1 ∧ ∃ w, X.ev b = .own t (t, 5) 1 (.acc ⟨[.meet 0 (t.2 / 32) 0], .read .weak (.wait (.reached (((launch B src dst allocs).env d t.1 t.2).peers))) w⟩)) ∨
      (ib = 5 ∧ kb = 3 ∧ ∃ q w, X.ev b = .own t (t, 5) 3
        (.acc ⟨[.bar 0 0], .read (.strong .acquire .cta) (.wait (.past q)) w⟩)) ∨
      (ib = 7 + off t.2 ∧ kb = 1) := by
    intro b t ib kb z hb hbe
    obtain ⟨t', w, h | ⟨q, h⟩ | h⟩ := block_kind hA hx hb.2.1
    all_goals
      have h' := h
      rw [hbe, Event.own.injEq] at h'
      obtain ⟨rfl, h2, rfl, -⟩ := h'
      have h3 := congrArg Prod.snd h2
      simp only at h3
      subst h3
    · exact .inl ⟨rfl, rfl, w, h⟩
    · exact .inr (.inl ⟨rfl, rfl, q, w, h⟩)
    · exact .inr (.inr ⟨rfl, rfl⟩)
  -- a thread with an event not done waits (a unit event's issuer is not done)
  have hwt : ∀ t e, X.thOf e = some t → ¬D e → ∃ b, X.WaitsAt D b ∧ X.thOf b = some t := by
    intro t e he hne
    obtain ⟨a, hta, hna, hat⟩ : ∃ a, X.IsThread a ∧ ¬D a ∧ X.thOf a = some t := by
      cases hev : X.ev e with
      | init l v => simp [Exec.thOf, hev] at he
      | own t1 r k y => exact ⟨e, ⟨_, _, _, _, hev⟩, hne, he⟩
      | unit i bd =>
        cases hi : X.ev i with
        | own t1 r k y =>
          refine ⟨i, ⟨_, _, _, _, hi⟩, fun hDi' => hne (hDu e i hDi' (by simp [Exec.issueOf, hev])), ?_⟩
          simpa [Exec.thOf, hev, hi] using he
        | _ => simp [Exec.thOf, hev, hi] at he
    obtain ⟨b, hb, hbe⟩ := hDt a hta hna
    refine ⟨b, hb, ?_⟩
    rcases hbe with rfl | ⟨t1, r1, r2, k1, k2, x1, y1, h1, h2, -⟩
    · exact hat
    · simp only [Exec.thOf, h2] at hat; simp [Exec.thOf, h1, hat]
  -- every thread holds the barrier's record: it is `Full`, or it waits at the record or after it
  have h6 : ∀ t, ∃ ins u0 w0 u w, (runs t)[5]? =
      some (barRec ((launch B src dst allocs).env d t.1 t.2) 0 5 ins u0 w0 u w) := by
    intro t
    by_cases hall : ∀ e, X.thOf e = some t → D e
    · obtain ⟨-, -, w0, q0, w1, q1, -, -, i, u0, w0', u, w, M, v, w', x, n, ls, -, -, -, hrs⟩ := hF t hall
      exact ⟨i, u0, w0', u, w, by simp [hrs, pre]⟩
    · push Not at hall
      obtain ⟨e, he, hne⟩ := hall
      obtain ⟨b, hb, hbt⟩ := hwt t e he hne
      obtain ⟨k, s, hAt⟩ := hA t
      obtain ⟨t2, w, h | ⟨q, h⟩ | h⟩ := block_kind hA hx hb.2.1
      all_goals
        obtain rfl : t2 = t := by simpa [Exec.thOf, h] using hbt
        obtain ⟨i, j, hr, -, ho⟩ := Prog.own_name hn h
        obtain rfl := (Prod.mk.inj hr).2
        exact bar_at hAt (ownAt_mem ho) (by omega)
  -- a thread's events before a position where it does not wait are done
  have hlow : ∀ t p1 p2, (∀ b ib kb z, X.WaitsAt D b → X.ev b = .own t (t, ib) kb z →
      ib < p1 ∨ (ib = p1 ∧ kb < p2) → False) →
      ∀ a i k y, X.ev a = .own t (t, i) k y → i < p1 ∨ (i = p1 ∧ k < p2) → D a := by
    intro t p1 p2 hno a i k y hae hik
    by_contra hna
    obtain ⟨b, hb, hba⟩ := hDt a ⟨_, _, _, _, hae⟩ hna
    obtain ⟨t', r', kb, z, hbe⟩ := hb.thread
    obtain ⟨ib, -, rfl, -⟩ := (ev_shape hA).own hx.upTo hbe
    rcases hba with rfl | hpo
    · have h' := hbe
      rw [hae, Event.own.injEq] at h'
      obtain ⟨rfl, h2, rfl, rfl⟩ := h'
      have h3 := congrArg Prod.snd h2
      simp only at h3
      subst h3
      exact hno _ _ _ _ hb hae hik
    · obtain ⟨rfl, h⟩ := hx.upTo.po_at hpo hbe hae
      exact hno _ _ _ _ hb hbe (by omega)
  have hpo : ∀ a b e, X.po a b → X.po b e → X.po a e := fun _ _ _ => hx.upTo.po_trans
  -- a least-ranked wait answers (`Exec.no_hang_least`): a warp wait ranked first, then a barrier wait, then a wait on
  -- `flag`
  refine no_hang_least (fun b => if ∃ wp, X.In b (Loc.meet 0 wp 0) then 0 else if X.In b (.bar 0 0) then 1 else 2)
    (fun H hperf hHadm b hb hmin => ?_) hh
  -- a wait at a warp's word whose arrivals are all done, as many as it waits for, answers
  have hword : ∀ b l wp t r k s n w, l = .meet 0 wp 0 → X.WaitsAt D b →
      X.ev b = .own t r k (.acc ⟨[l], .read s (.wait (.reached n)) w⟩) → (∀ a, X.Arrival l a → D a) →
      (∃ P : Finset (Th B src dst allocs), (∀ t' ∈ P, ∃ a r k s u,
        X.ev a = .own t' r k (.acc ⟨[l], .rmw s .rendezvousArrive none u⟩)) ∧ n ≤ P.card) → X.AnswersLast H b := by
    intro b l wp t r k s n w hl hb hbe hall ⟨P, hP, hnP⟩
    obtain ⟨A, hAm, -⟩ := arrivals (fun t' a => ∃ r k s u, X.ev a = .own t' r k (.acc ⟨[l], .rmw s .rendezvousArrive none u⟩))
      (word_one hA hx)
    have hPA : P.card ≤ A.card := by
      have : Nonempty E := ⟨b⟩
      choose! g hg using hP
      refine Finset.card_le_card_of_injOn g (by intro t' ht'; exact (hAm _).2 ⟨t', hg t' ht'⟩) ?_
      intro t1 h1 t2 h2 heq
      obtain ⟨r1, k1, s1, u1, e1⟩ := hg t1 h1
      obtain ⟨r2, k2, s2, u2, e2⟩ := hg t2 h2
      rw [heq] at e1; rw [e1] at e2; exact (Event.own.inj e2).1
    obtain ⟨e1, he1⟩ := hcov (.init l) (by simp [Prog.evAt])
    obtain ⟨v1, hi1⟩ : ∃ v1, X.ev e1 = .init l v1 := by
      have := hn e1; rw [he1] at this; simp only [Prog.evAt, Option.some.injEq] at this
      cases h : X.ev e1 <;> rw [h] at this <;> simp [Event.mapE] at this
      obtain ⟨rfl, rfl⟩ := this; exact ⟨_, rfl⟩
    exact Counted.answer (hl ▸ word_counted hA hx wp) hperf hHadm ⟨_, _, hi1⟩
      (by simp [Exec.In, Exec.fp, hi1]) (hDi _ ⟨_, _, hi1⟩) (fun a => hAm a) (fun a ha => hall a ((hAm a).1 ha)) hbe
      (hnP.trans hPA)
  -- a warp wait answers: nothing blocks before a warp arrival
  have keyW : ∀ b t w, X.WaitsAt D b → X.ev b = .own t (t, 5) 1 (.acc ⟨[.meet 0 (t.2 / 32) 0], .read .weak (.wait (.reached (((launch B src dst allocs).env d t.1 t.2).peers))) w⟩) → X.AnswersLast H b := by
    intro b t w hb hbe
    refine hword b _ _ t _ _ _ _ w rfl hb hbe (fun a ha => ?_) ?_
    · obtain ⟨t', x, -, hae⟩ := arrival_at hA hx ha
      refine hlow t' 5 1 (fun b' ib kb z hb' hbe' hlt => ?_) a 5 0 x hae (.inr ⟨rfl, by norm_num⟩)
      rcases hpos b' t' ib kb z hb' hbe' with ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl⟩ <;> omega
    · have hlt : ∀ k : Fin (min 32 (B - t.2 / 32 * 32)), t.2 / 32 * 32 + k.val < (launch B src dst allocs).nthreads :=
        fun k => by have := k.isLt; simp only [KLaunch.nthreads, PTX.vol, KLaunch.line]; omega
      let mk : Fin (min 32 (B - t.2 / 32 * 32)) → Th B src dst allocs := fun k => (t.1, ⟨t.2 / 32 * 32 + k.val, hlt k⟩)
      let P : Finset (Th B src dst allocs) := Finset.univ.filter fun t' => (t'.2 : Nat) / 32 = (t.2 : Nat) / 32
      refine ⟨P, fun t' ht' => ?_, ?_⟩
      · have hw : (t'.2 : Nat) / 32 = (t.2 : Nat) / 32 := (Finset.mem_filter.1 ht').2
        obtain ⟨⟨a, r, k, s, u, ha⟩, -⟩ := arrives hA hx t' (h6 t')
        exact ⟨a, r, k, s, u, by rw [ha, hw]⟩
      · rw [KLaunch.line_peers]
        calc min 32 (B - t.2 / 32 * 32) = (Finset.univ : Finset (Fin (min 32 (B - t.2 / 32 * 32)))).card :=
              (Finset.card_fin _).symm
          _ ≤ P.card := by
            refine Finset.card_le_card_of_injOn mk (by intro k _; simp only [P, mk, Finset.coe_filter,
              Finset.mem_univ, true_and, Set.mem_ofPred_eq]; have := k.isLt; omega) ?_
            intro k1 _ k2 _ h
            have := congrArg (fun x : Th B src dst allocs => (x.2 : Nat)) h
            simp only [mk] at this
            exact Fin.ext (by omega)
  by_cases hbW : ∃ wp, X.In b (Loc.meet 0 wp 0)
  · obtain ⟨t, w, hbe | ⟨q, hbe⟩ | hbe⟩ := block_kind hA hx hb.2.1
    · exact keyW b t w hb hbe
    all_goals obtain ⟨wp, hl⟩ := hbW; simp [Exec.In, Exec.fp, hbe, Ev.fp, f8] at hl
  have hW : ∀ b' t w, X.WaitsAt D b' → X.ev b' ≠ .own t (t, 5) 1 (.acc ⟨[.meet 0 (t.2 / 32) 0], .read .weak (.wait (.reached (((launch B src dst allocs).env d t.1 t.2).peers))) w⟩) := fun b' t w hb' hbe' => by
    have := hmin b' hb'
    simp only [hbW, show ∃ wp, X.In b' (Loc.meet 0 wp 0) from ⟨t.2 / 32, by simp [Exec.In, Exec.fp, hbe', Ev.fp]⟩,
      ↓reduceIte] at this
    split_ifs at this <;> omega
  -- a thread's events before its barrier wait are done: only a warp wait blocks before it
  have hD5 : ∀ t' a i k y, X.ev a = .own t' (t', i) k y → i < 5 ∨ (i = 5 ∧ k < 3) → D a := fun t' =>
    hlow t' 5 3 fun b' ib kb z hb' hbe' hlt => by
      rcases hpos b' t' ib kb z hb' hbe' with ⟨rfl, rfl, w', h⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl⟩
      · exact hW b' t' w' hb' h
      all_goals omega
  by_cases hbR : X.In b (.bar 0 0)
  · -- a barrier wait answers: every thread's arrival is done, and the wait is for the phase its arrival read
    -- (`Exec.BarWord.answer`)
    obtain ⟨t, w, hbe | ⟨q, hbe⟩ | hbe⟩ := block_kind hA hx hb.2.1
    · exact absurd ⟨t.2 / 32, by simp [Exec.In, Exec.fp, hbe, Ev.fp]⟩ hbW
    swap; · simp [Exec.In, Exec.fp, hbe, Ev.fp, f8] at hbR
    -- the wait's phase is its arrival's, the first
    obtain ⟨-, a, b', u, w', ha, hb'⟩ := arrives hA hx t (h6 t)
    obtain rfl := (ev_shape hA).acc_unique hx.upTo hbe hb'
    have hq : q = u.phase := by
      have h' := hbe.symm.trans hb'
      simp at h'
      exact h'.1
    obtain ⟨e1, he1⟩ := hcov (.init (.bar 0 0)) (by simp [Prog.evAt])
    obtain ⟨v1, hi1⟩ : ∃ v1, X.ev e1 = .init (.bar 0 0) v1 := by
      have := hn e1; rw [he1] at this; simp only [Prog.evAt, Option.some.injEq] at this
      cases h : X.ev e1 <;> rw [h] at this <;> simp [Event.mapE] at this
      obtain ⟨rfl, rfl⟩ := this; exact ⟨_, rfl⟩
    have hbw : X.WaitsOn (.bar 0 0) (X.rv a).phase t b :=
      ⟨(t, 5), 3, w, by rw [show X.rv a = u by simp [Exec.rv, ha, Op.rv?, Exec.acc?], ← hq]; exact hbe⟩
    exact BarWord.answer hh hpo hperf hHadm (bar_word hA hx) (w1 := e1) ⟨_, _, hi1⟩
      (by simp [Exec.In, Exec.fp, hi1]) hb ⟨_, _, _, ha⟩ hbw ⟨t, _, _, _, _, _, _, ha, hbe, .inr ⟨rfl, by norm_num⟩⟩
      fun t' _ => by
        obtain ⟨-, a', -, u', -, ha', -⟩ := arrives hA hx t' (h6 t')
        exact ⟨a', ⟨_, _, _, ha'⟩, rfl, hD5 t' a' 5 2 _ ha' (.inr ⟨rfl, by norm_num⟩)⟩
  have hR : ∀ b' t q w, X.WaitsAt D b' → X.ev b' ≠ .own t (t, 5) 3
      (.acc ⟨[.bar 0 0], .read (.strong .acquire .cta) (.wait (.past q)) w⟩) := fun b' t q w hb' hbe' => by
    have := hmin b' hb'
    simp only [hbW, hbR, show X.In b' (.bar 0 0) by simp [Exec.In, Exec.fp, hbe', Ev.fp], ↓reduceIte] at this
    split_ifs at this <;> omega
  -- so the wait is on `flag`
  obtain ⟨q, hq, rfl⟩ : ∃ q, X.WaitsAt D q ∧ q = b := ⟨b, hb, rfl⟩
  obtain ⟨t, w, hqe | ⟨p, hqe⟩ | hqe⟩ := block_kind hA hx hq.2.1
  · exact (hW q t w hq hqe).elim
  · exact (hR q t p w hq hqe).elim
  have hB0 : 0 < B := by have := t.2.isLt; simp [KLaunch.nthreads, KLaunch.line] at this; omega
  -- thread 0 holds its copy (record 8): it is `Full`, or it waits on `flag` (record 9)
  obtain ⟨r9, h9⟩ : ∃ r, (runs (th0 hB0))[8]? = some r := by
    by_cases hall : ∀ e, X.thOf e = some (th0 hB0) → D e
    · obtain ⟨-, -, w0, q0, w1, q1, -, -, i, u0, w0', u, w, M, v, w', x, n, ls, hM, -, -, hrs⟩ := hF _ hall
      rcases hM with ⟨-, v1, ls1, v2, w2, -, rfl⟩ | ⟨ht, -⟩
      · exact ⟨cp ls1 v2 w2, by simp [hrs, pre]⟩
      · exact absurd rfl ht
    · push Not at hall
      obtain ⟨e, he, hne⟩ := hall
      obtain ⟨b, hb, hbt⟩ := hwt _ e he hne
      obtain ⟨t2, w, h | ⟨p', h⟩ | h⟩ := block_kind hA hx hb.2.1
      · exact absurd h (hW b t2 w hb)
      · exact absurd h (hR b t2 p' w hb)
      · obtain rfl : t2 = th0 hB0 := by simpa [Exec.thOf, h] using hbt
        obtain ⟨i, j, hr, -, ho⟩ := Prog.own_name hn h
        obtain rfl := (Prod.mk.inj hr).2
        obtain ⟨-, hlt⟩ := positions_prefix (List.prefix_refl _) (ownAt_mem ho)
        exact ⟨_, List.getElem?_eq_getElem (by simp [off, KLaunch.th] at hlt ⊢; omega)⟩
  -- thread 0's init, arrive and copy issue are done, and the copy's complete-tx
  obtain ⟨k0, s0, hA0⟩ := hA (th0 hB0)
  obtain ⟨-, ls, -, v, -, w', -, -, -, -, -, rfl⟩ := stop_copy hA0 h9
  obtain ⟨i0, am, j, rd, c, sg, va, hi0, ham, hj, hrd, hc, hsg, hu, -⟩ := copy_ctx hA hx hB0 rfl h9
  have hD0 : ∀ a i k y, X.ev a = .own (th0 hB0) (th0 hB0, i) k y → i ≤ 8 → D a := by
    intro a i k y hae hi
    refine hlow (th0 hB0) 9 1 (fun b' ib kb z hb' hbe' hlt => ?_) a i k y hae (by omega)
    rcases hpos b' _ ib kb z hb' hbe' with ⟨rfl, rfl, w', h⟩ | ⟨rfl, rfl, p', w', h⟩ | ⟨rfl, rfl⟩
    · exact hW b' _ w' hb' h
    · exact hR b' _ p' w' hb' h
    · simp [off, KLaunch.th] at hlt
  have hDj := hD0 j 8 0 _ hj (by norm_num)
  have hDsg : D sg := hDu sg j hDj (by simp [Exec.issueOf, hsg])
  obtain ⟨xi, rfl⟩ : ∃ x : {e // D e}, x.1 = i0 := ⟨⟨i0, hD0 i0 4 0 _ hi0 (by norm_num)⟩, rfl⟩
  obtain ⟨xm, rfl⟩ : ∃ x : {e // D e}, x.1 = am := ⟨⟨am, hD0 am 7 0 _ ham (by norm_num)⟩, rfl⟩
  obtain ⟨xs, rfl⟩ : ∃ x : {e // D e}, x.1 = sg := ⟨⟨sg, hDsg⟩, rfl⟩
  obtain ⟨xj, rfl⟩ : ∃ x : {e // D e}, x.1 = j := ⟨⟨j, hDj⟩, rfl⟩
  -- in the hang's execution, the init is caused before both updates
  have hroH : H.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2 := hperf.2.1.trans hro
  have hiH := hperf.own (x := xi) hi0
  have hmH := hperf.own (x := xm) ham
  have hjH := hperf.own (x := xj) hj
  obtain ⟨_, hsH⟩ := hperf.unit_rmw (x := xs) hsg
  have hcm : H.Cause xi xm := cause_of_po hroH hiH hmH (.inl (by norm_num))
  have hcs : H.Cause xi xs := Copy.init_signal hiH hsH rfl
    (fun l => by simp [Exec.In, Exec.fp, hiH, hsH, Ev.fp])
    (CausalPo.base ⟨Prog.po_own hroH hiH hjH (.inl (by norm_num)), by simp [Exec.tcgen05, Exec.tcAfterFence, hiH, hjH, AsyncOp.tcgen05, AsyncOp.committed]⟩)
  -- `flag`'s writes: initial values, the init and the two updates
  obtain ⟨A, hAc, hwX, harr, -, -, -⟩ := f8_tx hA hx (t0 := th0 hB0) rfl hi0
  have hAeq : ∀ a ∈ A, a = xm.1 ∨ a = xs.1 := by
    intro a ha
    rcases (hAc a).1 ha with ⟨va', he⟩ | ⟨j', w'', he⟩
    · exact .inl ((ev_shape hA).acc_unique hx.upTo he ham)
    · obtain ⟨-, rfl | rfl | rfl⟩ := hu a j' _ he
      · rw [hrd] at he; simp [Access.signal] at he
      · rw [hc] at he; simp [Access.signal] at he
      · exact .inr rfl
  have hwH : ∀ x, H.Writes x → H.Overlap x xi → H.IsInit x ∨ x = xi ∨ x = xm ∨ x = xs := by
    intro x hxw ⟨l, hxl, hil⟩
    rcases hwX x.1 ((hperf.Writes x).1 hxw) ⟨l, (hperf.In x l).1 hxl, (hperf.In xi l).1 hil⟩ with hi | h | h
    · exact .inl ((hperf.IsInit x).2 hi)
    · exact .inr (.inl (Subtype.ext h))
    · rcases hAeq _ h with h | h
      · exact .inr (.inr (.inl (Subtype.ext h)))
      · exact .inr (.inr (.inr (Subtype.ext h)))
  have hupd : ∀ x, x = xm ∨ x = xs → H.Reads x ∧ H.Writes x ∧ ¬H.IsInit x ∧ H.fp x = H.fp xi ∧ H.Cause xi x ∧
      H.wv x = (Upd.mbStep (arrOf X x.1) (txOf X x.1) (H.rv x)).getD (H.rv x) := by
    intro x hx
    have hxA : x.1 ∈ A := by
      rcases hx with rfl | rfl
      · exact (hAc _).2 (.inl ⟨va, ham⟩)
      · exact (hAc _).2 (.inr ⟨_, _, hsg⟩)
    obtain ⟨hr, hw, hi, -, hwv⟩ := harr x.1 hxA
    refine ⟨(hperf.agree x).2.1.2 hr, (hperf.Writes x).2 hw, fun h => hi ((hperf.IsInit x).1 h), ?_, ?_, by
      rw [hperf.wv, hperf.rv]; exact hwv⟩
    · rcases hx with rfl | rfl
      · simp [Exec.fp, hmH, hiH, Ev.fp]
      · simp [Exec.fp, hsH, hiH, Ev.fp]
    · rcases hx with rfl | rfl
      · exact hcm
      · exact hcs
  -- the coherence-later update read the other, which read the init: the phase completed, and the wait answers
  have hl0 : (.byte "flag" (some (0, none)) 0 : Loc) ∈ H.fp xi := by simp [Exec.fp, hiH, Ev.fp, f8]
  obtain ⟨hiw, hir, hiv⟩ := LemSync.mb_init hiH
  have hfin : ∀ a b, (a = xm ∧ b = xs) ∨ (a = xs ∧ b = xm) → H.co a b → X.AnswersLast H q := by
    intro a b hab hco
    have ha := hupd a (by rcases hab with ⟨rfl, -⟩ | ⟨rfl, -⟩ <;> simp)
    have hb := hupd b (by rcases hab with ⟨-, rfl⟩ | ⟨-, rfl⟩ <;> simp)
    have hat : H.AtomicWith a b := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .inr ⟨by simp [Exec.obj, hmH, Op.obj, Upd.obj, Exec.acc?], by simp [Exec.obj, hsH, Op.obj, Upd.obj, Exec.acc?],
          fun l => by simp [Exec.In, Exec.fp, hmH, hsH, Ev.fp]⟩
      · exact .inr ⟨by simp [Exec.obj, hsH, Op.obj, Upd.obj, Exec.acc?], by simp [Exec.obj, hmH, Op.obj, Upd.obj, Exec.acc?],
          fun l => by simp [Exec.In, Exec.fp, hmH, hsH, Ev.fp]⟩
    obtain ⟨hra, hrb, hlast⟩ := Copy.two_updates hHadm (fun x hx ho => by
        rcases hwH x hx ho with h | h | h | h <;> rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [h])
      hiw hir (not_init_own hiH) hl0 ha.1 ha.2.1 ha.2.2.1 ha.2.2.2.1 hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1
      ha.2.2.2.2.1 hb.2.2.2.2.1 hat hco
      (Or.inl ⟨by rw [hiv]; simp [Val.obj], by rw [ha.2.2.2.1]; exact List.ne_nil_of_mem hl0⟩)
      (fun hr => Or.inl ⟨by
        rw [ha.2.2.2.2.2, hr, hiv]
        obtain ⟨s', hs'⟩ := Upd.mbStep_getD (arrOf X a.1) (txOf X a.1) (MbState.fresh c1.1)
        rw [hs']; simp [Val.obj], by rw [hb.2.2.2.1]; exact List.ne_nil_of_mem hl0⟩)
    have hwb : H.wv b = .mbar ⟨1, 1, 1, 0⟩ := by
      rw [hb.2.2.2.2.2, hrb, ha.2.2.2.2.2, hra, hiv]
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · simp [arrOf, txOf, Exec.upd?, ham, hsg, Access.signal, Exec.acc?]
        decide
      · simp [arrOf, txOf, Exec.upd?, ham, hsg, Access.signal, Exec.acc?]
        decide
    have hbl0 : H.In b (.byte "flag" (some (0, none)) 0) := by simp [Exec.In, hb.2.2.2.1, hl0]
    refine ⟨.mbar ⟨1, 1, 1, 0⟩, rfl, ⟨b, _, by simp [Exec.In, Exec.fp, hqe, Ev.fp, f8], hb.2.1, hbl0,
      (hlast b _ hb.2.1 hbl0 hl0).2 rfl⟩, fun w' l' hql' hw'1 hw'2 hw'3 => ?_,
      by simp [Exec.grant?, Option.elim, Exec.acc?, hqe, Op.withVal, Op.answers, Cond.eval]⟩
    have hl' : l' ∈ H.fp xi := by simpa [Exec.In, Exec.fp, hqe, Ev.fp, hiH] using hql'
    obtain rfl := (hlast w' l' hw'1 hw'2 hl').1 hw'3
    exact hwb
  have hne : xm ≠ xs := fun h => by have := congrArg H.ev h; rw [hmH, hsH] at this; cases this
  rcases hHadm.wf.co_total xm xs (hupd xm (.inl rfl)).2.1 (hupd xs (.inr rfl)).2.1
      ⟨.byte "flag" (some (0, none)) 0, by simp only [Exec.In, (hupd xm (.inl rfl)).2.2.2.1]; exact hl0,
        by simp only [Exec.In, (hupd xs (.inr rfl)).2.2.2.1]; exact hl0⟩
      hne with hco | hco
  · exact hfin xm xs (.inl ⟨rfl, rfl⟩) hco
  · exact hfin xs xm (.inr ⟨rfl, rfl⟩) hco

end Ends

/-- **The program does not hang** (`Prog.Hangs`), for every launch of one CTA and a 1-D block the contract admits: a
thread all of whose events are done has exited, so its run is `Full` (`hang_free`). -/
theorem no_hang {d : KDecoded} (hd : decodeKernelText text = .ok d) {B src dst : Nat} {allocs : List Alloc}
    (hℓ : (launch B src dst allocs).Admits d) : ¬((launch B src dst allocs).prog d).Hangs := by
  obtain ⟨-, -, -, hB⟩ := KLaunch.line_shape hℓ
  rintro ⟨runs, hsched, E, X, D, hx, hh, hth⟩
  have hR := (Prog.Runs.of_post hsched hth).1
  have hA : ∀ th, ∃ k s, ann ((launch B src dst allocs).env d th.1 th.2) th.2 k s (runs th) := fun th =>
    let ⟨s, g, _⟩ := hth th
    let ⟨_, h⟩ := ((th_annot hd hB th).run g).1
    ⟨_, s, h⟩
  exact hang_free hA hx (fun th hall => let ⟨_, g, hxs⟩ := hth th
    th_full hd hB th g (hx.exited ((KDecoded.is_of decoded hd).noCancel (by simp [body])) hR (hxs hall))) hh

/-- **The copy hand-off is safe** (`Prog.Safe`), for every launch `no_fault` covers: it is defined (`defined`), no
thread's run has more than 41 records (`bounded`), nothing done is faulty (`no_fault`), and it does not hang
(`no_hang`). That a complete run has an admitted execution is not proved here. -/
theorem safe {d : KDecoded} (hd : decodeKernelText text = .ok d) {B src dst : Nat} {allocs : List Alloc}
    (hℓ : (launch B src dst allocs).Admits d) {ai ao oi oo : Nat} {Ai Ao : Alloc}
    (hAi : allocs[ai]? = some Ai) (hsrc : src = Ai.base + oi) (hoi : oi + 16 ≤ Ai.size) (hsal : src % 16 = 0)
    (hin : ∀ i < 16, (launch B src dst allocs).init d (.heap ai (oi + i)) ≠ .leftover)
    (hAo : allocs[ao]? = some Ao) (hdst : dst = Ao.base + oo) (hoo : oo + 4 * B ≤ Ao.size) (hdal : dst % 4 = 0) :
    ((launch B src dst allocs).prog d).Safe :=
  ⟨defined hd hℓ hAi hsrc hoi hsal hAo hdst hoo hdal,
    ⟨41, fun _ ⟨hrun, _⟩ _ _ hx hadm => ⟨fun th => let ⟨_, g⟩ := hrun th; bounded hd hℓ th g,
      fun h => no_fault hd hℓ hAi hsrc hoi hsal hin hAo hdst hoo hdal hrun hx hadm (.inl h),
      fun _ => no_fault hd hℓ hAi hsrc hoi hsal hin hAo hdst hoo hdal hrun hx hadm⟩⟩,
    no_hang hd hℓ⟩

end Lachesis.CopyHandoff

