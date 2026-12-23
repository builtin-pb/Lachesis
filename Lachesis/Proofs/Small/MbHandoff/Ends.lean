import Proofs.Small.MbHandoff.Kernel

/-!
# The mbarrier hand-off: a bound, and no hang

`ends`, for `MbHandoff`'s kernel and every launch of a one-dimensional block of one CTA, 1 to 1,024 threads, that the
contract admits: no thread's run from its start has more than 27 steps (`Annot.bound`), and the program does not hang
(`Prog.Hangs`): no execution of runs stopped anywhere, admitted or not, stalls (`Exec.HangAt`) where each thread whose
events are all done has exited. Every thread then holds the barrier's record: it exited, or it waits, at the record or
after it (`bar_rec`). Take a waiting event of least rank (`Exec.no_hang_least`): at a warp's word if a thread waits at
one, else at the barrier's word if one waits there; else a reader's wait on `flag`. Nothing blocks thread 0 before its init and its arrive but its waits
at the barrier's words (`block_before0`), so both are done; in the hang's execution the init is caused before the
arrive, so the arrive is `flag`'s coherence-last write (`LemLast.co_last`) and read the init's fresh object
(`LemLast.rv_last`): it completed phase 0, and the reader's wait of parity 0 answers; thread 0 waits at neither word,
nor on `flag`, so it exited.
-/

namespace Lachesis.MbHandoff

open Lachesis Lachesis.Front Lachesis.Exec

set_option linter.unusedSectionVars false

section Launch

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {B : Nat} {allocs : List Alloc}
include hd

section Exec

variable (hB : B ≤ 1024) {runs : Th B allocs → List (StepOut Loc)}
  (hrun : ∀ th, ∃ s, Run (((launch B allocs).prog d).env th) (((launch B allocs).prog d).env th).start (runs th) s)
  {E : Type} {X : Exec (ids (Th B allocs) Nat Nat Loc) E} (hx : ((launch B allocs).prog d).Executes runs X)
include hB hrun hx

/-- A wait for a count is a warp's, at its instance word, for its participants. -/
theorem wait_n {b : E} {t : Th B allocs} {r : (ids (Th B allocs) Nat Nat Loc).Rec} {k n : Nat} {l : Loc}
    {s : Strength Rd} {w : Val} (h : X.ev b = .own t r k (.acc ⟨[l], .read s (.wait (.reached n)) w⟩)) :
    l = W t ∧ n = ((launch B allocs).env d t.1 t.2).peers := by
  rcases (ev_shape hd hB hrun).ev_cases hx.upTo (th_units hd hB hrun) b with ⟨l', h'⟩ | ⟨t', i, k', j, x, h', hsh⟩
  · rw [h] at h'; cases h'
  · rw [h] at h'
    obtain ⟨rfl, -, rfl, rfl⟩ := Event.own.inj h'
    obtain ⟨hw1, hw2, hw3⟩ := env_words (d := d) t
    simp only [Shape, hw1, hw2, hw3] at hsh
    rcases hsh with ⟨-, -, -, -, hx⟩ | ⟨-, -, -, ins, hx⟩ | ⟨-, -, -, u0, hx⟩ | ⟨-, -, -, w0, hx⟩ | ⟨-, -, -, u, hx⟩ |
      ⟨-, -, -, q₀, w', hx⟩ | ⟨-, -, -, -, hx⟩ | ⟨-, -, -, -, v, hx⟩ | ⟨-, -, -, -, v, hx⟩ | ⟨-, -, -, -, w', hx⟩ |
      ⟨-, -, -, -, v, hx⟩ | hx
    all_goals first
      | (cases hx; exact ⟨rfl, rfl⟩)
      | cases (Access.mk.inj (Ev.acc.inj hx)).2
      | cases hx

/-- **A thread holding the barrier's record arrives** at its warp's instance word and at the barrier's word. -/
theorem arrives (t : Th B allocs) {i : Offers} {u0 w0 u w : Val}
    (h4 : (runs t)[3]? = some (barRec ((launch B allocs).env d t.1 t.2) 0 3 i u0 w0 u w)) :
    (∃ a, Arrival X (W t) t a) ∧ ∃ a, Arrival X R t a := by
  obtain ⟨hw1, hw2, -⟩ := env_words (d := d) t
  obtain ⟨a1, e1⟩ := hx.own_of h4 (k := 0) (j := 1) rfl
  obtain ⟨a2, e2⟩ := hx.own_of h4 (k := 2) (j := 0) rfl
  rw [hw1] at e1
  rw [hw2] at e2
  exact ⟨⟨a1, _, _, _, _, _, e1⟩, ⟨a2, _, _, _, _, _, e2⟩⟩

/-- **A blocking event**: a thread's wait at its warp's word for a count (stage 1) or at the barrier's word for a phase
(stage 3) of the barrier's record, or a reader's wait on `flag`. -/
theorem block_shape {b : E} (hb : X.blocks b) : (∃ (t : Th B allocs) (n : Nat) (s : Strength Rd) (w : Val),
    X.ev b = .own t (t, 3) 1 (.acc ⟨[W t], .read s (.wait (.reached n)) w⟩) ∨
      X.ev b = .own t (t, 3) 3 (.acc ⟨[R], .read (.strong .acquire .cta) (.wait (.past n)) w⟩)) ∨
    ∃ (t : Th B allocs) (w : Val), (t.2 : Nat) ≠ 0 ∧
      X.ev b = .own t (t, 5) 1 (.acc ⟨f8, .read (.strong .acquire .cta) (.wait (.parity false)) w⟩) := by
  rcases (ev_shape hd hB hrun).ev_cases hx.upTo (th_units hd hB hrun) b with ⟨l, h⟩ | ⟨t, i, k, j, x, h, hsh⟩
  · simp [Exec.blocks, h, Exec.acc?] at hb
  · obtain ⟨hw1, hw2, hw3⟩ := env_words (d := d) t
    simp only [Shape, hw1, hw2, hw3] at hsh
    rcases hsh with ⟨-, -, -, -, rfl⟩ | ⟨-, -, -, ins, rfl⟩ | ⟨-, -, -, u0, rfl⟩ | ⟨rfl, rfl, -, w0, rfl⟩ |
      ⟨-, -, -, u', rfl⟩ | ⟨rfl, rfl, -, q₀, w, rfl⟩ | ⟨-, -, -, -, rfl⟩ | ⟨-, -, -, -, v, rfl⟩ |
      ⟨-, -, -, -, v, rfl⟩ | ⟨ht, rfl, rfl, -, w, rfl⟩ | ⟨-, -, -, -, v, rfl⟩ | rfl
    all_goals try (simp [Exec.blocks, h, Op.blocks, Exec.acc?] at hb; done)
    · exact .inl ⟨t, _, _, _, .inl h⟩
    · exact .inl ⟨t, _, .weak, _, .inr h⟩
    · exact .inr ⟨t, _, ht, h⟩

/-- An arrival's stage: its warp's word's at stage 0, the barrier's at stage 2, of the barrier's record. -/
theorem arrival_stage {a : E} {l : Loc} {t : Th B allocs} (ha : Arrival X l t a) :
    ∃ k s up u, X.ev a = .own t (t, 3) k (.acc ⟨[l], .rmw s up none u⟩) ∧
      ((l = W t ∧ k = 0) ∨ (l = R ∧ k = 2)) := by
  obtain ⟨i, k, s, up, u, h⟩ := ha
  rcases arrival_pos hd hB hrun hx.upTo h with ⟨hl, rfl, rfl⟩ | ⟨hl, rfl, rfl⟩
  · exact ⟨0, s, up, u, h, .inl ⟨hl, rfl⟩⟩
  · exact ⟨2, s, up, u, h, .inr ⟨hl, rfl⟩⟩

/-- **What blocks before an arrival**: only a warp's wait, before its thread's arrival at the barrier's word. -/
theorem block_before {a b : E} {l : Loc} {t : Th B allocs} (ha : Arrival X l t a) (hb : X.blocks b)
    (hpo : b = a ∨ X.po b a) : l = R ∧ X.In b (W t) := by
  have hx' := hx
  obtain ⟨-, -, -, -, hro, -⟩ := hx'
  obtain ⟨k, s, up, u, h, hk⟩ := arrival_stage hd hB hrun hx ha
  obtain ⟨t', n, s', w, h' | h'⟩ | ⟨t', w, -, h'⟩ := block_shape hd hB hrun hx hb <;>
  rcases hpo with rfl | ⟨t1, r, r', k1, k2, x, y, h1, h2, hor⟩
  all_goals try (rw [h] at h'; simp at h'; done)
  all_goals
    rw [h'] at h1; rw [h] at h2
    simp only [Event.own.injEq] at h1 h2
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h1
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h2
    rw [hro] at hor
    simp only [Prod.mk.injEq, true_and, lt_self_iff_false, and_false, false_or] at hor
  all_goals first
    | omega
    | (rcases hk with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        first | omega | exact ⟨rfl, by simp [Exec.In, Exec.fp, h', Ev.fp]⟩)

/-- **What blocks before thread 0's events**: only its waits at the barrier's words (a reader's wait on `flag` is
another thread's). -/
theorem block_before0 {a b : E} {t : Th B allocs} {r : (ids (Th B allocs) Nat Nat Loc).Rec} {k : Nat} {x : Ev Loc}
    (ht : (t.2 : Nat) = 0) (ha : X.ev a = .own t r k x) (hna : X.blocks a = false) (hb : X.blocks b)
    (hpo : b = a ∨ X.po b a) : X.In b (W t) ∨ X.In b R := by
  rcases hpo with rfl | ⟨t1, r1, r2, k1, k2, y, z, h1, h2, -⟩
  · simp [hna] at hb
  obtain ⟨t', n, s', w, h' | h'⟩ | ⟨t', w, ht', h'⟩ := block_shape hd hB hrun hx hb
  all_goals
    rw [h'] at h1; rw [ha] at h2
    obtain ⟨rfl, -⟩ := Event.own.inj h1
    obtain ⟨rfl, -⟩ := Event.own.inj h2
  · exact .inl (by simp [Exec.In, Exec.fp, h', Ev.fp])
  · exact .inr (by simp [Exec.In, Exec.fp, h', Ev.fp])
  · exact absurd ht ht'

/-- **No stall**: at no events done `D` of an execution, admitted or not (a stall's is not: its waits never answer),
where each thread whose events are all done has exited, does a run stop for good with a thread not ended
(`Exec.HangAt`). Every thread holds the barrier's record: it exited, or it waits at the record or after it (`bar_rec`).
A least-ranked wait answers (`Exec.no_hang_least`), a wait at a warp's word ranked first, at the barrier's word next,
on `flag` last: every arrival at its word is done (`block_before`: only a warp's wait, of lower rank, blocks before an
arrival at the barrier's word), every participant's (`arrives`). A warp's word is counted (`word_counted`) and its
arrivals number its wait's count (`KLaunch.line_peers`), so the wait answers (`Exec.Counted.answer`); at the barrier's
the wait is for the phase its thread's arrival read, every thread's arrival of which is done (`Exec.BarWord.answer`).
Else a reader waits on `flag`: thread 0's init and arrive are done (`block_before0`), and it exited (it waits at neither
word, nor on `flag`), the arrive is `flag`'s last write and read the init's fresh object, so it holds phase 1 and the
wait of parity 0 answers. -/
theorem hang_free {D : E → Prop}
    (hD : ∀ t, ∃ s, Run (((launch B allocs).prog d).env t) (((launch B allocs).prog d).env t).start (runs t) s ∧
      ((∀ e, X.thOf e = some t → D e) → Exited (((launch B allocs).prog d).env t) s)) : ¬X.HangAt D := by
  classical
  have hx' := hx
  obtain ⟨name, -, hcov, hn, hro, -⟩ := hx'
  intro hh
  have hDi := hh.1
  have hDt := hh.held
  -- a thread with an event not done waits
  have hwt : ∀ t e, X.thOf e = some t → ¬D e → ∃ b, X.WaitsAt D b ∧ X.thOf b = some t := by
    intro t e he hne
    have hte : X.IsThread e := by
      rcases (ev_shape hd hB hrun).ev_cases hx.upTo (th_units hd hB hrun) e with ⟨l, h⟩ | ⟨t1, i, k, j, y, h, -⟩
      · simp [Exec.thOf, h] at he
      · exact ⟨_, _, _, _, h⟩
    obtain ⟨b, hb, hbe⟩ := hDt e hte hne
    refine ⟨b, hb, ?_⟩
    rcases hbe with rfl | ⟨t1, r1, r2, k1, k2, x1, y1, h1, h2, -⟩
    · exact he
    · simp only [Exec.thOf, h2] at he; simp [Exec.thOf, h1, he]
  -- every thread holds the barrier's record: it exited, or it waits at the record or after it
  have hrec : ∀ t, (∃ a, Arrival X (W t) t a) ∧ ∃ a, Arrival X R t a := by
    intro t
    obtain ⟨s, g, hex⟩ := hD t
    have hA := ((th_annot hd hB t).run g).1
    suffices h : ∃ i u0 w0 u w, (runs t)[3]? = some (barRec ((launch B allocs).env d t.1 t.2) 0 3 i u0 w0 u w) by
      obtain ⟨_, _, _, _, _, h⟩ := h; exact arrives hd hB hrun hx t h
    by_cases hall : ∀ e, X.thOf e = some t → D e
    · have h13 := th_exited hd hB t hA.1 (hex hall)
      obtain ⟨-, hA⟩ := hA
      rw [h13] at hA
      simp only [ann] at hA
      rcases hA with ⟨-, ⟨h0, i, u0, w0, u, w, v, h⟩ | ⟨h0, i, u0, w0, u, w, v, w', x, h⟩⟩ <;>
        exact ⟨i, u0, w0, u, w, by simp [h, pre, h0]⟩
    · push Not at hall
      obtain ⟨e, he, hne⟩ := hall
      obtain ⟨b, hb, hbt⟩ := hwt t e he hne
      obtain ⟨t2, n, s2, w2, h | h⟩ | ⟨t2, w2, -, h⟩ := block_shape hd hB hrun hx hb.2.1
      all_goals
        obtain rfl : t2 = t := by simpa [Exec.thOf, h] using hbt
        exact bar_at hd hB hrun hx.upTo h (by decide)
  -- the least-ranked wait answers: at a warp's word, else at the barrier's, else on `flag`
  refine no_hang_least (fun b => if ∃ t : Th B allocs, X.In b (W t) then 0 else if X.In b R then 1 else 2)
    (fun H hperf hHadm b hb hmin => ?_) hh
  -- a wait at a warp's word all of whose arrivals are done answers
  have keyW : ∀ b l, X.WaitsAt D b → X.In b l → (∃ t : Th B allocs, l = W t) →
      (∀ t a, Arrival X l t a → D a) → X.AnswersLast H b := by
    intro b l hb hbl hl hall
    obtain ⟨t, r, k, s, n, w, hbe⟩ : ∃ t r k s n w,
        X.ev b = .own t r k (.acc ⟨[l], .read s (.wait (.reached n)) w⟩) := by
      obtain ⟨t, n, s, w, h | h⟩ | ⟨t, w, -, h⟩ := block_shape hd hB hrun hx hb.2.1
      · obtain rfl : l = W t := by simpa [Exec.In, Exec.fp, h, Ev.fp] using hbl
        exact ⟨_, _, _, _, _, _, h⟩
      · obtain rfl : l = R := by simpa [Exec.In, Exec.fp, h, Ev.fp] using hbl
        obtain ⟨t', ht'⟩ := hl; simp at ht'
      · have : l ∈ f8 := by simpa [Exec.In, Exec.fp, h, Ev.fp] using hbl
        obtain ⟨t', rfl⟩ := hl; simp [f8] at this
    obtain ⟨S, hS, -⟩ := arrivals (Arrival X l) fun _ _ _ => arrival_uniq hd hB hrun hx
    have hC := word_counted hd hB hrun hx hl
    -- they are the word's arrivals as `Exec.Counted` reads them
    have hA : ∀ a, a ∈ S ↔ X.Arrival l a := fun a => by
      refine (hS a).trans ⟨fun ⟨t', i, k, s, up, u, he⟩ => ?_, fun ⟨t', r, k, s, u, he⟩ => ⟨t', arrival_of_ev hd hB hrun hx he⟩⟩
      rcases hC.acc a (by simp [Exec.In, Exec.fp, he, Ev.fp]) (not_init_own he) with h | ⟨_, _, _, _, _, h⟩ |
        ⟨_, _, _, _, _, _, h⟩
      · exact h
      all_goals rw [he] at h; cases h
    -- the word counts every participant: one arrival each, all in complete runs
    have hcardS : ∀ P : Finset (Th B allocs), (∀ t' ∈ P, ∃ a, Arrival X l t' a) → P.card ≤ S.card := by
      intro P hP
      let g : Th B allocs → E := fun t' => if h : ∃ a, Arrival X l t' a then h.choose else b
      have hg : ∀ t' ∈ P, Arrival X l t' (g t') := fun t' ht' => by
        simp only [g, dif_pos (hP t' ht')]; exact (hP t' ht').choose_spec
      refine Finset.card_le_card_of_injOn g (by intro t' ht'; exact (hS _).2 ⟨t', hg t' ht'⟩) ?_
      intro t1 h1 t2 h2 heq
      exact arrival_fun (hg t1 h1) (heq ▸ hg t2 h2)
    have hle : n ≤ S.card := by
      obtain ⟨rfl, rfl⟩ := wait_n hd hB hrun hx hbe
      · rw [KLaunch.line_peers]
        have hlt : ∀ k : Fin (min 32 (B - t.2 / 32 * 32)), t.2 / 32 * 32 + k.val < (launch B allocs).nthreads :=
          fun k => by have := k.isLt; simp only [KLaunch.nthreads, PTX.vol, KLaunch.line]; omega
        let mk : Fin (min 32 (B - t.2 / 32 * 32)) → Th B allocs := fun k => (t.1, ⟨t.2 / 32 * 32 + k.val, hlt k⟩)
        let P : Finset (Th B allocs) := Finset.univ.filter fun t' => (t'.2 : Nat) / 32 = (t.2 : Nat) / 32
        calc min 32 (B - t.2 / 32 * 32) = (Finset.univ : Finset (Fin (min 32 (B - t.2 / 32 * 32)))).card :=
              (Finset.card_fin _).symm
          _ ≤ P.card := by
            refine Finset.card_le_card_of_injOn mk (by intro k _; simp only [P, mk, Finset.coe_filter,
              Finset.mem_univ, true_and, Set.mem_ofPred_eq]; have := k.isLt; omega) ?_
            intro k1 _ k2 _ h
            have := congrArg (fun x : Th B allocs => (x.2 : Nat)) h
            simp only [mk] at this
            exact Fin.ext (by omega)
          _ ≤ S.card := hcardS P fun t' ht' => by
            have hw : (t'.2 : Nat) / 32 = (t.2 : Nat) / 32 := (Finset.mem_filter.1 ht').2
            obtain ⟨a, ha⟩ := (hrec t').1
            refine ⟨a, ?_⟩
            have hW : W t' = W t := by simp only [W, hw]
            rwa [hW] at ha
    -- the word's initial value
    obtain ⟨e1, he1⟩ := hcov (.init l) (by simp [Prog.evAt])
    have hi1 : X.ev e1 = .init l ((launch B allocs).init d l) := by
      have := hn e1; rw [he1] at this; simp only [Prog.evAt, Option.some.injEq] at this
      cases h : X.ev e1 <;> rw [h] at this <;> simp [Event.mapE] at this
      obtain ⟨rfl, rfl⟩ := this; rfl
    exact hC.answer hperf hHadm ⟨_, _, hi1⟩ (by simp [Exec.In, Exec.fp, hi1]) (hDi e1 ⟨_, _, hi1⟩) hA
      (fun a ha => let ⟨t', ht'⟩ := (hS a).1 ha; hall t' a ht') hbe hle
  -- a wait at the barrier's word all of whose arrivals are done answers (`Exec.BarWord.answer`): it is for the phase its
  -- thread's arrival read
  have keyR : ∀ b, X.WaitsAt D b → X.In b R → (∀ t a, Arrival X R t a → D a) → X.AnswersLast H b := by
    intro b hb hbl hall
    obtain ⟨t, n, w, hbe⟩ : ∃ (t : Th B allocs) (n : Nat) (w : Val),
        X.ev b = .own t (t, 3) 3 (.acc ⟨[R], .read (.strong .acquire .cta) (.wait (.past n)) w⟩) := by
      obtain ⟨t, n, s, w, h | h⟩ | ⟨t, w, -, h⟩ := block_shape hd hB hrun hx hb.2.1
      · simp [Exec.In, Exec.fp, h, Ev.fp] at hbl
      · exact ⟨t, n, w, h⟩
      · simp [Exec.In, Exec.fp, h, Ev.fp, f8] at hbl
    have hpo : ∀ a b e, X.po a b → X.po b e → X.po a e := fun _ _ _ => hx.upTo.po_trans
    obtain ⟨ins, u0, w0, u, w', h4⟩ := bar_at hd hB hrun hx.upTo hbe (.inr ⟨rfl, by norm_num⟩)
    obtain ⟨i', j, rr, h, hr, hev⟩ := hx.upTo.own_at hbe
    obtain ⟨-, rfl⟩ := Prod.mk.inj h
    obtain ⟨-, hw2, hw3⟩ := env_words (d := d) t
    obtain rfl := Option.some.inj (hr.symm.trans h4)
    have hup : u.phase = n := by
      rcases j with _ | j <;> simp [barRec, hw2] at hev; exact hev.1
    obtain ⟨at0, hat⟩ := hx.own_of h4 (k := 2) (j := 0) rfl
    rw [hw2, hw3] at hat
    obtain ⟨e1, he1⟩ := hcov (.init R) (by simp [Prog.evAt])
    have hi1 : X.ev e1 = .init R ((launch B allocs).init d R) := by
      have := hn e1; rw [he1] at this; simp only [Prog.evAt, Option.some.injEq] at this
      cases h : X.ev e1 <;> rw [h] at this <;> simp [Event.mapE] at this
      obtain ⟨rfl, rfl⟩ := this; rfl
    have hbw : X.WaitsOn R (X.rv at0).phase t b :=
      ⟨(t, 3), 3, w, by rw [show X.rv at0 = u by simp [Exec.rv, hat, Op.rv?, Exec.acc?], hup]; exact hbe⟩
    exact BarWord.answer hh hpo hperf hHadm (bar_word hd hB hrun hx) (w1 := e1) ⟨_, _, hi1⟩
      (by simp [Exec.In, Exec.fp, hi1]) hb ⟨_, _, _, hat⟩ hbw ⟨t, _, _, _, _, _, _, hat, hbe, .inr ⟨rfl, by norm_num⟩⟩
      fun t' _ => let ⟨a', ha'⟩ := (hrec t').2; ⟨a', arrives_of hd hB hrun hx ha', rfl, hall t' a' ha'⟩
  have hthr : ∀ {l t a}, Arrival X l t a → X.IsThread a := fun ⟨i, k, s, up, u, h⟩ => ⟨_, _, _, _, h⟩
  by_cases hbW : ∃ t : Th B allocs, X.In b (W t)
  · obtain ⟨t, hbl⟩ := hbW
    refine keyW b (W t) hb hbl ⟨t, rfl⟩ fun t' a ha => ?_
    by_contra hna
    obtain ⟨b', hb', hb'a⟩ := hDt a (hthr ha) hna
    exact absurd (block_before hd hB hrun hx ha hb'.2.1 hb'a).1 (by simp)
  have hwarp : ¬∃ (b' : E) (t : Th B allocs), X.WaitsAt D b' ∧ X.In b' (W t) := fun ⟨b', t, hb', hl⟩ => by
    have := hmin b' hb'
    simp only [hbW, show ∃ t : Th B allocs, X.In b' (W t) from ⟨t, hl⟩, ↓reduceIte] at this
    split_ifs at this <;> omega
  by_cases hbR : X.In b R
  · refine keyR b hb hbR fun t' a ha => ?_
    by_contra hna
    obtain ⟨b', hb', hb'a⟩ := hDt a (hthr ha) hna
    exact hwarp ⟨b', t', hb', (block_before hd hB hrun hx ha hb'.2.1 hb'a).2⟩
  have hbarw : ¬∃ b', X.WaitsAt D b' ∧ X.In b' R := fun ⟨b', hb', hl⟩ => by
    have := hmin b' hb'
    simp only [hbW, hbR, hl, ↓reduceIte] at this
    split_ifs at this <;> omega
  -- a reader waits on `flag`
  obtain ⟨t, n, s, w, h | h⟩ | ⟨t, w, ht, hbe⟩ := block_shape hd hB hrun hx hb.2.1
  · exact absurd ⟨t, by simp [Exec.In, Exec.fp, h, Ev.fp]⟩ hbW
  · exact absurd (by simp [Exec.In, Exec.fp, h, Ev.fp]) hbR
  -- thread 0's init and arrive, done
  have hB0 : 0 < B := by have := t.2.isLt; simp [KLaunch.nthreads, KLaunch.line] at this; omega
  obtain ⟨t0, ht0⟩ : ∃ t0 : Th B allocs, (t0.2 : Nat) = 0 :=
    ⟨(⟨0, by simp [KLaunch.nctas, KLaunch.line]⟩, ⟨0, by simpa [KLaunch.nthreads, KLaunch.line] using hB0⟩), rfl⟩
  -- thread 0 waits at neither word, nor on `flag`: it exited
  obtain ⟨s0, g0, hex0⟩ := hD t0
  have hxs0 := hex0 fun e he => by
    by_contra hne
    obtain ⟨b', hb', hb't⟩ := hwt t0 e he hne
    obtain ⟨t2, n2, s2, w2, h | h⟩ | ⟨t2, w2, ht2, h⟩ := block_shape hd hB hrun hx hb'.2.1
    · exact hwarp ⟨b', t2, hb', by simp [Exec.In, Exec.fp, h, Ev.fp]⟩
    · exact hbarw ⟨b', hb', by simp [Exec.In, Exec.fp, h, Ev.fp]⟩
    · obtain rfl : t2 = t0 := by simpa [Exec.thOf, h] using hb't
      exact ht2 ht0
  obtain ⟨hle, hann⟩ := ((th_annot hd hB t0).run g0).1
  rw [th_exited hd hB t0 hle hxs0] at hann
  simp only [ann, ht0] at hann
  obtain ⟨-, ⟨-, i, u0, w0, u, w', va, hrs⟩ | ⟨h, -⟩⟩ := hann
  swap; · exact absurd rfl h
  have p2 : ownAt runs t0 2 0 0 = some (.acc ⟨f8, .fresh c1⟩) := by simp [ownAt, hrs, pre, ini]
  have p6 : ownAt runs t0 6 0 0 =
      some (.acc ⟨f8, .rmw (.strong (.relaxed, .release) .cta) (.mb 1 0) (some .ret) va⟩) := by
    simp [ownAt, hrs, pre, barRec, stS, arr]
  obtain ⟨i0, hi0⟩ := hx.own_event p2
  obtain ⟨am, ham⟩ := hx.own_event p6
  have hdone : ∀ {a : E} {i : Nat} {x : Ev Loc}, X.ev a = .own t0 (t0, i) 0 x → X.blocks a = false → D a := by
    intro a i x ha hna
    by_contra hnd
    obtain ⟨b', hb', hb'a⟩ := hDt a ⟨_, _, _, _, ha⟩ hnd
    rcases block_before0 hd hB hrun hx ht0 ha hna hb'.2.1 hb'a with hw | hr
    · exact hwarp ⟨b', t0, hb', hw⟩
    · exact hbarw ⟨b', hb', hr⟩
  let xi : {e // D e} := ⟨i0, hdone hi0 (by simp [Exec.blocks, hi0, Op.blocks, Exec.acc?])⟩
  let xm : {e // D e} := ⟨am, hdone ham (by simp [Exec.blocks, ham, Op.blocks, Exec.acc?])⟩
  have hHi : H.ev xi = .own t0 (t0, 2) 0 (.acc ⟨f8, .fresh c1⟩) := hperf.own (x := xi) hi0
  have hHm : H.ev xm = .own t0 (t0, 6) 0
      (.acc ⟨f8, .rmw (.strong (.relaxed, .release) .cta) (.mb 1 0) (some .ret) va⟩) := hperf.own (x := xm) ham
  have hroH : H.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2 := hperf.2.1.trans hro
  have hcH : H.Cause xi xm := cause_of_po hroH hHi hHm (.inl (by norm_num))
  have hIm : ∀ l, H.In xm l ↔ l ∈ f8 := fun l => by simp [Exec.In, Exec.fp, hHm, Ev.fp]
  have hmW : H.Writes xm := by simp [Exec.Writes, Exec.acc?, hHm, Op.writes]
  have hmI : ¬H.IsInit xm := not_init_own hHm
  -- `flag`'s non-initial writes in the hang's execution: the init and the arrive
  have hf8w : ∀ y : {e // D e}, H.Writes y → ¬H.IsInit y → ∀ l, H.In y l → l ∈ f8 → y = xi ∨ y = xm := by
    intro y hy hyi l hyl hl8
    obtain ⟨t', ht', h | ⟨v', h⟩⟩ := f8_write hd hB hrun hx ((hperf.Writes y).1 hy) (fun h => hyi ((hperf.IsInit y).2 h))
      ((hperf.In y l).1 hyl) hl8 <;> rw [KLaunch.line_th_eq (ht'.trans ht0.symm)] at h
    · exact .inl (Subtype.ext ((ev_shape hd hB hrun).acc_unique hx.upTo h hi0))
    · exact .inr (Subtype.ext ((ev_shape hd hB hrun).acc_unique hx.upTo h ham))
  -- the arrive is coherence-after every other write of `flag`
  have hco : ∀ w', H.Writes w' → H.Overlap w' xm → w' ≠ xm → H.co w' xm :=
    LemLast.co_last hHadm hmW hmI fun w' hw' ⟨l, hl', hl⟩ hi' hne => by
      rcases hf8w w' hw' hi' l hl' ((hIm l).1 hl) with rfl | rfl
      · exact hcH
      · exact absurd rfl hne
  -- the arrive read the init's fresh object
  have hrvm : H.rv xm = H.wv xi := LemLast.rv_last hHadm (by simp [Exec.Reads, Exec.acc?, hHm, Op.reads])
    hmI (not_nc_acc hHm) (by simp [Exec.Writes, Exec.acc?, hHi, Op.writes]) (by simp [Exec.fp, hHi, hHm, Ev.fp])
    (not_init_own hHi) (fun h => by rw [h] at hHi; rw [hHi] at hHm; simp at hHm) hcH
    (fun w' hw' ⟨l, hl', hl⟩ hi' hne hne' => by
      rcases hf8w w' hw' hi' l hl' ((hIm l).1 hl) with rfl | rfl
      · exact absurd rfl hne
      · exact absurd rfl hne')
    (Or.inl ⟨by simp [Exec.wv, hHi, Exec.acc?, Val.obj], by simp [Exec.fp, hHm, Ev.fp, f8]⟩)
  have hva : va = .mbar (MbState.fresh c1.1) := by simpa [Exec.rv, Exec.wv, hHm, hHi, Op.rv?, Exec.acc?] using hrvm
  have hstep : (Upd.mb 1 0).eval (.mbar (MbState.fresh c1.1)) = some (.mbar ⟨1, 1, 1, 0⟩) := by decide
  have hwm : H.wv xm = .mbar ⟨1, 1, 1, 0⟩ := by simp only [Exec.wv, hHm, hva, hstep, Option.getD_some, Exec.acc?, Op.mapR]
  -- the reader's wait returns the arrive's state, which completed phase 0
  have hbl : ∀ l, X.In b l ↔ l ∈ f8 := fun l => by simp [Exec.In, Exec.fp, hbe, Ev.fp]
  have hmax : ∀ l, l ∈ f8 → ∀ w', H.Writes w' → H.In w' l → ¬H.co xm w' := by
    intro l hl w' hw' hwl hcw
    by_cases hne : w' = xm
    · rw [hne] at hcw; exact hHadm.wf.co_irrefl _ hcw
    · exact hHadm.wf.co_irrefl _ (hHadm.wf.co_trans _ _ _ hcw (hco w' hw' ⟨l, hwl, (hIm l).2 hl⟩ hne)
        ⟨l, (hIm l).2 hl, (hIm l).2 hl⟩)
  have hl0 : (Loc.byte "flag" (some (0, none)) 0) ∈ f8 := by simp [f8]
  refine ⟨.mbar ⟨1, 1, 1, 0⟩, rfl, ⟨xm, _, (hbl _).2 hl0, hmW, (hIm _).2 hl0, hmax _ hl0⟩,
    fun w1 l1 hbl1 hw1 hwl1 hwmax => ?_, by simp [Exec.grant?, Option.elim, Exec.acc?, hbe, Op.withVal, Op.answers, Cond.eval]⟩
  have hl8 := (hbl l1).1 hbl1
  obtain rfl : w1 = xm := by
    by_contra hne
    exact hwmax xm hmW ((hIm l1).2 hl8) (hco w1 hw1 ⟨l1, hwl1, (hIm l1).2 hl8⟩ hne)
  exact hwm

end Exec

section Thm

variable (hℓ : (launch B allocs).Admits d)
include hℓ

/-- **Every fair run ends**, for every launch of a one-dimensional block of one CTA, 1 to 1,024 threads, that the
contract admits: no thread's run from its start has more than 27 steps (`Annot.bound`), and the program does not hang
(`Prog.Hangs`, `hang_free`): under fairness (D-FAIR) a run that never ends reaches a hang. -/
theorem ends :
    (∀ (th : Th B allocs) {rs : List (StepOut Loc)} {s : TState Reg},
      Run ((launch B allocs).env d th.1 th.2) ((launch B allocs).env d th.1 th.2).start rs s → rs.length ≤ 25) ∧
    ¬((launch B allocs).prog d).Hangs := by
  have hB := (KLaunch.line_shape hℓ).2.2.2
  refine ⟨fun th rs s g => ?_, fun ⟨runs, hsched, E, X, D, _, hx, hh, hth⟩ =>
    let hR := (Prog.Runs.of_post hsched hth).1
    hang_free hd hB hR hx (fun th => let ⟨s, g, h⟩ := hth th; ⟨s, g, fun hall =>
      hx.exited ((KDecoded.is_of decoded hd).noCancel (by simp [body])) hR (h hall)⟩) hh.whole⟩
  have := (th_annot hd hB th).bound g
  simp only [μ, Env.start, Bool.false_eq_true, ite_false] at this
  omega

/-- **Safe** (`Prog.Safe`), for every launch the contract admits: nothing is stuck (`defined`); every thread's run is at
most 25 steps long and no admitted execution of runs stopped anywhere is faulty (`ends`, `no_fault`); and the program
does not hang (`ends`). -/
theorem safe : ((launch B allocs).prog d).Safe :=
  ⟨defined hd hℓ,
    ⟨25, fun _ ⟨hrun, _⟩ _ _ hx hadm => ⟨fun th => let ⟨_, g⟩ := hrun th; (ends hd hℓ).1 th g,
      fun h => no_fault hd hℓ hrun hx hadm (.inl h),
      fun _ => no_fault hd hℓ hrun hx hadm⟩⟩,
    (ends hd hℓ).2⟩

end Thm

end Launch

end Lachesis.MbHandoff
