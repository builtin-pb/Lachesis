import Proofs.Snapshot.Sampling.Lockstep.Quiet
import Proofs.Snapshot.Sampling.Lockstep.Stall

/-! # One winning run is every run

A launch each of whose CTAs wins on the machine is safe, and every complete execution of it ends as the machine does
(`safe`, `finishes`). The effects the model lets a thread issue past a failure (D-UB) are followed too: no thread passes a failed
barrier, so in each phase they are among those the machine asks about (`May`), and none comes before the failure. -/
namespace Lachesis.Lockstep
open Front Project Exec Phased

variable {ℓ : KLaunch} {d : KDecoded} {rs : Thread ℓ → List (StepOut Loc)} {E : Type}
  {R : Thread ℓ → TState Reg → Prop} {G : Exec (ids (Thread ℓ) Nat Nat Loc) E}

/-- **An admitted execution of issued records is a view of all of them.** -/
noncomputable def issuedView (hm : (ℓ.prog d).Met rs) (hl : ∀ t, Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (rs t))
    (hx : (ℓ.prog d).Executes rs G) (ha : G.Admitted) (x : ∀ t, Track ((ℓ.prog d).env t) (rs t)) : View ℓ d :=
  have h := Index.full hx
  have all : ∀ {t i k j y}, ownAt rs t i k j = some y → ∃ e, h.choose e = .own t i k j :=
    fun h' => h.choose_spec.2 _ (by simp [Prog.evAt, h'])
  ⟨rs, E, G, h.choose, h.choose_spec.1, ha, hm, hl, Warp.covered hx, x, fun t => (rs t).length, fun _ => le_rfl,
    fun _ h => all h, fun t h => absurd h (lt_irrefl _), .inl all⟩

/-- An admitted execution of runs is a view. -/
noncomputable def fullView (hr : (ℓ.prog d).Runs rs) (hx : (ℓ.prog d).Executes rs G) (ha : G.Admitted)
    (x : ∀ t, Flow.Tape ((ℓ.prog d).env t) (rs t)) : View ℓ d := issuedView hr.2.1 hr.later hx ha fun t => (x t).track

/-- Runs that end in given states have such tapes. -/
theorem tapes (hr : ∀ t, ∃ s, Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (rs t) s ∧ R t s) :
    ∃ x : ∀ t, Flow.Tape ((ℓ.prog d).env t) (rs t), ∀ t, R t ((x t).st (rs t).length) := by
  choose z hz hR using hr
  choose x hx using fun t => Flow.of_run (hz t)
  exact ⟨x, fun t => by rw [hx]; exact hR t⟩

variable (plain : Plain d) (whole : ℓ.nthreads % 32 = 0) (pos : 0 < ℓ.nthreads)
  {Q : Fin ℓ.nctas → Cfg ℓ.nthreads → Prop} {N : Nat} (win : ∀ c, Wins d c (Q c) N (first d c))

include plain whole pos win in
theorem ended (v : View ℓ d) (c : Fin ℓ.nctas) : v.Ended c (Q c) N :=
  View.follow plain whole (win c) (View.begin_ v c) (fun _ h => absurd h (Nat.not_lt_zero _)) pos (fun _ => by omega)

include plain whole pos win in
/-- **No thread of a launch each of whose CTAs wins fails**, whatever threads issue past failures. -/
theorem defined : ¬(ℓ.prog d).Undefined := by
  rintro ⟨pre, ⟨t, s, run, stuck⟩, issued, hb, hm, -, E, G, hx, ha⟩
  have : ∀ u, ∃ x : Track ((ℓ.prog d).env u) (issued u), (pre u).length ≤ (issued u).length ∧
      (u = t → Prog.NoStep ((ℓ.prog d).env u) (x.st (pre u).length)) := by
    intro u
    obtain ⟨s', tail, run', eq, how⟩ := hb u
    rw [eq]
    refine (?_ : ∃ x : Track ((ℓ.prog d).env u) (pre u ++ tail), _).imp fun x h => ⟨by simp, h⟩
    rcases how with rfl | ⟨no, later⟩
    · by_cases hu : u = t
      · subst hu
        obtain ⟨x, h⟩ := track run (tail := []) ⟨s, rfl⟩
        exact ⟨x, fun _ => h ▸ stuck⟩
      · obtain ⟨x, -⟩ := track run' (tail := []) ⟨s', rfl⟩
        exact ⟨x, fun h => absurd h hu⟩
    · obtain ⟨x, h⟩ := track run' later
      exact ⟨x, fun _ => h ▸ no⟩
  choose x le at_ using this
  let v := issuedView hm (fun u => let ⟨_, _, h1, h2, h3⟩ := hb u; Prog.issued_later h1 h2 h3) hx ha x
  obtain ⟨⟨C, cnt, base, n, A, far, -⟩, going⟩ := ended plain whole pos win v t.1
  rcases (le t).lt_or_eq with lt | eq
  · obtain ⟨r, -, h, -⟩ := (A.good t.2 _ (lt.trans_le (far t.2).1) lt).step
    exact (at_ t rfl).2 _ _ h
  · have no := at_ t rfl
    rw [eq] at no
    rcases going t.2 with h | ⟨r, z, h⟩
    exacts [no.1 h, no.2 _ _ h]

include plain whole pos win in
/-- **A launch each of whose CTAs wins is safe.** -/
theorem safe : (ℓ.prog d).Safe := by
  refine ⟨defined plain whole pos win, ⟨N, fun runs hr E G hx ha => ?_⟩, fun h => ?_⟩
  · obtain ⟨x, -⟩ := tapes (R := fun _ _ => True) fun t => (hr.1 t).imp fun _ h => ⟨h, trivial⟩
    let v := fullView hr hx ha x
    obtain ⟨h1, h2, h3⟩ := (v.known plain (fun _ => rfl) fun c => ended plain whole pos win v c).right plain
    refine ⟨fun t => ?_, h1, fun _ => ?_⟩
    · obtain ⟨⟨C, cnt, base, n, -, le, -⟩, -⟩ := ended plain whole pos win v t.1
      exact (le t.2).1.trans (le t.2).2
    · rintro (h | h | h)
      exacts [h1 h, h2 h, h3 h]
  · obtain ⟨S⟩ := Project.Stall.of_hangs h
    obtain ⟨t, wait⟩ := S.exists_wait
    exact stall_live S plain whole (win t.1) (View.begin_ _ t.1) (fun _ => Nat.zero_le _) t.2 wait

include plain in
/-- No plain kernel's thread cancels a launch. -/
theorem no_cancel (x : ∀ t, Flow.Tape ((ℓ.prog d).env t) (rs t)) (t : Thread ℓ) (i c) : ¬(ℓ.prog d).Cancels rs t i c := by
  rintro ⟨r, j, h, -⟩
  obtain ⟨r', hr, hx⟩ := Option.bind_eq_some_iff.mp h
  cases shape (c := t.1) (t := t.2) plain ((x t).step hr) with
  | data hd => simp at hx; cases hd _ (List.mem_of_getElem? hx)
  | _ => rcases j with _ | _ | j <;> simp [meetRec, barRec] at hx

include plain whole pos win in
/-- **Every complete execution ends as the machine does**: each CTA in a configuration with `Q`, whose record of the
accesses made is the execution's. -/
theorem finishes (hr : (ℓ.prog d).Runs rs) (complete : (ℓ.prog d).Complete rs) (hx : (ℓ.prog d).Executes rs G) (ha : G.Admitted) :
    ∃ x, (fullView hr hx ha x).Known ∧ ∀ c, ∃ C, Q c C ∧ ∀ u fp k, C.seen u fp k ↔ ∃ i, (fullView hr hx ha x).Has c u i fp k := by
  obtain ⟨x0, -⟩ := tapes (R := fun _ _ => True) fun t => (hr.1 t).imp fun _ h => ⟨h, trivial⟩
  obtain ⟨x, ex⟩ := tapes (R := fun t s => Exited ((ℓ.prog d).env t) s) fun t => by
    obtain ⟨s, h, h' | ⟨t', i, h'⟩⟩ := complete t
    · exact ⟨s, h, h'⟩
    · exact (no_cancel plain x0 t' i _ h').elim
  let v := fullView hr hx ha x
  refine ⟨x, v.known plain (fun _ => rfl) fun c => ended plain whole pos win v c, fun c => ?_⟩
  obtain ⟨⟨C, cnt, base, n, A, -, fin⟩, -⟩ := ended plain whole pos win v c
  obtain ⟨q, eq, -⟩ := fin fun u => ex (c, u)
  refine ⟨C, q, fun u fp k => ⟨fun h => ?_, fun ⟨i, h⟩ => ?_⟩⟩
  · obtain ⟨i, -, -, h⟩ := (A.seen u fp k).2 h (eq u).le
    exact ⟨i, h⟩
  · obtain ⟨r, hr', -⟩ := id h
    have lt : i < v.front (c, u) := (List.getElem?_eq_some_iff.mp hr').1
    exact (A.seen u fp k).1 i (Nat.zero_le _) (by rw [eq u]; exact lt) lt h

end Lachesis.Lockstep
