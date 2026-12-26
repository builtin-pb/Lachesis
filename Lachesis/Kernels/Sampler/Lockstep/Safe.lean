import Kernels.Sampler.Lockstep.Quiet
import Kernels.Sampler.Lockstep.Static
import Kernels.Sampler.Lockstep.Stall

/-! # One winning run is every run

A launch each of whose CTAs wins on the machine is safe, and every complete execution of it ends as the machine does
(`safe`, `finishes`). The effects the model lets a thread issue past a failure (D-UB) are followed too: no thread passes a failed
barrier, so in each phase they are among those the machine asks about (`May`), and none comes before the failure. -/
namespace Lachesis.Lockstep
open Front Exec Phased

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

/-- A path of issued records from the start has a track. Every operand has been assigned on that path. -/
theorem track {T : Table d} (W : Written T) (t : Thread ℓ)
    (run : Prog.Later ((ℓ.prog d).env t) ((ℓ.prog d).env t).start (rs t)) :
    Nonempty (Track ((ℓ.prog d).env t) (rs t)) := by
  let env := (ℓ.prog d).env t
  have go : ∀ {xs s}, W.Good s → Prog.Later env s xs →
      ∃ f : Nat → TState Reg, f 0 = s ∧ ∀ ⦃i r⦄, xs[i]? = some r → Issue env (f i) r (f (i + 1)) := by
    intro xs
    induction xs with
    | nil => exact fun {s} _ _ => ⟨fun _ => s, rfl, nofun⟩
    | cons r xs ih =>
      rintro s good ⟨z, u, step, rest⟩
      obtain ⟨issue, gu⟩ := good.issue (env := env) rfl step
      obtain ⟨f, rfl, hf⟩ := ih gu ⟨z, rest⟩
      refine ⟨fun | 0 => s | i + 1 => f i, rfl, ?_⟩
      rintro (_ | i) y hy
      · cases hy; exact issue
      · exact hf hy
  obtain ⟨f, h, st⟩ := go (Written.Good.first (ℓ := ℓ) (c := t.1) W t.2) run
  exact ⟨⟨f, h, st⟩⟩

include plain whole pos win in
/-- **A launch each of whose CTAs wins is safe.** -/
theorem safe {T : Table d} (W : Written T) : (ℓ.prog d).Safe := by
  refine ⟨⟨N, fun runs hr E G hx ha => ?_⟩, fun h => ?_⟩
  · let x := fun t => Classical.choice (track (rs := runs) W t (hr.1 t))
    let v := issuedView hr.2.1 hr.1 hx ha x
    obtain ⟨h1, h2, h3⟩ := (v.known plain (fun _ => rfl) fun c => ended plain whole pos win v c).right plain
    refine ⟨fun t => ?_, h1, fun _ => ?_⟩
    · obtain ⟨⟨C, cnt, base, n, -, le, -⟩, -⟩ := ended plain whole pos win v t.1
      exact (le t.2).1.trans (le t.2).2
    · rintro (h | h | h)
      exacts [h1 h, h2 h, h3 h]
  · obtain ⟨S⟩ := Stall.of_hangs h
    obtain ⟨t, wait⟩ := S.exists_wait
    exact stall_live S plain whole (win t.1) (View.begin_ _ t.1) (fun _ => Nat.zero_le _) t.2 wait

include plain in
/-- No plain kernel's thread cancels a launch. -/
theorem no_cancel (x : ∀ t, Flow.Tape ((ℓ.prog d).env t) (rs t)) (t : Thread ℓ) (i c) : ¬(ℓ.prog d).Cancels rs t i c := by
  rintro ⟨r, j, h, -⟩
  obtain ⟨r', hr, hx⟩ := Option.bind_eq_some_iff.mp h
  cases shape (c := t.1) (t := t.2) plain ((x t).step hr) with
  | data hd => simp at hx; cases hd _ (List.mem_of_getElem? hx)
  | _ => rcases j with _ | _ | j <;> simp [StepOut.fail, meetRec, barRec] at hx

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
#print axioms Lachesis.Lockstep.safe
#print axioms Lachesis.Lockstep.finishes
