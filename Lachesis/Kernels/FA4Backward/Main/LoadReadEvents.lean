import Proofs.Kit.Copy

/-! # Copy events in a joined program

`Proofs.Kit.Copy` specializes the two event lemmas to the default host.
Here the names include a launch. The derivation through `Prog.unit_ev`
and `Prog.unit_name` is otherwise the one from that file.
-/

namespace Lachesis.Backward.Main.Load

set_option maxHeartbeats 900000

variable {Th Cta Clu L R : Type} [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L]
  [Inhabited Cta] [Inhabited Clu] [Inhabited L] {host : HostProgram Clu L}
  {P : Prog Th Cta Clu L R host} {runs : Th → List (StepOut L)} {E : Type}
  {G : Exec (ids Th Cta Clu L host) E}

theorem unit_events (hx : P.Executes runs G) {t : Th} {n : Nat} {x : Ev L}
    {u : List (Access L Nat .unit)} (hr : (runs t)[n]? = some ⟨[[x]], [u]⟩) :
    ∃ (j : E) (ix : Nat → E), G.ev j = .own t (t, n) 0 x ∧ (∀ e y, G.ev e = .own t (t, n) 0 y → e = j) ∧
      (∀ m b, u[m]? = some b → G.ev (ix m) = .unit j ⟨b.fp, b.op.mapR ix⟩) ∧
      ∀ e b, G.ev e = .unit j b → ∃ m < u.length, e = ix m := by
  classical
  obtain ⟨name, hinj, hcov, hn, -⟩ := hx
  have hown : ownAt runs t n 0 0 = some x := by simp [ownAt, hr]
  obtain ⟨j, hj⟩ := hcov (.own t n 0 0) (by simp [Prog.evAt, hown])
  let ix : Nat → E := fun m => if h : ∃ e, name e = .unit t n 0 m then h.choose else j
  have hix : ∀ m e, name e = .unit t n 0 m → ix m = e := fun m e he => by
    have h : ∃ e, name e = .unit t n 0 m := ⟨e, he⟩
    simp only [ix, h, ↓reduceDIte]
    exact hinj (h.choose_spec.trans he.symm)
  refine ⟨j, ix, Prog.ev_own hn hj hown, fun e y he => ?_, fun m b hb => ?_, fun e b he => ?_⟩
  · obtain ⟨n', jj, hnn, hnm, hjj⟩ := Prog.own_name hn he
    obtain rfl : n' = n := (Prod.mk.inj hnn).2.symm
    obtain rfl : jj = 0 := by
      simp only [ownAt, hr, Option.bind_some, List.getElem?_cons_zero] at hjj
      rcases jj with _ | jj
      · rfl
      · simp at hjj
    exact hinj (hnm.trans hj.symm)
  · obtain ⟨e, he⟩ := hcov (.unit t n 0 m) (by simp [Prog.evAt, hr, hb])
    obtain ⟨i, b', hev, hi, hb'⟩ := Prog.unit_ev hn he hr (b0 := b) (by simp [hb])
    rw [hix m e he, hev, hinj (hi.trans hj.symm)]
    obtain ⟨fp, op⟩ := b'
    obtain ⟨fp0, op0⟩ := b
    cases op0 <;> cases op <;> simp [Op.mapR] at hb' ⊢ <;> simp [hb'.1, hb'.2]
    exact (hix _ _ hb'.2).symm
  · obtain ⟨t', n', u', jj, r, b', hnm, hr', hb', hi', -⟩ := Prog.unit_name hn he
    rw [hj] at hi'
    simp only [Name.own.injEq] at hi'
    obtain ⟨rfl, rfl, -, rfl⟩ := hi'
    rw [hr] at hr'
    obtain rfl := Option.some.inj hr'
    simp only [List.getElem?_cons_zero, Option.bind_some] at hb'
    exact ⟨jj, (List.getElem?_eq_some_iff.1 hb').1, (hix jj e hnm).symm⟩

/-- **A copy's events** on an mbarrier, a bulk copy's or a tile load's: where a thread's record `n` is `tileRec`'s, an
execution of the runs has its issue, the record's one event at stage 0, and its unit's read, copy (of what the read
read), complete-tx and, where some destination byte has no source, the zeros' write, each issued by the issue and the
unit's only events (`unit_events`); with no such byte (`lf = []`, a bulk copy) the last is void. -/
theorem tile_events (hx : P.Executes runs G) {t : Th} {n k : Nat} {ls ld lm lf : List L} {v w : Val}
    (hr : (runs t)[n]? = some (tileRec ls ld lm lf k v w)) :
    ∃ j rd cp sg z, G.ev j = .own t (t, n) 0 (.issue .bulkMb) ∧ G.ev rd = .unit j ⟨ls, .read .weak (.feed .src) v⟩ ∧
      G.ev cp = .unit j ⟨ld, .copy rd⟩ ∧ G.ev sg = .unit j (.signal lm (.mb 0 (-k)) w) ∧
      (lf ≠ [] → G.ev z = .unit j ⟨lf, .write .weak 0⟩) ∧ (∀ e x, G.ev e = .own t (t, n) 0 x → e = j) ∧
      ∀ e b, G.ev e = .unit j b → e = rd ∨ e = cp ∨ e = sg ∨ (lf ≠ [] ∧ e = z) := by
  obtain ⟨j, ix, hj, h1, hev, hu⟩ := unit_events hx hr
  refine ⟨j, ix 0, ix 1, ix 2, ix 3, hj, hev 0 _ rfl, hev 1 _ rfl, hev 2 _ rfl,
    fun hlf => hev 3 ⟨lf, .write .weak 0⟩ (by simp [hlf]), h1, fun e b he => ?_⟩
  obtain ⟨m, hm, rfl⟩ := hu e b he
  rcases m with _ | _ | _ | _ | m
  · exact .inl rfl
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  · exact .inr (.inr (.inr ⟨fun h => by simp [h] at hm, rfl⟩))
  · split at hm <;> simp at hm <;> omega


end Lachesis.Backward.Main.Load
#print axioms Lachesis.Backward.Main.Load.tile_events
