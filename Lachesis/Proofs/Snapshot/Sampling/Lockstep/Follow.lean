import Proofs.Snapshot.Sampling.Lockstep.Cross

/-! # A CTA that wins is followed to its end -/
namespace Lachesis.Lockstep.View
open Front Project Exec Phased

variable {ℓ : KLaunch} {d : KDecoded} {v : View ℓ d} (plain : Plain d) (whole : ℓ.nthreads % 32 = 0) {c : Fin ℓ.nctas}
  {C : Cfg ℓ.nthreads} {cnt base : Fin ℓ.nthreads → Nat} {n p N : Nat} {Q : Cfg ℓ.nthreads → Prop}

theorem begin_ (v : View ℓ d) (c : Fin ℓ.nctas) : v.Along c (first d c) (fun _ => 0) (fun _ => 0) 0 where
  le _ := le_rfl
  here u _ := (v.run (c, u)).start
  clear _ := rfl
  level _ _ _ := rfl
  good _ _ h := absurd h (Nat.not_lt_zero _)
  counted _ _ _ _ _ _ h := absurd h (Nat.not_lt_zero _)
  log _ _ _ := ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun h => h.elim⟩
  seen _ _ _ := ⟨fun _ _ h => absurd h (Nat.not_lt_zero _), fun h => h.elim⟩
  peace _ _ _ _ _ _ _ _ h := absurd h (Nat.not_lt_zero _)
  round _ w := ⟨Nat.zero_le _, (v.run (c, w)).start, rnd_zero _, fun _ _ => Nat.zero_le _⟩
  flat _ w i _ h _ := by obtain rfl : i = 0 := by omega
                         exact rnd_zero _
  full _ _ _ _ _ _ h := absurd h (Nat.not_lt_zero _)
  older _ _ _ _ _ _ h := absurd h (Nat.not_lt_zero _)
  mem _ l := by
    obtain ⟨e, he⟩ := v.index.part.initial l
    have hw : v.G.wv e = ℓ.init d l := by simp [Exec.wv, he, KLaunch.prog]
    refine ⟨e, 0, ⟨by simp [Exec.Writes, he], by simp [Exec.In, Exec.fp, he], .inl ⟨_, _, he⟩⟩, by simp [Exec.fp, he],
      by rw [hw]; rfl, ?_⟩
    rintro w' ⟨-, hl, hi | ⟨_, _, _, _, _, -, h⟩⟩ hco
    · obtain ⟨l', x, h'⟩ := hi
      obtain rfl : l = l' := by simpa [Exec.In, Exec.fp, h'] using hl
      obtain rfl := v.index.part.events.init_unique he h'
      exact v.admitted.wf.co_irrefl _ hco
    · exact absurd h (Nat.not_lt_zero _)

/-- The CTA's threads at the end of what the view holds: `Q` holds where all of them exit. -/
structure Ended (v : View ℓ d) (c : Fin ℓ.nctas) (Q : Cfg ℓ.nthreads → Prop) (N : Nat) : Prop where
  known : ∃ C cnt base n, v.Along c C cnt base n ∧ (∀ u : Fin ℓ.nthreads, v.front (c, u) ≤ cnt u ∧ cnt u ≤ N) ∧
    ((∀ u : Fin ℓ.nthreads, Exited (ℓ.env d c u) (v.st (c, u) (v.front (c, u)))) → Q C ∧ (∀ u : Fin ℓ.nthreads, cnt u = v.front (c, u)) ∧
      ∀ u : Fin ℓ.nthreads, Exited (ℓ.env d c u) (C.st u))
  /-- no thread stops where the machine has no step for it -/
  going : ∀ u : Fin ℓ.nthreads, Exited (ℓ.env d c u) (v.st (c, u) (v.front (c, u))) ∨
    ∃ r z, Valid (ℓ.env d c u) (v.st (c, u) (v.front (c, u))) r z

theorem not_exited {t : Nat} {s z : TState Reg} {r : StepOut Loc} (h : Valid (ℓ.env d c t) s r z) : ¬Exited (ℓ.env d c t) s := by
  intro he; unfold Valid at h; rw [he] at h; exact h

/-- A thread at its exit has no further record. -/
theorem Along.finished (A : v.Along c C cnt base n) {u : Fin ℓ.nthreads} (h : Exited (ℓ.env d c u) (C.st u)) :
    v.front (c, u) ≤ cnt u := by
  by_contra! lt
  have hr := List.getElem?_eq_getElem (l := v.rs (c, u)) (lt.trans_le (v.inside _))
  have := (v.run (c, u)).step hr
  rw [show (v.run (c, u)).st (cnt u) = C.st u from A.here u lt.le] at this
  rcases this with hv | ⟨no, -⟩
  exacts [not_exited hv h, no.1 h]

include plain whole in
theorem follow (W : Wins d c Q N C) (A : v.Along c C cnt base n)
    (alone : ∀ u : Fin ℓ.nthreads, v.front (c, u) < cnt u → ∃ r z, Valid (ℓ.env d c u) (v.st (c, u) (v.front (c, u))) r z)
    (pos : 0 < ℓ.nthreads) {M : Nat} (hM : ∀ u, cnt u + N ≤ M) : v.Ended c Q M := by
  induction W generalizing cnt base n with
  | @done N C ex q =>
    refine ⟨⟨C, cnt, base, n, A, fun u => ⟨A.finished (ex u), by have := hM u; omega⟩, fun h => ⟨q, fun u => ?_, ex⟩⟩, fun u => ?_⟩
    · by_contra ne
      obtain ⟨r, z, hv⟩ := alone u (by have := A.finished (ex u); omega)
      exact not_exited hv (h u)
    · rcases (A.finished (ex u)).lt_or_eq with lt | eq
      · exact .inr (alone u lt)
      · left; rw [eq, A.here u eq.ge]; exact ex u
  | @tick N C p can win ih =>
    have more {cnt'} (h : cnt' = next C p cnt) : ∀ u : Fin ℓ.nthreads, v.front (c, u) < cnt' u →
        ∃ r z, Valid (ℓ.env d c u) (v.st (c, u) (v.front (c, u))) r z := by
      subst h
      intro u lt
      unfold next at lt
      split at lt
      · rename_i hu
        rcases Nat.lt_or_ge (v.front (c, u)) (cnt u) with h | h
        · exact alone u h
        · obtain ⟨r, z, hv, -⟩ := can.step u hu
          have eq : cnt u = v.front (c, u) := by omega
          exact ⟨r, z, by rw [← eq, A.here u eq.le]; exact hv⟩
      · exact alone u lt
    have bound : ∀ u, next C p cnt u + N ≤ M := fun u => by
      have := hM u; unfold next; split <;> omega
    by_cases hb : BarAt d p
    · by_cases go : ∃ u, cnt u < v.front (c, u)
      · obtain ⟨C', r, T, A'⟩ := A.cross plain whole can hb go
        exact ih C' r T A' (more rfl) bound
      · push Not at go
        have all := can.bar hb
        have ready : ∀ u : Fin ℓ.nthreads, ∃ r z, Valid (ℓ.env d c u) (v.st (c, u) (v.front (c, u))) r z := fun u => by
          rcases (go u).lt_or_eq with lt | eq
          · exact alone u lt
          · obtain ⟨r, z, hv, -⟩ := can.step u (all u)
            exact ⟨r, z, by rw [eq, A.here u eq.ge]; exact hv⟩
        refine ⟨⟨C, cnt, base, n, A, fun u => ⟨go u, by have := hM u; omega⟩, fun h => ⟨?_, fun u => ?_, fun u => ?_⟩⟩,
          fun u => .inr (ready u)⟩
        · obtain ⟨r, z, hv⟩ := ready ⟨0, pos⟩; exact (not_exited hv (h _)).elim
        all_goals obtain ⟨r, z, hv⟩ := ready u; exact (not_exited hv (h u)).elim
    · obtain ⟨C', r, T, A'⟩ := A.pass plain whole can hb
      exact ih C' r T A' (more rfl) bound

end Lachesis.Lockstep.View
