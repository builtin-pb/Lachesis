import Kernels.MegaMoeEightGpus.Host
import Proofs.Kit.Safety
import Proofs.Kit.Events

/-!
# A run: what the threads of all launches have issued, and an admitted execution of it

It has the records of every thread of the program, as far as they go and past any line that fails, and an admitted execution of them that has with each event what comes before it in its thread. -/

namespace Lachesis.MegaMoeEightGpus
open Front Exec

/-- The threads of a program. -/
abbrev Threads (S : Launches) := (κ : Fin S.launches.length) × (Fin S.launches[κ].ℓ.nctas × Fin S.launches[κ].ℓ.nthreads)

structure Run (S : Launches) (C : Calls) where
  all : Threads S → List (StepOut Loc)
  E : Type
  H : Exec (ids (Threads S) (Nat × Nat) (Nat × Nat) Loc S.host) E
  hosted : ∃ ds, Contract C S ds ∧ S.Admits ds ∧ texts.mapM (decodeKernelText · (dependent := true)) = .ok ds
  issues : ∀ t, ∃ z, Issues (S.prog.env t) (S.prog.env t).start (all t) z
  met : S.prog.Met all
  he : S.prog.ExecutesUpTo all H
  ha : H.Admitted
  back : ∀ {e : E} {t : Threads S} {i k' : Nat} {y : Ev Loc}, H.ev e = .own t (t, i) k' y → ∀ {i' k'' j : Nat} {z : Ev Loc}, i' < i ∨ i' = i ∧ k'' < k' → ownAt all t i' k'' j = some z → ∃ e', H.ev e' = .own t (t, i') k'' z
  /-- With one event of a record it has all that the record's units do. -/
  units : ∀ {e : E} {t : Threads S} {n j : Nat} {y : Ev Loc}, H.ev e = .own t (t, n) j y → ∀ {r : StepOut Loc} {u j' : Nat} {b0 : Access Loc Nat .unit} {x : Ev Loc}, (all t)[n]? = some r → (r.unit[u]?).bind (·[j']?) = some b0 → ownAt all t n 0 u = some x →
    ∃ (e' i : E) (b : Access Loc E .unit), H.ev e' = .unit i b ∧ H.ev i = .own t (t, n) 0 x ∧ ∃ name' : E → Name (Threads S) Loc, (⟨b.fp, b.op.mapR name'⟩ : Access Loc _ .unit) = ⟨b0.fp, b0.op.mapR (.unit t n u)⟩
  /-- It has all that the threads issued, or it is what is done where all wait, and no line of that failed. -/
  whole : (∀ t i {k' j : Nat} {z : Ev Loc}, ownAt all t i k' j = some z → ∃ e, H.ev e = .own t (t, i) k' z) ∨ ∀ {e : E} {t r k'}, H.ev e ≠ .own t r k' .fail
  /-- Every place's initial value is there. -/
  inits : ∀ l : Loc, ∃ e, H.ev e = .init l (S.prog.init l)

/-- No launch of a run has a multimem address. -/
theorem Run.plain {S : Launches} {C : Calls} (X : Run S C) (κ : Fin S.launches.length) : S.launches[κ].multi = [] :=
  let ⟨_, h, _⟩ := X.hosted; h.plain κ

theorem inits_of {S : Launches} {all : Threads S → List (StepOut Loc)} {E : Type} {G : Exec (ids (Threads S) (Nat × Nat) (Nat × Nat) Loc S.host) E} (he : S.prog.Executes all G) (l : Loc) : ∃ e, G.ev e = .init l (S.prog.init l) := by
  obtain ⟨name, -, h1, h2, -⟩ := he
  obtain ⟨e, he⟩ := h1 (.init l) rfl
  have h3 := h2 e
  rw [he] at h3
  refine ⟨e, ?_⟩
  cases h4 : G.ev e with
  | init l' v => rw [h4] at h3; cases h3; rfl
  | own => rw [h4] at h3; cases h3
  | unit => rw [h4] at h3; cases h3

open Classical in
/-- Whatever the threads of an admitted execution have issued is a run. -/
noncomputable def Run.of {S : Launches} (h : ∃ ds, Contract C S ds ∧ S.Admits ds ∧ texts.mapM (decodeKernelText · (dependent := true)) = .ok ds) {all : Threads S → List (StepOut Loc)} (hi : S.prog.Issued all) {E : Type} {G : Exec (ids (Threads S) (Nat × Nat) (Nat × Nat) Loc S.host) E} (he : S.prog.Executes all G) (ha : G.Admitted) : Run S C :=
  ⟨all, E, G, h, hi.1, hi.2.1, he.upTo, ha, fun _ _ _ _ _ _ hm => he.own_event hm, fun _ _ _ _ _ _ hr hb hx => he.unit_event hr hb hx, .inl fun _ _ _ _ _ hm => he.own_event hm, inits_of he⟩

end Lachesis.MegaMoeEightGpus
