import Proofs.Snapshot.Sampling.Lockstep.Fit

/-! # The invariant is kept by a tick of the machine -/
namespace Lachesis.Lockstep.View
open Front Project Exec Phased

variable {ℓ : KLaunch} {d : KDecoded} {v : View ℓ d} (plain : Plain d) (whole : ℓ.nthreads % 32 = 0) {c : Fin ℓ.nctas}
  {C : Cfg ℓ.nthreads} {cnt base : Fin ℓ.nthreads → Nat} {n p : Nat} {u : Fin ℓ.nthreads} {r : StepOut Loc}

/-- One more step for the threads at the line. -/
def next (C : Cfg ℓ.nthreads) (p : Nat) (cnt : Fin ℓ.nthreads → Nat) (u : Fin ℓ.nthreads) : Nat :=
  if (C.st u).pc = p then cnt u + 1 else cnt u

theorem of_next {i : Nat} (h : i < next C p cnt u) : i < cnt u ∨ (C.st u).pc = p ∧ i = cnt u := by
  unfold next at h; split at h <;> omega

/-- The steps a tick takes: a thread in view takes its own, another any the machine allows. -/
structure Steps (v : View ℓ d) (c : Fin ℓ.nctas) (C : Cfg ℓ.nthreads) (p : Nat) (cnt : Fin ℓ.nthreads → Nat)
    (r : Fin ℓ.nthreads → StepOut Loc) (z : Fin ℓ.nthreads → TState Reg) : Prop where
  moved : ∀ u, (C.st u).pc = p → Valid (ℓ.env d c u) (C.st u) (r u) (z u) ∧ Fits d c C u (r u) ∧ (z u).fault = false
  still : ∀ u, (C.st u).pc ≠ p → z u = C.st u
  own : ∀ u, (C.st u).pc = p → cnt u < v.front (c, u) → (v.rs (c, u))[cnt u]? = some (r u) ∧ v.st (c, u) (cnt u + 1) = z u ∧
    ∀ e fp, v.Access e (c, u) (cnt u) fp .read → v.Fed e

include plain whole in
theorem Along.steps (A : v.Along c C cnt base n) (can : Can d c p C) : ∃ r z, Steps v c C p cnt r z := by
  classical
  have : ∀ u, ∃ r z, ((C.st u).pc = p → Valid (ℓ.env d c u) (C.st u) r z ∧ Fits d c C u r ∧ z.fault = false) ∧
      ((C.st u).pc ≠ p → z = C.st u) ∧ ((C.st u).pc = p → cnt u < v.front (c, u) →
        (v.rs (c, u))[cnt u]? = some r ∧ v.st (c, u) (cnt u + 1) = z ∧
          ∀ e fp, v.Access e (c, u) (cnt u) fp .read → v.Fed e) := by
    intro u
    by_cases hu : (C.st u).pc = p
    · by_cases live : cnt u < v.front (c, u)
      · obtain ⟨r, h1, h2, h3, h4, h5⟩ := A.fit plain whole can hu live
        exact ⟨r, _, fun _ => ⟨h2, h3, h4⟩, fun h => absurd hu h, fun _ _ => ⟨h1, rfl, h5⟩⟩
      · obtain ⟨r, z, h⟩ := can.step u hu
        exact ⟨r, z, fun _ => h, fun h => absurd hu h, fun _ h => absurd h live⟩
    · exact ⟨⟨[], []⟩, _, fun h => absurd h hu, fun _ => rfl, fun h => absurd h hu⟩
  choose r z h1 h2 h3 using this
  exact ⟨r, z, h1, h2, h3⟩

open Classical in
/-- A tick at a collective is a meeting of every thread there. -/
theorem Steps.meets {r z} (S : Steps v c C p cnt r z) (can : Can d c p C) (u : Fin ℓ.nthreads) :
    (z u).meets = (C.st u).meets + if (C.st u).pc = p ∧ ∃ g i, d.body[p]? = some (g, i) ∧ i.mask.isSome then 1 else 0 := by
  by_cases hu : (C.st u).pc = p
  swap
  · rw [S.still u hu]; simp [hu]
  obtain ⟨hv, -, hf⟩ := S.moved u hu
  obtain ⟨-, g, i, hc, f⟩ := Warp.stepFacts hv
  have hc : d.body[p]? = some (g, i) := by rw [← hu]; exact hc
  rw [f.meets hf]
  by_cases hm : i.mask.isSome
  · obtain ⟨rfl, -⟩ := can.warp g i hc hm
    simp [hu, hc, hm, Guard.eval]
  · simp [hc, hm]

/-- An access of the tick is in its thread's own record. -/
theorem Steps.acc {r z} (S : Steps v c C p cnt r z) (hu : (C.st u).pc = p) (live : cnt u < v.front (c, u)) {fp : List Loc} {k : Kind}
    (h : v.Has c u (cnt u) fp k) : Acc (r u) fp k := by
  obtain ⟨r', hr, h⟩ := h
  rw [(S.own u hu live).1] at hr; cases hr; exact h

/-- A tick adds its accesses. -/
theorem Steps.made {r z} (S : Steps v c C p cnt r z) {did : Fin ℓ.nthreads → List Loc → Kind → Prop} {lo : Fin ℓ.nthreads → Nat}
    (h : v.Made c did lo cnt) (le : ∀ u, lo u ≤ cnt u) :
    v.Made c (fun u fp k => did u fp k ∨ (C.st u).pc = p ∧ Acc (r u) fp k) lo (next C p cnt) := by
  refine fun u fp k => ⟨fun i hb hi live a => ?_, fun a live => ?_⟩
  · rcases of_next hi with hi | ⟨hu, rfl⟩
    · exact .inl ((h u fp k).1 i hb hi live a)
    · exact .inr ⟨hu, S.acc hu live a⟩
  · unfold next at live ⊢
    rcases a with a | ⟨hu, a⟩
    · obtain ⟨i, h0, hi, a⟩ := (h u fp k).2 a (by split at live <;> omega)
      exact ⟨i, h0, by split <;> omega, a⟩
    · rw [ite_eq_left hu] at live ⊢
      exact ⟨cnt u, le u, by omega, r u, (S.own u hu (by omega)).1, a⟩

theorem Along.go (A : v.Along c C cnt base n) (can : Can d c p C) {r z} (S : Steps v c C p cnt r z) :
    Going v c z (fun u fp k => C.seen u fp k ∨ (C.st u).pc = p ∧ Acc (r u) fp k) (next C p cnt) := by
  have turn {u} (live : cnt u ≤ v.front (c, u)) : rnd (v.rs (c, u)) (cnt u) = n :=
    A.flat (A.entered live) u _ (A.le u) le_rfl (by omega)
  -- an access of the tick against one of a step before it
  have old {u w i fp k fp' k'} (hu : (C.st u).pc = p) (live : cnt u < v.front (c, u)) (hi : i < cnt w)
      (hw : i < v.front (c, w)) (he : rnd (v.rs (c, w)) i = n) (h : v.Has c w i fp' k') (h' : v.Has c u (cnt u) fp k) :
      Compat w fp' k' u fp k :=
    can.log u hu _ _ (S.moved u hu).1 fp k (S.acc hu live h') w fp' k'
      ((A.log w fp' k').1 i (((A.round (A.entered live.le)) w).2.2.2 i he) hi hw h)
  refine ⟨fun u hu => ?_, fun u => ?_, fun u w h => ?_, fun u i hi live => ?_, fun u i r' l o ins hi live hr hm => ?_,
    S.made A.seen fun _ => Nat.zero_le _, fun u w i j fp k fp' k' hi li hj lj he h h' => ?_⟩
  · unfold next at hu ⊢
    split at hu <;> rename_i hp
    · rw [ite_eq_left hp]; exact (S.own u hp (by omega)).2.1
    · rw [ite_eq_right hp, S.still u hp]; exact A.here u hu
  · by_cases hu : (C.st u).pc = p
    · exact (S.moved u hu).2.2
    · rw [S.still u hu]; exact A.clear u
  · rw [S.meets can u, S.meets can w, A.level u w h]
    classical
    exact congrArg _ (if_congr (and_congr_left fun ⟨g, i, hc, hm⟩ => ⟨(can.warp g i hc hm).2 u w h, (can.warp g i hc hm).2 w u h.symm⟩) rfl rfl)
  · rcases of_next hi with hi | ⟨hu, rfl⟩
    · exact A.good u i hi live
    · obtain ⟨hr, hz, fed⟩ := S.own u hu live
      obtain ⟨hv, fit, hf⟩ := S.moved u hu
      have hs := A.here u live.le
      refine ⟨⟨r u, hr, by rw [hs, hz]; exact hv, by rw [hz]; exact hf⟩, ?_, ?_⟩
      · exact fun he => fed _ _ he
      · intro r' fp k hr' ha l hl t' ht
        rw [hr] at hr'; cases hr'
        exact can.apart u hu _ _ hv fp k ha l hl t' ht
  · rcases of_next hi with hi | ⟨hu, rfl⟩
    · exact (A.counted u i r' l o ins hi live hr hm).trans_le (by rw [S.meets can u]; exact Nat.le_add_right ..)
    · have hv := A.took (can.ready hu) live hr
      obtain ⟨-, ⟨g, i, hc, hi⟩, -⟩ := Meets.counted hv hm
      rw [hu] at hc
      rw [A.here u live, S.meets can u, ite_eq_left ⟨hu, g, i, hc, hi⟩]
      exact Nat.lt_succ_self _
  · rcases of_next hi with hi | ⟨hu, rfl⟩ <;> rcases of_next hj with hj | ⟨hw, rfl⟩
    · exact A.peace u w i j fp k fp' k' hi li hj lj he h h'
    · exact .inl (old hw lj hi li (he.trans (turn lj.le)) h h')
    · exact .inr (old hu li hj lj (he.symm.trans (turn li.le)) h' h)
    · exact .inl (can.beside u w hu hw _ _ _ _ (S.moved u hu).1 (S.moved w hw).1 fp k fp' k' (S.acc hu li h) (S.acc hw lj h'))

/-- **A tick at a line that is no barrier keeps the invariant.** -/
theorem Along.pass (plain : Plain d) (whole : ℓ.nthreads % 32 = 0) (A : v.Along c C cnt base n) (can : Can d c p C)
    (nb : ¬BarAt d p) : ∃ C' r, Tick d c p C C' r ∧ v.Along c C' (next C p cnt) base n := by
  classical
  obtain ⟨r, z, S⟩ := A.steps plain whole can
  have G := A.go can S
  refine ⟨{ C with st := z, seen := fun u fp k => C.seen u fp k ∨ (C.st u).pc = p ∧ Acc (r u) fp k,
                   log := fun u fp k => C.log u fp k ∨ (C.st u).pc = p ∧ Acc (r u) fp k }, r,
    ⟨S.moved, S.still, fun _ _ _ => .rfl, fun _ _ _ => by simp [nb], by simp [nb], by simp [nb]⟩, ?_⟩
  refine { G with
    le := fun u => (A.le u).trans (by unfold next; split <;> omega)
    log := S.made A.log A.le
    round := A.round
    flat := fun he w i hb hi hf => ?_
    mem := A.mem
    full := fun u i fp x k hb hi live h => ?_
    older := A.older }
  · rcases Nat.lt_or_ge i (cnt w + 1) with lt | ge
    · exact A.flat he w i hb (by omega) hf
    unfold next at hi
    split at hi
    swap
    · omega
    rename_i hw
    obtain rfl : i = cnt w + 1 := by omega
    have before := A.flat he w (cnt w) (A.le w) le_rfl (by omega)
    cases hr : (v.rs (c, w))[cnt w]? with
    | none =>
      have := List.getElem?_eq_none_iff.mp hr
      rw [← before]; simp [rnd, List.take_of_length_le this, List.take_of_length_le (this.trans (Nat.le_succ _))]
    | some r' =>
      rw [rnd_succ hr, before, ite_eq_right, Nat.add_zero]
      intro hbar
      obtain ⟨_, _, _, _, _, -, g, hc⟩ := Shape.of_bar (Lockstep.shape plain (A.took (can.ready hw) (by omega) hr)) hbar
      have hc : d.body[(C.st w).pc]? = _ := hc
      rw [hw] at hc
      obtain ⟨rfl, -⟩ := can.warp _ _ hc rfl
      exact nb hc
  · rcases of_next hi with hi | ⟨hu, rfl⟩
    · exact A.full u i fp x k hb hi live h
    · exact can.full u hu _ _ (S.moved u hu).1 fp x k (S.acc hu live h)

end Lachesis.Lockstep.View
