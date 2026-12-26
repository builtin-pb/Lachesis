import Kernels.MegaMoeEightGpus.ExistText
import Kernels.MegaMoeEightGpus.Host

/-! # Safety gives a run, for all launches together

What is safe has a run in which every thread of every launch comes to its end (`runs_of_safe`). The library makes it (`Front.Launches.realizable`) out of what the contract and the two texts say, but for one thing: which map a tile's copy names is picked by the number of a task, so that is asked of a thread's step after an admitted execution only.
-/

namespace Lachesis.MegaMoeEightGpus
open Front

variable {C : Calls} {S : Launches} {ds : List KDecoded}

/-- The launches whose number ends in 8 to 15 of sixteen are the kernels. -/
theorem setup_of (hC : Contract C S ds) (ha : S.Admits ds) (hd : texts.mapM (decodeKernelText · (dependent := true)) = .ok ds)
    (κ : Fin S.launches.length) (hκ : 8 ≤ κ.val % 16) : Setup ⟨S, κ⟩ C := by
  obtain ⟨w, d, rfl, dec⟩ := Decoded.all hd
  have hl : κ.val / 16 < C.rows.length := by have := κ.isLt; have := hC.calls.2; omega
  have hr : κ.val % 16 - 8 < 8 := by omega
  obtain ⟨g, hg, h1, run⟩ := hC.kernels _ _ (List.getElem?_eq_getElem hl) _ hr
  have number : κ.val = kernel (κ.val / 16) (κ.val % 16 - 8) := by unfold kernel; omega
  rw [← number, List.getElem?_eq_getElem κ.isLt] at hg
  obtain rfl : S.launches[κ] = g := Option.some.inj hg
  have hd1 : S.launches[κ].d = d := (Option.some.inj h1).symm
  have rows : (⟨S, κ⟩ : Job).rows = C.rows[κ.val / 16] := run.count
  exact ⟨number, hr, (List.getElem?_eq_getElem hl).trans (congrArg some rows.symm), rows ▸ run, (ha.2.1 _ (List.getElem_mem _)).2.1, hd1 ▸ dec.kernel, _, hC, ha, hd⟩

/-- The others are the writers. -/
theorem writer_of (hC : Contract C S ds) (κ : Fin S.launches.length) (hκ : κ.val % 16 < 8) :
    ds[0]? = some S.launches[κ].d ∧ Writes C (κ.val / 16) (κ.val % 16) S.launches[κ] := by
  have hl : κ.val / 16 < C.rows.length := by have := κ.isLt; have := hC.calls.2; omega
  obtain ⟨g, hg, h1, run⟩ := hC.writers _ hl _ hκ
  rw [show writer (κ.val / 16) (κ.val % 16) = κ.val by unfold writer; omega, List.getElem?_eq_getElem κ.isLt] at hg
  obtain rfl : S.launches[κ] = g := Option.some.inj hg
  exact ⟨h1, run⟩

/-- A map's elements are of at most 16 bytes. -/
theorem placed_elements (b : Nat) (a : Arr → Nat) : ∀ p ∈ placed b a, ∀ x, p.2.axes.head? = some x → x.stride ≤ 16 := by
  intro p hp x hx
  rcases List.mem_append.1 hp with hp | hp
  · obtain ⟨⟨m, i⟩, hm, rfl⟩ := List.mem_map.1 hp
    have := List.fst_mem_of_mem_zipIdx hm
    simp only [eighteen, List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> cases hx <;> simp
  · obtain ⟨⟨o, m⟩, hm, rfl⟩ := List.mem_map.1 hp
    obtain ⟨⟨⟨off, width, lines⟩, t⟩, -, hm⟩ := List.mem_flatMap.1 hm
    obtain ⟨q, -, e⟩ := List.mem_map.1 hm
    cases e; cases hx; simp

/-- **A safe program of the host's calls has a complete run.** `named` is what a proof about its executions gives: after any admitted execution, a kernel's thread whose step is a tile's copy names a map of its launch. -/
theorem runs_of_safe (hd : texts.mapM (decodeKernelText · (dependent := true)) = .ok ds) (ha : S.Admits ds) (hC : Contract C S ds)
    (named : ∀ runs, S.prog.Runs runs → ∀ (E : Type) (G : Exec (ids (Launches.Thread S) (Nat × Nat) (Nat × Nat) Loc S.host) E), S.prog.Executes runs G → G.Admitted →
      ∀ (κ : Fin S.launches.length), Setup ⟨S, κ⟩ C → ∀ (t : Thread ⟨S, κ⟩) (s z : TState Nat) (r : StepOut Loc), Run (env ⟨S, κ⟩ t) (env ⟨S, κ⟩ t).start (runs ⟨κ, t⟩) s → Valid (env ⟨S, κ⟩ t) s r z →
        ∀ g dw sw dst src sz mb cm two n, s.pc < 6503 → line s.pc = (g, .cpBulk dw sw dst src sz mb cm two) → (∀ k, sz ≠ .bytes k) → g.eval (env ⟨S, κ⟩ t) s = some true →
          s.val (env ⟨S, κ⟩ t) (if sw = .sp .global then src else dst) = some n → (S.launches[κ].ℓ.maps.lookup n).isSome)
    (safe : S.prog.Safe) : Realizable S.prog := by
  obtain ⟨w, d, rfl, dec⟩ := Decoded.all hd
  have index {g : Launched} (hg : g ∈ S.launches) : ∃ κ : Fin S.launches.length, S.launches[κ] = g := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hg; exact ⟨⟨i, hi⟩, rfl⟩
  have kind (κ : Fin S.launches.length) : κ.val % 16 < 8 ∨ 8 ≤ κ.val % 16 := by omega
  have wd {κ : Fin S.launches.length} (h : κ.val % 16 < 8) : S.launches[κ].d = w := (Option.some.inj (writer_of hC κ h).1).symm
  have texts_ : ∀ d' ∈ [w, d], ∃ text, decodeKernelText text (dependent := true) = .ok d' := by
    unfold texts at hd
    simp only [List.mapM_cons, List.mapM_nil] at hd
    cases h1 : decodeKernelText writerText (dependent := true) with
    | error => rw [h1] at hd; cases hd
    | ok a =>
      cases h2 : decodeKernelText text (dependent := true) with
      | error => rw [h1, h2] at hd; cases hd
      | ok b =>
        rw [h1, h2] at hd
        cases hd
        intro d' hd'
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hd'
        rcases hd' with rfl | rfl
        exacts [⟨_, h1⟩, ⟨_, h2⟩]
  refine Launches.realizable ha texts_ (fun d' hd' => ?_) (fun g hg => ?_) (fun g hg => ?_) (fun g hg => ?_) ?_ safe
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd'
    rcases hd' with rfl | rfl
    exacts [dec.writer.checks, dec.kernel.checks]
  · obtain ⟨κ, rfl⟩ := index hg
    intro p hp
    rcases kind κ with h | h
    · rw [(writer_of hC κ h).2.maps] at hp; cases hp
    · exact placed_elements _ _ p ((setup_of hC ha hd κ h).host.maps.mem_iff.1 hp)
  · obtain ⟨κ, rfl⟩ := index hg
    intro i i' hi hi' e
    rcases kind κ with h | h
    · have W := (writer_of hC κ h).2
      have len : S.launches[κ].ℓ.allocs.length = 2 := by simpa using congrArg List.length W.tensors
      rw [len] at hi hi'
      obtain ⟨m0, m1⟩ := W.memories
      have apart : source (κ.val / 16) (κ.val % 16) ≠ κ.val % 16 := by unfold source own; omega
      obtain rfl | rfl : i = 0 ∨ i = 1 := by omega
      all_goals obtain rfl | rfl : i' = 0 ∨ i' = 1 := by omega
      exacts [rfl, absurd (m1.symm.trans (e.symm.trans m0)) apart, absurd (m1.symm.trans (e.trans m0)) apart, rfl]
    · have H := (setup_of hC ha hd κ h).host
      have len : S.launches[κ].ℓ.allocs.length = 17 := by simpa [arrs] using congrArg List.length H.tensors
      rw [len] at hi hi'
      have e1 := H.memories i hi
      have e2 := H.memories i' hi'
      rw [show (⟨S, κ⟩ : Job).g.memory i = _ from e, show S.launches[κ].memory i' = _ from e2] at e1
      unfold own at e1
      split at e1 <;> split at e1 <;> omega
  · obtain ⟨κ, rfl⟩ := index hg
    rcases kind κ with h | h
    exacts [(writer_of hC κ h).2.multi, (setup_of hC ha hd κ h).host.multi]
  · rintro runs hr E G he hG ⟨κ, t⟩ s r z run hv g dw sw dst src sz mb cm two n line_ tile on_ hn
    rcases kind κ with h | h
    · dsimp only at line_
      rw [wd h, dec.writer.body] at line_
      obtain ⟨p, hp, e⟩ := List.mem_map.1 (List.mem_of_getElem? line_)
      rw [List.mem_range] at hp
      interval_cases p <;> cases e
    · have K := setup_of hC ha hd κ h
      have line_ : ((List.range 6503).map line)[s.pc]? = some (g, .cpBulk dw sw dst src sz mb cm two) := by rw [← K.dec.body]; exact line_
      obtain ⟨hp, hl⟩ := List.getElem?_eq_some_iff.1 line_
      rw [List.length_map, List.length_range] at hp
      simp only [List.getElem_map, List.getElem_range] at hl
      exact named runs hr E G he hG κ K t s z r run hv g dw sw dst src sz mb cm two n hp hl tile on_ hn

end Lachesis.MegaMoeEightGpus
