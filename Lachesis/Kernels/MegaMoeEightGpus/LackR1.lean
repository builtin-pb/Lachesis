import Kernels.MegaMoeEightGpus.LackR
import Kernels.MegaMoeEightGpus.RingS

/-! # Who halts at a word of the ring of tasks -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow Warp Exec World Exec.Ring

set_option maxRecDepth 100000

variable {k : Job} {C : Calls} {W : World k C} {t u : Thread k} {i j : Nat} {a : Access Loc Empty .thread}

namespace World
/-- As `Halts.ring`, for a plan with one mode a word. -/
theorem Halts.ring1 (S : W.Stopped) {I : Type} {T : Plan I W.E} {w : I} {m : Nat} (H : T.Rules W.H) (hn : (T.mode w).named = false) {p c off n0 n1 : Nat} (hx : (p, off, n0, n1) ∈ inits) {sm' : Strength Rd} {v : Val} (h : W.Halts t i j ⟨mb k c off, .read sm' (.wait (.parity (m % 2 == 0))) v⟩) {e : W.E} {j0 : Nat} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) j0 y) (h242 : 279 ≤ W.pc t i ∧ W.pc t i < 6503) (hc : ld c = ld t.1)
    (hit : ∀ {a : W.E} {o : Nat}, W.H.In a (sm k c o) → off ≤ o ∧ o < off + 8 → ¬W.H.IsInit a → W.H.Writes a → Sets W c off a ∨ ∃ m p, T.arr w m p a) (hf : ∀ {a : W.E}, T.Arr w a → W.H.fp a = mb k c off) :
    (∃ m', m = m' + 1 ∧ ¬T.Filled w m') ∨ T.Filled w m := by
  by_cases ha : ∃ a, T.Arr w a
  · obtain ⟨a, ha⟩ := ha
    obtain ⟨z, hz⟩ := H.word w ⟨a, .inl ha⟩
    exact h.parity S H hz hn fun l => by rw [map_lone mb_lone, ← hz.arr a ha l, Exec.In, hf ha]
  · left
    cases m with
    | zero => exact (h.fresh S hx he h242 hc fun h1 h2 h3 h4 => (hit h1 h2 h3 h4).resolve_right fun ⟨m, p, h5⟩ => ha ⟨_, m, p, h5⟩).elim
    | succ m =>
      refine ⟨m, rfl, fun hF => ?_⟩
      obtain ⟨a, h1⟩ := hF 0 (Mode.valid_slots (H.valid w))
      exact ha ⟨a, _, _, h1⟩

theorem task_inits (f : Bool) (c n : Nat) : ∃ p, (p, TW.off ⟨f, c, n % 2⟩, (if f then 1 else 704), (if f then 1 else 704)) ∈ inits := by
  have key : ∀ f, ∀ s < 2, ∃ y ∈ inits, y.2 = (TW.off ⟨f, 0, s⟩, (if f then 1 else 704), (if f then 1 else 704)) := by decide
  obtain ⟨⟨p, r⟩, h1, h2⟩ := key f (n % 2) (Nat.mod_lt _ (by decide))
  exact ⟨p, by simp only at h2; subst h2; exact h1⟩

/-- Who halts at a word of the ring of tasks. -/
theorem halt_task (S : W.Stopped) {f : Bool} {n m : Nat} (hf : f = false → t.1.val % 2 = 0) (h242 : 279 ≤ W.pc t i ∧ W.pc t i < 6503) {sm : Strength Rd} {v : Val} {e : W.E} {y : Ev Loc} (he : W.H.ev e = .own t (t, i) 0 y) (h : W.Halts t i j ⟨mb k t.1 (TW.off ⟨f, t.1, n % 2⟩), .read sm (.wait (.parity (m % 2 == 0))) v⟩) :
    (∃ m', m = m' + 1 ∧ ¬(taskP W).Filled ⟨f, t.1, n % 2⟩ m') ∨ (taskP W).Filled ⟨f, t.1, n % 2⟩ m := by
  obtain ⟨p, hx⟩ := task_inits f t.1 n
  exact h.ring1 S (rules W) (by simp only [taskP]; split <;> rfl) hx he h242 rfl (fun g1 g2 g3 g4 => ring_hit (w := ⟨f, _, _⟩) (Nat.mod_lt _ (by decide)) g1 g2 g3 g4 hf) fun ⟨_, _, h⟩ => (ring_arr h).2.2.2

end World
end Lachesis.MegaMoeEightGpus
