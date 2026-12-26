import Kernels.Sampler.Lockstep.Phase

/-!
# A branch that may go back

A sweep only goes forward. Where the whole CTA stands at a branch, one tick sends each thread to the target or to the next
line, and changes nothing else (`Turned`): so a loop's body is a sweep up to its last branch, and `Wins.turn`.
-/

namespace Lachesis.Lockstep
open Front hiding Line
open Flow Warp

variable {ℓ : KLaunch} {d : KDecoded} {T : Table d} {c : Fin ℓ.nctas} {p t : Nat}

/-- `C'` is `C` after everyone took the branch with guard `g` at line `p` to `t`, or passed it. -/
structure Turned (g : Guard Nat) (p t : Nat) (C C' : Cfg ℓ.nthreads) : Prop where
  taken : ∀ u, Act C u g → (C'.st u).pc = t
  fell : ∀ u, ¬Act C u g → (C'.st u).pc = p + 1
  regs : ∀ u x, V C' u x = V C u x
  mem : C'.mem = C.mem
  log : ∀ u fp k, C'.log u fp k ↔ C.log u fp k
  seen : ∀ u fp k, C'.seen u fp k ↔ C.seen u fp k
  head : C'.head = C.head

/-- **A branch at which the whole CTA stands**, forward or back. -/
theorem Wins.turn {Q : Cfg ℓ.nthreads → Prop} {n : Nat} {C : Cfg ℓ.nthreads} (flat : Flat T ℓ) {W : Written T} {K : Fixed T}
    (snd : Sound (c := c) W K C) {g : Guard Nat} (line : T.line p = some (g, .bra t)) (all : ∀ u, (C.st u).pc = p)
    (rest : ∀ C', Turned g p t C C' → Sound (c := c) W K C' → Wins d c Q n C') : Wins d c Q (n + 1) C := by
  refine .tick p (can_quiet flat snd.good line rfl) fun C' r tick => rest C' ?_ (snd.tick flat tick)
  have nobar : ¬BarAt d p := fun h => by cases h.symm.trans ((T.at_ p).trans line)
  -- each thread's step
  have moves : ∀ u, (Act C u g → (C'.st u).pc = t) ∧ (¬Act C u g → (C'.st u).pc = p + 1) ∧
      (∀ x, (C'.st u).regs x = (C.st u).regs x) ∧ ∀ fp k, ¬Acc (r u) fp k := by
    intro u
    rcases acts (all u) line (tick.moved u (all u)).1 with ⟨act, _, _, h⟩ | ⟨act, e, h⟩
    · obtain ⟨e, h⟩ : ⟨[], []⟩ = r u ∧ { C.st u with pc := t } = C'.st u := by simpa [Instr.step] using h
      rw [← h, ← e]
      exact ⟨fun _ => rfl, absurd act, fun _ => rfl, fun _ _ => acc_empty⟩
    rw [h, e]
    exact ⟨fun h => absurd h act, fun _ => congrArg (· + 1) (all u), fun _ => rfl, fun _ _ => acc_empty⟩
  have mem := tick.mem
  rw [ite_eq_right nobar] at mem
  exact { taken := fun u => (moves u).1
          fell := fun u => (moves u).2.1
          regs := fun u x => by rw [V, (moves u).2.2.1, V]
          mem
          log := fun u fp k => by rw [tick.log]; simp [nobar, (moves u).2.2.2]
          seen := fun u fp k => by rw [tick.seen]; simp [(moves u).2.2.2]
          head := by rw [tick.head, ite_eq_right nobar] }

#print axioms Wins.turn
end Lachesis.Lockstep
