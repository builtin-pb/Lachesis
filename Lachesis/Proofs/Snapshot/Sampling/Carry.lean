import Proofs.Snapshot.Sampling.Launch
import Proofs.Snapshot.Sampling.Lockstep.Turn

/-!
# What a piece carries over the lines it runs

The registers of `Held`, and the array's phase: a stretch that writes none of those registers keeps them (`Held.on`), and one
without barrier or access of the array keeps the phase as clear as it was (`Clear.on`). `Clear.phase` is where a sweep's
phases start.
-/
namespace Lachesis.Samp
open Front Lockstep
open Targets.FiTopkToppSampling hiding text V

variable {ℓ : KLaunch} {c : Fin ℓ.nctas} {b e : Nat} {C : Nat → Cfg ℓ.nthreads} {r : Nat → Fin ℓ.nthreads → StepOut Loc}
  {t low high q g far : Nat} {L : List Nat}

/-- No line of `[b, e)` writes a register of `Held`. -/
noncomputable def spares (b e : Nat) : Bool :=
  [9, 10, 146, 176, 178, 174, 285, 179, 170, 171, 166, 172, 38, 40, 177, 175, 33, 35, 52, 53, 54, 55].all fun x => table.free x b e

theorem Held.on (S : Sweep table c b e C r) (be : b ≤ e) (h : Held ℓ c t low high q g (C b)) (legal : Legal ℓ c (C e))
    (free : spares b e = true) : Held ℓ c t low high q g (C e) := by
  have k : ∀ x ∈ [9, 10, 146, 176, 178, 174, 285, 179, 170, 171, 166, 172, 38, 40, 177, 175, 33, 35, 52, 53, 54, 55], ∀ u, V (C e) u x = V (C b) u x :=
    fun x hx u => S.kept (List.all_eq_true.mp free x hx) le_rfl be le_rfl u
  simp only [List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff, implies_true, and_true] at k
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13, k14, k15, k16, k17, k18, k19, k20, k21, k22⟩ := k
  exact { sound := S.sound h.sound be le_rfl
          legal
          k := fun u => (k1 u).trans (h.k u)
          p := fun u => (k2 u).trans (h.p u)
          keys := fun u => by rw [k17, k18, k19, k20, k21, k22]; exact h.keys u
          place := fun u => (k3 u).trans (h.place u)
          isLow := fun u => (k4 u).trans (h.isLow u)
          isHigh := fun u => (k5 u).trans (h.isHigh u)
          isQ := fun u => (k6 u).trans (h.isQ u)
          target := fun u => (k7 u).trans (h.target u)
          next := fun u => by rw [k8, k9, k10, k11, k12, k13, k14, k15, k16]; exact h.next u }

/-- A branch changes none of it. -/
theorem Held.turn {p t' : Nat} {C C' : Cfg ℓ.nthreads} {g' : Guard Nat} (h : Held ℓ c t low high q g C) (T : Turned g' p t' C C')
    (sound : Sound (c := c) written fixed C') : Held ℓ c t low high q g C' :=
  { sound
    legal := fun u fp k hs => h.legal u fp k ((T.seen u fp k).mp hs)
    k := fun u => (T.regs u _).trans (h.k u)
    p := fun u => (T.regs u _).trans (h.p u)
    keys := fun u => by simp only [T.regs]; exact h.keys u
    place := fun u => (T.regs u _).trans (h.place u)
    isLow := fun u => (T.regs u _).trans (h.isLow u)
    isHigh := fun u => (T.regs u _).trans (h.isHigh u)
    isQ := fun u => (T.regs u _).trans (h.isQ u)
    target := fun u => (T.regs u _).trans (h.target u)
    next := fun u => by simp only [T.regs]; exact h.next u }

theorem Clear.phase (h : Clear ℓ c far L (C b)) : Lockstep.Phase reach c C r b far [] L :=
  ⟨fun v fp k hl => .inl (h.log v fp k hl), h.near⟩

theorem clear_of {p : Nat} (h : Lockstep.Phase reach c C r p far [] L) : Clear ℓ c far L (C p) :=
  ⟨fun v fp k hl => (h.log v fp k hl).elim id fun ⟨_, m, _⟩ => absurd m List.not_mem_nil, h.near⟩

theorem Clear.on (S : Sweep table c b e C r) (be : b ≤ e) (snd : Sound (c := c) written fixed (C b)) (h : Clear ℓ c far L (C b))
    (none' : table.open_ b e = true) (apart : table.array_ b e = []) : Clear ℓ c far L (C e) := by
  have := (h.phase (r := r)).on S snd none' le_rfl be le_rfl
  rw [apart] at this
  exact clear_of this

theorem Clear.turn {p t' : Nat} {C C' : Cfg ℓ.nthreads} {g' : Guard Nat} (h : Clear ℓ c far L C) (T : Turned g' p t' C C') :
    Clear ℓ c far L C' :=
  ⟨fun v fp k hl => h.log v fp k ((T.log v fp k).mp hl), by rw [T.head]; exact h.near⟩

end Lachesis.Samp
