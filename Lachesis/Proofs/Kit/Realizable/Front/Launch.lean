import Front.Kernel

/-!
# The instructions and CTA group of a kernel launch

`KLaunch` places `KLaunch.cluster` CTAs a cluster and every thread runs the decoded
body from its first line; an unpaired kernel's threads have no `Env.pair`.
These statements use neither decoding nor host validity.
-/

namespace Lachesis.Front.KLaunch

variable (ℓ : KLaunch) {d : KDecoded} {c t : Nat}

/-- Every thread runs the decoded body. -/
theorem code (d : KDecoded) (c t : Nat) : (ℓ.env d c t).code = d.body := rfl

/-- Two meeting instructions at one PC read the same guarded line of the body. -/
theorem common_meeting {pc c' t' : Nat} {g f i j}
    (h : (ℓ.env d c t).code[pc]? = some (g,i)) (h' : (ℓ.env d c' t').code[pc]? = some (f,j)) :
    (g,i) = (f,j) ∧ d.body[pc]? = some (g,i) :=
  ⟨Option.some.inj (h.symm.trans h'),h⟩

/-- In particular an unpaired kernel's optional hand-over stages of `Instr.alloc` are empty. -/
theorem pair_none (d : KDecoded) (hp : d.paired = false) (c t : Nat) : (ℓ.env d c t).pair = none := by
  simp [KLaunch.env, threadEnv, hp]

theorem sides (d : KDecoded) (hp : d.paired = false) (c t : Nat) : (ℓ.env d c t).sides = some [.own] := by
  rw [Env.sides,ℓ.pair_none d hp]

end Lachesis.Front.KLaunch
