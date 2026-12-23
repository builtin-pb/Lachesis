import Front.Prog

/-!
# Several launches in one program

One launch is a program with `HostProgram` at its default, by type (`Prog Th Cta Clu L R`), as every `KLaunch.prog` is.
Then the model says of it what it says of a launch alone (`one_launch`): no launch waits for or holds back another, a
byte has one address, and `.gpu` and `.sys` hold every thread. The programs of several launches are decided by the
checker, on each side of each rule (`litmus/launches/`). -/

namespace Lachesis.Tests.Launches

variable {I : Ids} {E : Type} {G : Exec I E}

/-- **One launch, alone**: no event waits for a launch, nothing is kept back by one, each byte is named at one address,
and a strong operation at `.gpu` or `.sys` includes every event. -/
theorem one_launch (one : I.host = {}) :
    (∀ u w, ¬G.AfterGrid u w) ∧ G.GridsEnded ∧ (∀ D R e, ¬G.KeptBack D R e) ∧ (∀ a b, G.address a = G.address b) ∧
      ∀ a b, G.scope? a = some .gpu ∨ G.scope? a = some .sys → G.ScopeIncludes a b := by
  have pre : ∀ t t', ¬G.Prereq t t' := by simp [Exec.Prereq, one]
  have addr : ∀ a, G.address a = none := fun a => by unfold Exec.address; split <;> simp [one, HostProgram.address]
  have grid : ∀ u w, ¬G.AfterGrid u w := fun _ _ ⟨_, _, _, _, _, h⟩ => pre _ _ h
  refine ⟨grid, fun _ _ _ _ _ h => (pre _ _ h).elim, ?_, fun a b => by rw [addr, addr], ?_⟩
  · rintro D R e ⟨_, -, -, ⟨_, h, -⟩ | ⟨_, -, -, h, -⟩⟩
    · exact pre _ _ h
    · exact h (by simp [Exec.launchOf, one])
  · rintro a b (h | h) <;> simp [Exec.ScopeIncludes, h, Exec.deviceOf, Exec.launchAt, one]

#print axioms one_launch

end Lachesis.Tests.Launches
