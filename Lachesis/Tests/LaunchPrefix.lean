import Proofs.Kit.Walk

/-!
# Racing before a cross-grid poll stalls

The stalled litmus has no completing execution. Stop both writers after
their stores, before the poll, and leave the third grid unstarted. Check
this prefix of the original program directly against the model.
-/

namespace Lachesis.Tests.LaunchPrefix
open Runner

private def test := (testOf (include_str "../../litmus/launches/handoff-race-stalled.litmus")).toOption.get
  (by native_decide)

private def stores : Found.Run Front.Reg :=
  let a : Name Nat Nat := .own 0 0 0 0
  let b : Name Nat Nat := .own 1 0 0 0
  let ls := locsOf test.R.d 400 (domOf test)
  { test.root with
    steps := [[.inl idle], [.inl idle], []]
    co := (a,b) :: (List.range 4).flatMap fun i =>
      let z := Name.init (ls.idxOf (.byte "x" none i))
      [(z,a), (z,b)] }

def program := stores.progOn stores.host test.R.d

/-- Both independent writers can issue and race, even though the second
writer will never finish waiting for the launch that follows it. -/
theorem racing_prefix :
    ∃ rs, program.Issued rs ∧ program.Executes rs (stores.witness.X program) ∧
      (stores.witness.X program).Admitted ∧ (stores.witness.X program).Race := by
  have base : stores.witness.base program = true := by native_decide
  obtain ⟨_, issued, runs⟩ := Cert.Witness.base_of base
  exact ⟨_, issued, runs, (stores.witness.ext base).admitted (Cert.admitted_of _ (by native_decide)),
    (stores.witness.ext base).race (Cert.race_of _ (by native_decide))⟩

#print axioms racing_prefix

end Lachesis.Tests.LaunchPrefix
