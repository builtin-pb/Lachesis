import Proofs.Kit.Walk

/-!
# One thread triggers twice, with a release between calls

Check two concrete choices against the model, keeping the stores and their
coherence order fixed. In both, the first instruction triggers. The second
trigger should have no further effect (S:28639–28640).
-/

namespace Lachesis.Tests.LaunchFirst
open Runner Audit
set_option maxHeartbeats 1500000

private def test := (testOf (include_str "../../litmus/launches/handoff-trigger-twice.litmus")).toOption.get
  (by native_decide)

def program := test.root.progOn test.root.host test.R.d

private def run (extra : Bool) : Found.Run Front.Reg :=
  let first : Taken := (.all, .all 1)
  let a : Name Nat Nat := .own 0 1 0 0
  -- The second grid starts with a wait for start and a branch to entry.
  let b : Name Nat Nat := .own 1 2 0 0
  let ls := locsOf test.R.d 400 (domOf test)
  { test.root with
    steps := [[.inl first, .inl idle, .inl idle, .inl (if extra then first else idle), .inl idle],
              List.replicate 5 (.inl idle)]
    co := (a,b) :: (List.range 4).flatMap fun i =>
      let z := Name.init (ls.idxOf (.byte "x" none i))
      [(z,a), (z,b)] }

/-- Both choices complete and are admitted. In the finite execution the
extra first bit turns on a start edge from the fence and removes the race. -/
theorem choices (extra : Bool) :
    let w := (run extra).witness
    let G := w.G program
    ∃ rs, program.Issued rs ∧ program.Complete rs ∧ program.Executes rs (w.X program) ∧
      (w.X program).Admitted ∧
      (∃ g h, G.po g h ∧ G.Triggers true g ∧ G.Triggers extra h) ∧
      ((∃ f s, G.LetsStart f s) ↔ extra = true) ∧
      (G.Race ↔ extra = false) := by
  let w := (run extra).witness
  have hb : w.base program = true := by unfold w; cases extra <;> native_decide
  obtain ⟨hr, issued, runs⟩ := Cert.Witness.base_of hb
  have hrace : withTables (w.G program) (decide ((w.G program).Race ↔ extra = false)) = true := by
    unfold w
    cases extra <;> native_decide
  dsimp only [withTables] at hrace
  refine ⟨_, issued, Cert.complete_of hr ?_, runs, (Cert.Witness.ext (P := program) hb).admitted (Cert.admitted_of (w.G program) ?_),
    ?_, ?_, Cert.of_decide' hrace⟩
  all_goals try unfold w
  all_goals cases extra <;> native_decide

#print axioms choices

end Lachesis.Tests.LaunchFirst
