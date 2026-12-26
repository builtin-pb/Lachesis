import Kernels.SparseScores.Contract

/-! # The recorded launch, where a driver may put it: a prompt of 16,384 tokens in one step, on the first of eight GPUs (`host.md`) -/

namespace Lachesis.SparseScores
open Front

/-- The first of eight GPUs scores the first and the last sixteenth of the prompt's tokens, 2,048 rows, each against the tokens up to itself. -/
def real : KLaunch := launch 2048 16384 16896 (fun _ => 0) fun i => if i < 1024 then i + 1 else 14337 + i

set_option maxRecDepth 100000 in
/-- **The contract admits the host's call.** -/
theorem real_is : ∃ d, decodeKernelText text = .ok d ∧ real.Admits d ∧ Contract real :=
  ⟨_, text.decoded, KLaunch.admits_of_check (by decide +kernel),
    launch_contract (by decide) (by decide) (by decide) (by decide +kernel) fun i hi => by split <;> omega⟩

end Lachesis.SparseScores
#print axioms Lachesis.SparseScores.real_is
