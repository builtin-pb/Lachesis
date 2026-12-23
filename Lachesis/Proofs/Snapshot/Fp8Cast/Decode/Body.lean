import Proofs.Snapshot.Fp8Cast.Decode.Parsed
import Proofs.Snapshot.Shared.Decode.Assemble
import Proofs.Snapshot.Shared.Decode.Body
import Proofs.Snapshot.Shared.Decode.Chunks

namespace Lachesis.Cast
open Front TextProof

set_option maxHeartbeats 14000000 in
set_option maxRecDepth 96000 in
noncomputable def lowered : Body := by_elab TextProof.proposal text 3

set_option maxRecDepth 180000 in
set_option maxHeartbeats 100000000 in
theorem assembled : codeOf [lowered] = .ok (program.body,[0]) := by
  rw [Assembled.Lachesis.Front.codeOf.correct]
  by_reduction

set_option maxRecDepth 260000
set_option maxHeartbeats 150000000
set_option Elab.async false in
run_meta Reader.chunks `Lachesis.Cast.scanBody ``outline text 128 3

set_option maxHeartbeats 100000000 in
theorem lowered_ok :
    selection (bodyReader (@readBody) outline (statements items)) = .ok (lowered,program.warned) := by
  have input : statements items = scanBody.items := by by_reduction
  rw [input]
  exact scanBody.verified.reader (by by_reduction)

/-- **The text decodes to `program`**, by the kernel's own reduction. -/
theorem decoded_program : decodeKernelText text = .ok program :=
  (reading.trans prepared.to_body).trans (finish lowered_ok assembled)

end Lachesis.Cast
