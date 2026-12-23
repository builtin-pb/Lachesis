import Proofs.Snapshot.Sampling.Decode.Tokens
import Proofs.Snapshot.Shared.Decode.Parse

namespace Lachesis.Samp
open Front

set_option maxRecDepth 96000 in
set_option maxHeartbeats 8000000 in
noncomputable def items : List Top := by_elab TextProof.parsed text

set_option maxRecDepth 150000 in
set_option maxHeartbeats 100000000 in
theorem parse : topsOf (tokens.drop 4) = .ok items := by
  rw [Fast.Lachesis.Front.topsOf.correct]
  by_reduction

theorem reading : decodeKernelText text = TextProof.read items := by
  apply TextProof.decoded (version := "9.3") (ts := tokens.drop 3) _ _ parse
  · rw [tokenized]
    by_reduction
  · rw [Fast.Lachesis.Front.targetsOf.correct]
    by_reduction

end Lachesis.Samp
