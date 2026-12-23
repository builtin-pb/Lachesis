import Proofs.Snapshot.Fp8Cast.Decode.Program
import Proofs.Snapshot.Shared.Decode.Tokens
import Proofs.Snapshot.Shared.Decode.Parse
import Proofs.Snapshot.Shared.Decode.Prepare

namespace Lachesis.Cast
open Front TextProof

set_option maxRecDepth 240000 in
set_option maxHeartbeats 100000000 in
run_meta TextProof.scan `Lachesis.Cast.tokens text

theorem tokenized : lex text = some tokens := tokens.correct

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

set_option maxRecDepth 240000 in
set_option maxHeartbeats 160000000 in
theorem prepared : Prepared items outline := by
  intro r
  rw [InitRead.Lachesis.TextProof.prepare.correct]
  by_reduction

end Lachesis.Cast
