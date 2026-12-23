import Proofs.Snapshot.Fp4Gemm.Decode.Program
import Proofs.Snapshot.Shared.Decode.Tokens

namespace Lachesis.Fp4
open Front

set_option maxRecDepth 240000 in
set_option maxHeartbeats 100000000 in
run_meta TextProof.scan `Lachesis.Fp4.tokens text

theorem tokenized : lex text = some tokens := tokens.correct

end Lachesis.Fp4
