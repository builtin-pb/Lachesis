import Proofs.Snapshot.Sampling.Decode.Program
import Proofs.Snapshot.Shared.Decode.Tokens

namespace Lachesis.Samp
open Front

set_option maxRecDepth 240000 in
set_option maxHeartbeats 100000000 in
run_meta TextProof.scan `Lachesis.Samp.tokens text

theorem tokenized : lex text = some tokens := tokens.correct

end Lachesis.Samp
