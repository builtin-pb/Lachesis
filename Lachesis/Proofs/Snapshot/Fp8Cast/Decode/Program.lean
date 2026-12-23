import Proofs.Snapshot.Fp8Cast.Target
import Proofs.Snapshot.Shared.Decode.Quote
import Proofs.Snapshot.Shared.Decode.Prepare

namespace Lachesis.Cast
open Front

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
/-- The decoded kernel, proposed here and checked against the text in `Source`. -/
noncomputable def program : KDecoded := by_elab TextProof.literal text

/-- The body declares `in_sh`, `out_sh` and `mbar`; `staging` is the module's. -/
noncomputable def outline : TextProof.Outline := ⟨program,3⟩

end Lachesis.Cast
