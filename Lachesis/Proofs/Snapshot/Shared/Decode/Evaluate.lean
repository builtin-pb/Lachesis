import Proofs.Snapshot.Shared.Decode.Specialize
import Proofs.Snapshot.Shared.Decode.Strings

namespace Lachesis.TextProof
open Lean Front

set_option maxHeartbeats 2000000 in
run_meta specialize `Fast [`Lachesis.Front,`Lachesis.PTX] ``decodeKernelText #[``parts_ok,``nat_ok,``required_ok]

end Lachesis.TextProof
