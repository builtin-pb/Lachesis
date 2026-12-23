import Proofs.Snapshot.Fp4Gemm.Decode.Assemble
import Proofs.Snapshot.Fp4Gemm.Decode.Read

namespace Lachesis.Fp4
open Front TextProof

theorem decoded : decodeKernelText text = .ok program :=
  reading_body.trans (finish lowered_ok assembled)

end Lachesis.Fp4
