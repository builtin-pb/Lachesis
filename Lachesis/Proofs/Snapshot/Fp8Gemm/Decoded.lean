import Proofs.Snapshot.Fp8Gemm.Assemble
import Proofs.Snapshot.Fp8Gemm.Read

namespace Lachesis.Gemm
open Front TextProof

theorem decoded : decodeKernelText text = .ok program :=
  reading_body.trans (finish lowered_ok assembled)

end Lachesis.Gemm
