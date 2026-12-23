import Proofs.Snapshot.Sampling.Decode.Assemble
import Proofs.Snapshot.Sampling.Decode.Read

namespace Lachesis.Samp
open Front TextProof

theorem decoded : decodeKernelText text = .ok program :=
  reading_body.trans (finish lowered_ok assembled)

end Lachesis.Samp
