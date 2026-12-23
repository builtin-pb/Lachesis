import Proofs.Snapshot.Shared.Decode.Quote

/-! # The sampling kernel's text and its decoded program

`program` is only proposed here; `decoded` (`Source.lean`) shows it is the text's. -/

namespace Lachesis.Samp

open Front

/-- FlashInfer's top-k and top-p sampling kernel, with the edits its production index records. -/
def text : String := by_elab
  return Lean.mkStrLit (← IO.FS.readFile "../kernels/fi-topk-topp-sampling.ptx")

-- Lake does not track the file read above: this fails on a changed text, and editing it rebuilds what follows.
#guard text.length == 65349 && text.hash == 8486498658509319288

set_option maxRecDepth 24000 in
set_option maxHeartbeats 3000000 in
/-- A candidate for the result of the decoder. -/
noncomputable def program : KDecoded := by_elab TextProof.literal text

end Lachesis.Samp
