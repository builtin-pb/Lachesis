import Tools.Decode.Command

/-! # The cu130 provider entry with the exit acquire -/

namespace Lachesis.TopkMask

def text : String := include_str "kernel.ptx"

decode_kernel text dependent

/-- K923. Take the fence from the decoded entry. `History.add_acquire` checks
its acquire semantics for either spelling of the fix. -/
abbrev exitFence : Fence :=
  (show { f : Fence // text.line 768 = (none, .fence f) } from ⟨_, rfl⟩).val

end Lachesis.TopkMask
