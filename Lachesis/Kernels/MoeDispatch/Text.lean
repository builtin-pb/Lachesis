import Tools.Decode.Command

/-! # The six texts in launch order -/

namespace Lachesis.Dispatch
open Front

def prepareText : String := include_str "prepare.ptx"
def kernelText : String := include_str "kernel.ptx"
def sanitizeText : String := include_str "sanitize.ptx"
def expertText : String := include_str "expert.ptx"
def stageText : String := include_str "stage.ptx"
def combineText : String := include_str "combine.ptx"

def texts := [prepareText, kernelText, sanitizeText, expertText, stageText, combineText]

decode_kernel prepareText dependent
decode_kernel kernelText dependent
decode_kernel sanitizeText dependent
decode_kernel expertText dependent
decode_kernel stageText dependent
decode_kernel combineText dependent

noncomputable def programs := [prepareText.program, kernelText.program, sanitizeText.program, expertText.program,
    stageText.program, combineText.program]

theorem texts_read : texts.mapM (decodeKernelText · (dependent := true)) = .ok programs := by
  simp only [texts, List.mapM_cons, List.mapM_nil, prepareText.decoded, kernelText.decoded,
    sanitizeText.decoded, expertText.decoded, stageText.decoded, combineText.decoded]
  rfl

end Lachesis.Dispatch
#print axioms Lachesis.Dispatch.texts_read
