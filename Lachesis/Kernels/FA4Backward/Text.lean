import Tools.Decode.Command

/-! # Four decoded texts for the five launches -/

namespace Lachesis.Backward
open Front

def prepare : String := include_str "pre.ptx"
def backward : String := include_str "kernel.ptx"
def finishQ : String := include_str "postq.ptx"
def finishKV : String := include_str "postkv.ptx"

decode_kernel prepare dependent
decode_kernel backward dependent
decode_kernel finishQ dependent
decode_kernel finishKV dependent

def texts := [prepare, backward, finishQ, finishKV]
noncomputable def programs := [prepare.program, backward.program, finishQ.program, finishKV.program]

theorem decoded : texts.mapM (decodeKernelText · (dependent := true)) = .ok programs := by
  simp only [texts, List.mapM_cons, List.mapM_nil, prepare.decoded, backward.decoded,
    finishQ.decoded, finishKV.decoded]
  rfl

theorem marked (d : KDecoded) (h : d ∈ programs) :
    d.warned.unfused = 0 ∧ d.warned.guardedUni = 0 := by
  simp only [programs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl <;> exact ⟨rfl,rfl⟩

end Lachesis.Backward

#print axioms Lachesis.Backward.decoded
#print axioms Lachesis.Backward.marked
