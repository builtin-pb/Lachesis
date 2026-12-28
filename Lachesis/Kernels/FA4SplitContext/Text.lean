import Tools.Decode.Command

/-! # The three B300 texts in stream order -/

namespace Lachesis.FA4SplitContext
open Front

def scheduler : String := include_str "scheduler.ptx"
def forward : String := include_str "forward.ptx"
def combine : String := include_str "combine.ptx"

decode_kernel scheduler dependent
decode_kernel forward dependent
decode_kernel combine dependent

def texts : List String := [scheduler, forward, combine]

noncomputable def programs : List KDecoded := [scheduler.program, forward.program, combine.program]

theorem decoded : texts.mapM (decodeKernelText · (dependent := true)) = .ok programs := by
  simp only [texts, List.mapM_cons, List.mapM_nil, scheduler.decoded, forward.decoded, combine.decoded]
  rfl

theorem marked (d : KDecoded) (h : d ∈ programs) :
    d.warned.unfused = 0 ∧ d.warned.guardedUni = 0 := by
  simp only [programs, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl <;> exact ⟨rfl,rfl⟩

end Lachesis.FA4SplitContext
