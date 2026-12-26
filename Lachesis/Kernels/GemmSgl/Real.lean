import Kernels.GemmSgl.Contract

/-! # The recorded launch (the production set's index, `launch`), where a driver puts it, with `stage.patch`'s 128 numbers a stage -/

namespace Lachesis.GemmSgl
open Front

/-- **A prefill step of SGLang's with Llama-3.1-70B in FP8**: one request of 4,096 tokens at the layer that makes queries, keys and values, 8,192 inputs and 10,240 outputs. -/
def real : KLaunch := hostCall 4096 10240 8192 (32, 80, 1) 0

theorem real_addr (x : Arr) : x.addr real = spots x := by cases x <;> decide +kernel

theorem real_contract : Contract real where
  arch := rfl
  block := rfl
  cluster := rfl
  dyn := rfl
  rows := by decide +kernel
  columns := by decide +kernel
  depth := by decide +kernel
  room x := by cases x <;> decide +kernel
  grid := by decide +kernel
  halves := by decide +kernel
  swizzle := by decide +kernel
  order := by decide +kernel
  maps := by decide +kernel
  aligned := by decide +kernel
  output := by unfold KLaunch.Buffer; decide +kernel
  written x hx := by
    cases x
    · exact ⟨_, .head _, by decide +kernel, by decide +kernel, fun _ _ => rfl⟩
    · exact ⟨_, .tail _ (.head _), by decide +kernel, by decide +kernel, fun _ _ => rfl⟩
    · exact absurd rfl hx
    · exact ⟨_, .tail _ (.tail _ (.tail _ (.head _))), by decide +kernel, by decide +kernel, fun _ _ => rfl⟩
    · exact ⟨_, .tail _ (.tail _ (.tail _ (.tail _ (.head _)))), by decide +kernel, by decide +kernel, fun _ _ => rfl⟩
  apart x hx := by unfold Apart; cases x <;> first | exact absurd rfl hx | decide +kernel

/-- **The contract admits the host's call.** -/
theorem real_is : ∃ d, decodeKernelText text = .ok d ∧ real.Admits d ∧ Contract real :=
  ⟨_, text.decoded, KLaunch.admits_of_check (by decide +kernel), real_contract⟩

end Lachesis.GemmSgl
#print axioms Lachesis.GemmSgl.real_is
