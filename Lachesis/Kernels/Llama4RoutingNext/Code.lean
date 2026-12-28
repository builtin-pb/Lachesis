import Kernels.Llama4RoutingNext.Contract
import Proofs.Kit.Host

/-! # The decoded text, line by line -/

namespace Lachesis.Llama4RoutingNext
open Front

abbrev Line := Guard Nat × Instr Nat

/-- Line `i` of the kernel. -/
noncomputable abbrev line : Nat → Line := text.line

def parameter : Var := ⟨"_ZN3moe3dev7routing27routingIndicesOffsetsKernelINS1_13routingLlama412KernelParamsI13__nv_bfloat16S5_Li128ELi1EEEEEvT__param_0", .param, 262144, 200, 8, []⟩
def shName (s : String) : String := "_ZZN3moe3dev7routing27routingIndicesOffsetsKernelINS1_13routingLlama412KernelParamsI13__nv_bfloat16S5_Li128ELi1EEEEEvT_E" ++ s
def offsetVar : Var := ⟨shName "16smemExpertOffset", .shared, 1024, 512, 128, []⟩
def countVar : Var := ⟨shName "15smemExpertCount", .shared, 1536, 512, 128, []⟩
def tileVar : Var := ⟨shName "20smemExpertTileOffset", .shared, 2048, 512, 128, []⟩
def tempVar : Var := ⟨shName "11tempStorage", .shared, 2560, 32, 16, []⟩

structure Decoded (d : KDecoded) : Prop where
  body : d.body = (List.range 2919).map line
  sregs : d.sregs = [.tid .x, .laneid, .ctaid .x, .nctaid .x]
  peers : d.peers = false
  paired : d.paired = false
  dirs : d.dirs = [.maxntid (128, 1, 1)]
  ext : d.ext = none
  vars : d.V.vars = [parameter, offsetVar, countVar, tileVar, tempVar]
  unfused : d.warned.unfused = 0 ∧ d.warned.guardedUni = 0

theorem Decoded.of {d : KDecoded} (hd : decodeKernelText text = .ok d) : Decoded d :=
  Except.ok.inj (text.decoded.symm.trans hd) ▸
    { body := text.body, sregs := rfl, peers := rfl, paired := rfl, dirs := rfl, ext := rfl, vars := by decide +kernel, unfused := by decide +kernel }

example : line 14 = (none, .ldNc 4 [15] (.disp 11 64 0)) := rfl

#print axioms Decoded.of
end Lachesis.Llama4RoutingNext
