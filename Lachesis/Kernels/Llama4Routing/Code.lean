import Kernels.Llama4Routing.Contract
import Proofs.Kit.Host
import Proofs.Kit.Flow.Silent

/-! # The decoded text, line by line -/

namespace Lachesis.Llama4Routing
open Front

/-- Line `i` of the kernel. -/
noncomputable abbrev line : Nat → Flow.Line := text.line

def parameter : Var := ⟨"_ZN3moe3dev7routing27routingIndicesOffsetsKernelINS1_13routingLlama412KernelParamsI13__nv_bfloat16S5_Li128ELi1EEEEEvT__param_0", .param, 262144, 184, 8, []⟩
def shName (s : String) : String := "_ZZN3moe3dev7routing27routingIndicesOffsetsKernelINS1_13routingLlama412KernelParamsI13__nv_bfloat16S5_Li128ELi1EEEEEvT_E" ++ s
def offsetVar : Var := ⟨shName "16smemExpertOffset", .shared, 1024, 512, 128, []⟩
def countVar : Var := ⟨shName "15smemExpertCount", .shared, 1536, 512, 128, []⟩
def tileVar : Var := ⟨shName "20smemExpertTileOffset", .shared, 2048, 512, 128, []⟩
def tempVar : Var := ⟨shName "11tempStorage", .shared, 2560, 32, 16, []⟩

/-! ## Collective sites in the decoded entry -/

namespace PC

abbrev size := 2033
abbrev warp := 4
abbrev scan1 := 54
abbrev scan2 := 58
abbrev scan4 := 62
abbrev scan8 := 66
abbrev scan16 := 70
abbrev sumsReady := 79
abbrev offsetsReady := 105
abbrev leader := 114
abbrev reuse := 477
abbrev countsCleared := 482
abbrev countsReady := 1263
abbrev placesReady := 1274
abbrev finish := 2020

end PC

structure Decoded (d : KDecoded) : Prop where
  body : d.body = (List.range PC.size).map line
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

example : line 59 = (some (57, true), .alu (.add 32) 56 [.reg 56, .reg 54]) := rfl
example : line 2026 = (none, .st .weak (.sp .global) 4 (.disp 1463 64 0) [.reg 1464, .reg 1464, .reg 1464, .reg 1464]) := rfl

#print axioms Decoded.of
end Lachesis.Llama4Routing
