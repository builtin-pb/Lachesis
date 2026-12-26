import Kernels.FA4Causal.Contract
import Proofs.Kit.Flow.Rules

/-! # The decoded text -/

namespace Lachesis.FA4Causal
open Front

/-- Line `i` of the kernel. -/
noncomputable abbrev line : Nat → Flow.Line := text.line

/-- The shared array, which the launch gives its size. -/
def smem : String := "__dynamic_shmem__0"
/-- A parameter's name. -/
def parName (i : Nat) : String := "kernel_cutlass_kernel_flash_attncuteflash_fwd_sm100FlashAttentionForwardSm100_object_at__tensor0000o11101213_tensor0000o11101213_tensor0000o10111213_None_None_tensor0000o11101213_tensorpt_0_param_" ++ toString i
/-- The parameters' sizes and alignments. -/
def parSizes : List (Nat × Nat) := [(16, 4), (16, 4), (16, 4), (16, 4), (40, 8), (128, 64), (128, 64), (128, 64), (128, 64), (4, 4), (32, 16), (32, 16), (4, 4), (4, 4), (4, 4), (4, 4), (4, 4), (4, 4), (12, 4), (4, 4), (12, 4), (4, 4), (12, 4), (4, 4), (12, 4), (4, 4), (4, 4), (12, 4), (4, 4), (4, 4)]
def pars : List Var := parSizes.zipIdx.map fun ((n, al), i) => ⟨parName i, .param, 2 ^ 18 * (i + 1), n, al, []⟩
def smemVar : Var := ⟨smem, .shared, 1024, 0, 1024, []⟩

structure Decoded (d : KDecoded) : Prop where
  body : d.body = (List.range 5840).map line
  sregs : d.sregs = [.tid .x, .ctaid .x, .ctaid .y, .ctaid .z]
  peers : d.peers = false
  paired : d.paired = false
  ext : d.ext = some smem
  vars : d.V.vars = pars ++ [smemVar]
  params : d.V.vars.filter (·.space == .param) = pars
  shared (n : Nat) (hn : n = 232448) : (d.vars n).vars.filter (·.space == .shared) = [{ smemVar with size := 232448 }]
  names : (d.V.vars.map (·.name)).Nodup
  unfused : d.warned.unfused = 0 ∧ d.warned.guardedUni = 0

theorem Decoded.of {d : KDecoded} (hd : decodeKernelText text = .ok d) : Decoded d :=
  Except.ok.inj (text.decoded.symm.trans hd) ▸
    { body := text.body, sregs := rfl, peers := rfl, paired := rfl, ext := rfl, vars := by decide +kernel, params := by decide +kernel, shared := by rintro _ rfl; decide +kernel, names := by decide +kernel, unfused := by decide +kernel }

example : line 185 = (none, .bra 1378) := rfl

#print axioms Decoded.of
end Lachesis.FA4Causal
