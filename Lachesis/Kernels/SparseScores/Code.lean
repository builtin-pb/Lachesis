import Kernels.SparseScores.Contract
import Proofs.Kit.Flow.Rules

/-! # The decoded text -/

namespace Lachesis.SparseScores.Pf
open Front

/-- Line `i` of the kernel. -/
noncomputable abbrev line : Nat → Flow.Line := text.line

/-- The shared array, which the launch gives its size. -/
def smem : String := "_ZN9deep_gemm11smem_bufferE"
/-- A parameter's name. -/
def parName (i : Nat) : String := "_ZN9deep_gemm16sm100_mqa_logitsILj64ELj128ELb0ELj2ELj384ELj128ELj3ELj3ELj3ELj148ELj128ELj384EN7cutlass12float_e4m3_tENS1_10bfloat16_tE13__nv_bfloat16Lj3EEEvjjjPKjS6_S6_PT12_14CUtensorMap_stS9_S9_S9_S9__param_" ++ toString i
/-- The parameters' sizes and alignments. -/
def parSizes : List (Nat × Nat) := [(4, 4), (4, 4), (4, 4), (8, 8), (8, 8), (8, 8), (8, 8), (128, 128), (128, 128), (128, 128), (128, 128), (128, 128)]
def pars : List Var := parSizes.zipIdx.map fun ((n, al), i) => ⟨parName i, .param, 2 ^ 18 * (i + 1), n, al, []⟩
def smemVar : Var := ⟨smem, .shared, 1024, 0, 1024, []⟩
/-- The text's lines. -/
abbrev NL : Nat := 1848

structure Decoded (d : KDecoded) : Prop where
  body : d.body = (List.range 1848).map line
  sregs : d.sregs = [.ctaid .x, .tid .x, .laneid]
  peers : d.peers = false
  paired : d.paired = false
  ext : d.ext = some smem
  vars : d.V.vars = pars ++ [smemVar]
  params : d.V.vars.filter (·.space == .param) = pars
  nonshared : d.V.vars.filter (·.space != .shared) = pars
  shared (n : Nat) (hn : n = 203776) : (d.vars n).vars.filter (·.space == .shared) = [{ smemVar with size := 203776 }]
  names : (d.V.vars.map (·.name)).Nodup
  shape : ∀ j < 12, ∀ w ∈ pars[j]?, w.base = 2 ^ 18 * (j + 1) ∧ w.name = parName j ∧ w.space = .param ∧ w.size ≤ 2 ^ 18
  unfused : d.warned.unfused = 0 ∧ d.warned.guardedUni = 0

set_option maxRecDepth 20000 in
theorem Decoded.of {d : KDecoded} (hd : decodeKernelText text = .ok d) : Decoded d :=
  Except.ok.inj (text.decoded.symm.trans hd) ▸
    { body := text.body, sregs := rfl, peers := rfl, paired := rfl, ext := rfl, vars := by decide +kernel, params := by decide +kernel, nonshared := by decide +kernel, shared := by rintro _ rfl; decide +kernel
      names := by decide +kernel, shape := by decide +kernel, unfused := by decide +kernel }

example : line 139 = (none, .bra 533) := rfl

#print axioms Decoded.of
end Lachesis.SparseScores.Pf
