import Kernels.MoeGemmSecond.Contract
import Proofs.Kit.Flow.Silent

/-! # The decoded text -/

namespace Lachesis.MoeGemmSecond
open Front

/-- The conversion of a result to bf16. -/
def toBf : AluOp := .fcvt (.flt Float.f32) Float.bf16 2 1 .rn false false false

/-- Line `i` of the kernel. -/
noncomputable abbrev line : Nat → Flow.Line := text.line

/-- The shared array, which the launch gives its size. -/
def smem : String := "_ZN9deep_gemm11smem_bufferE"
/-- The parameters. -/
def pars : List Var := [⟨"_ZN9deep_gemm28sm100_fp8_fp4_gemm_1d1d_implILN4cute4UMMA5MajorE0ELS3_0ELj128ELj128ELj128ELj0ELj7168ELj2048ELj128ELj128ELj128ELj32ELj128ELj128ELj128ELj8ELj2ELj128ELj128ELj2ELb1ELj148ELb1ELb1ELNS_8GemmTypeE2ELb0EN7cutlass12float_e4m3_tES6_NS5_10bfloat16_tENS_8epilogue9operators8IdentityEEEvPijjjNS_20EpilogueOperatorArgsE14CUtensorMap_stSD_SD_SD_SD__param_0", .param, 262144, 8, 8, []⟩,
  ⟨"_ZN9deep_gemm28sm100_fp8_fp4_gemm_1d1d_implILN4cute4UMMA5MajorE0ELS3_0ELj128ELj128ELj128ELj0ELj7168ELj2048ELj128ELj128ELj128ELj32ELj128ELj128ELj128ELj8ELj2ELj128ELj128ELj2ELb1ELj148ELb1ELb1ELNS_8GemmTypeE2ELb0EN7cutlass12float_e4m3_tES6_NS5_10bfloat16_tENS_8epilogue9operators8IdentityEEEvPijjjNS_20EpilogueOperatorArgsE14CUtensorMap_stSD_SD_SD_SD__param_1", .param, 524288, 4, 4, []⟩,
  ⟨"_ZN9deep_gemm28sm100_fp8_fp4_gemm_1d1d_implILN4cute4UMMA5MajorE0ELS3_0ELj128ELj128ELj128ELj0ELj7168ELj2048ELj128ELj128ELj128ELj32ELj128ELj128ELj128ELj8ELj2ELj128ELj128ELj2ELb1ELj148ELb1ELb1ELNS_8GemmTypeE2ELb0EN7cutlass12float_e4m3_tES6_NS5_10bfloat16_tENS_8epilogue9operators8IdentityEEEvPijjjNS_20EpilogueOperatorArgsE14CUtensorMap_stSD_SD_SD_SD__param_2", .param, 786432, 4, 4, []⟩,
  ⟨"_ZN9deep_gemm28sm100_fp8_fp4_gemm_1d1d_implILN4cute4UMMA5MajorE0ELS3_0ELj128ELj128ELj128ELj0ELj7168ELj2048ELj128ELj128ELj128ELj32ELj128ELj128ELj128ELj8ELj2ELj128ELj128ELj2ELb1ELj148ELb1ELb1ELNS_8GemmTypeE2ELb0EN7cutlass12float_e4m3_tES6_NS5_10bfloat16_tENS_8epilogue9operators8IdentityEEEvPijjjNS_20EpilogueOperatorArgsE14CUtensorMap_stSD_SD_SD_SD__param_3", .param, 1048576, 4, 4, []⟩,
  ⟨"_ZN9deep_gemm28sm100_fp8_fp4_gemm_1d1d_implILN4cute4UMMA5MajorE0ELS3_0ELj128ELj128ELj128ELj0ELj7168ELj2048ELj128ELj128ELj128ELj32ELj128ELj128ELj128ELj8ELj2ELj128ELj128ELj2ELb1ELj148ELb1ELb1ELNS_8GemmTypeE2ELb0EN7cutlass12float_e4m3_tES6_NS5_10bfloat16_tENS_8epilogue9operators8IdentityEEEvPijjjNS_20EpilogueOperatorArgsE14CUtensorMap_stSD_SD_SD_SD__param_4", .param, 1310720, 56, 8, []⟩,
  ⟨"_ZN9deep_gemm28sm100_fp8_fp4_gemm_1d1d_implILN4cute4UMMA5MajorE0ELS3_0ELj128ELj128ELj128ELj0ELj7168ELj2048ELj128ELj128ELj128ELj32ELj128ELj128ELj128ELj8ELj2ELj128ELj128ELj2ELb1ELj148ELb1ELb1ELNS_8GemmTypeE2ELb0EN7cutlass12float_e4m3_tES6_NS5_10bfloat16_tENS_8epilogue9operators8IdentityEEEvPijjjNS_20EpilogueOperatorArgsE14CUtensorMap_stSD_SD_SD_SD__param_5", .param, 1572864, 128, 128, []⟩,
  ⟨"_ZN9deep_gemm28sm100_fp8_fp4_gemm_1d1d_implILN4cute4UMMA5MajorE0ELS3_0ELj128ELj128ELj128ELj0ELj7168ELj2048ELj128ELj128ELj128ELj32ELj128ELj128ELj128ELj8ELj2ELj128ELj128ELj2ELb1ELj148ELb1ELb1ELNS_8GemmTypeE2ELb0EN7cutlass12float_e4m3_tES6_NS5_10bfloat16_tENS_8epilogue9operators8IdentityEEEvPijjjNS_20EpilogueOperatorArgsE14CUtensorMap_stSD_SD_SD_SD__param_6", .param, 1835008, 128, 128, []⟩,
  ⟨"_ZN9deep_gemm28sm100_fp8_fp4_gemm_1d1d_implILN4cute4UMMA5MajorE0ELS3_0ELj128ELj128ELj128ELj0ELj7168ELj2048ELj128ELj128ELj128ELj32ELj128ELj128ELj128ELj8ELj2ELj128ELj128ELj2ELb1ELj148ELb1ELb1ELNS_8GemmTypeE2ELb0EN7cutlass12float_e4m3_tES6_NS5_10bfloat16_tENS_8epilogue9operators8IdentityEEEvPijjjNS_20EpilogueOperatorArgsE14CUtensorMap_stSD_SD_SD_SD__param_7", .param, 2097152, 128, 128, []⟩,
  ⟨"_ZN9deep_gemm28sm100_fp8_fp4_gemm_1d1d_implILN4cute4UMMA5MajorE0ELS3_0ELj128ELj128ELj128ELj0ELj7168ELj2048ELj128ELj128ELj128ELj32ELj128ELj128ELj128ELj8ELj2ELj128ELj128ELj2ELb1ELj148ELb1ELb1ELNS_8GemmTypeE2ELb0EN7cutlass12float_e4m3_tES6_NS5_10bfloat16_tENS_8epilogue9operators8IdentityEEEvPijjjNS_20EpilogueOperatorArgsE14CUtensorMap_stSD_SD_SD_SD__param_8", .param, 2359296, 128, 128, []⟩,
  ⟨"_ZN9deep_gemm28sm100_fp8_fp4_gemm_1d1d_implILN4cute4UMMA5MajorE0ELS3_0ELj128ELj128ELj128ELj0ELj7168ELj2048ELj128ELj128ELj128ELj32ELj128ELj128ELj128ELj8ELj2ELj128ELj128ELj2ELb1ELj148ELb1ELb1ELNS_8GemmTypeE2ELb0EN7cutlass12float_e4m3_tES6_NS5_10bfloat16_tENS_8epilogue9operators8IdentityEEEvPijjjNS_20EpilogueOperatorArgsE14CUtensorMap_stSD_SD_SD_SD__param_9", .param, 2621440, 128, 128, []⟩]
/-- A parameter's name. -/
def parName (i : Nat) : String := (pars[i]?.map (·.name)).getD ""
def smemVar : Var := ⟨smem, .shared, 1024, 0, 1024, []⟩

structure Decoded (d : KDecoded) : Prop where
  body : d.body = (List.range 1750).map line
  sregs : d.sregs = [.clusterCtarank, .tid .x, .laneid, .ctaid .x]
  peers : d.peers = true
  paired : d.paired = true
  ext : d.ext = some smem
  vars : d.V.vars = pars ++ [smemVar]
  params : d.V.vars.filter (·.space == .param) = pars
  nonshared : d.V.vars.filter (·.space != .shared) = pars
  shared (n : Nat) (hn : n = 213820) : (d.vars n).vars.filter (·.space == .shared) = [{ smemVar with size := 213820 }]
  names : (d.V.vars.map (·.name)).Nodup
  shape : ∀ j < 10, ∀ w ∈ pars[j]?, w.base = 2 ^ 18 * (j + 1) ∧ w.name = parName j ∧ w.space = .param ∧ w.size ≤ 2 ^ 18
  unfused : d.warned.unfused = 0 ∧ d.warned.guardedUni = 0

theorem Decoded.of {d : KDecoded} (hd : decodeKernelText text = .ok d) : Decoded d :=
  Except.ok.inj (text.decoded.symm.trans hd) ▸
    { body := text.body, sregs := rfl, peers := rfl, paired := rfl, ext := rfl, vars := by decide +kernel, params := by decide +kernel, nonshared := by decide +kernel, shared := fun _ h => by subst h; decide +kernel
      names := by decide +kernel, shape := by decide +kernel, unfused := by decide +kernel }

example : line 174 = (some (126, true), .bra 1209) := rfl

#print axioms Decoded.of
end Lachesis.MoeGemmSecond
