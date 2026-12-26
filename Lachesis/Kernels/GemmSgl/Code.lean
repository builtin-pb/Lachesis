import Kernels.GemmSgl.Contract

/-! # The decoded text -/

namespace Lachesis.GemmSgl
open Front

/-- The shared array, which the launch gives its size, and the one parameter. -/
def smem : String := "_ZN7cutlass4smemE"
def par : Var := ⟨"_ZN7cutlass13device_kernelINS_4gemm6kernel13GemmUniversalIN4cute5tupleIJiiiiEEENS1_10collective13CollectiveMmaINS1_35MainloopSm100TmaUmmaWarpSpecializedILi8ELi2ELi4ENS5_IJNS4_1CILi2EEESB_NSA_ILi1EEEEEEEENS5_IJNSA_ILi256EEENSA_ILi128EEESG_EEENS_12float_e4m3_tENS5_IJlSC_lEEESI_SJ_NS4_8TiledMMAINS4_8MMA_AtomIJNS4_10MMA_TraitsINS4_25SM100_MMA_F8F6F4_2x1SM_SSEJSI_SI_fSF_SG_NS4_17integral_constantINS4_4UMMA5MajorELSQ_0EEESR_NSO_INSP_7ScaleInELSS_0EEEST_EEEEEENS4_6LayoutINS5_IJSC_SC_SC_EEENS5_IJNSA_ILi0EEESY_SY_EEEEENS5_IJNS4_10UnderscoreES11_S11_EEEEENS4_28SM100_TMA_2SM_LOAD_MULTICASTENS4_14ComposedLayoutINS4_7SwizzleILi3ELi4ELi3EEENS4_18smem_ptr_flag_bitsILi8EEENSW_INS5_IJNSA_ILi8EEESG_EEENS5_IJSG_SC_EEEEEEEvNS4_8identityENS4_18SM100_TMA_2SM_LOADES1E_vS1F_EENS_8epilogue10collective18CollectiveEpilogueINS1I_23Sm100TmaWarpSpecializedILi4ELi2ELi32ELb0ELb1EEEJNS5_IJSG_SG_SG_EEENS5_IJNSW_ISG_SC_EENSW_INSA_ILi32EEESC_EEEEEvSJ_NS_10bfloat16_tESJ_NS1I_6fusion15Sm90TreeVisitorINS1T_11Sm90ComputeINS_10multipliesES1S_fLNS_15FloatRoundStyleE2EvEEJNS1T_16Sm90ColBroadcastILi0ESH_ffNS5_IJSC_SY_SY_EEELi4ELb1EEENS1U_INS1V_IS1W_ffLS1X_2EvEEJNS1T_16Sm90RowBroadcastILi0ESH_ffNS5_IJSY_SC_SY_EEELi4ELb1EEENS1T_12Sm90AccFetchEEEEEEENS4_5SM1004TMEM4LOAD26SM100_TMEM_LOAD_32dp32b32xENS4_13SM90_TMA_LOADENS15_INS16_ILi2ELi4ELi3EEENS18_ILi16EEENSW_INS5_IJS1A_S1P_EEENS5_IJS1P_SC_EEEEEEENS4_39AutoVectorizingCopyWithAssumedAlignmentILi128EEENS4_14SM90_TMA_STOREES2J_S2L_S2L_EEEvvEEEEvNT_6ParamsE_param_0", .param, 262144, 2048, 128, []⟩
def smemVar : Var := ⟨smem, .shared, 1024, 0, 1024, []⟩
def specials : List PTX.SReg := [.tid .x, .clusterCtarank, .ctaid .x, .clusterCtaid .x, .clusterCtaid .y, .clusterCtaid .z, .ctaid .y, .ctaid .z, .nctaid .x, .nctaid .y]

structure Decoded (d : KDecoded) : Prop where
  body : d.body = (List.range 1783).map text.line
  sregs : d.sregs = specials
  peers : d.peers = true
  paired : d.paired = true
  ext : d.ext = some smem
  vars : d.V.vars = [par, smemVar]
  shared : (d.vars 214016).vars = [par, { smemVar with size := 214016 }]
  unfused : d.warned.unfused = 0
  uni : d.warned.guardedUni = 0
  dirs : d.dirs = [.maxntid (256, 1, 1), .minnctapersm 1]

theorem Decoded.of {d : KDecoded} (hd : decodeKernelText text = .ok d) : Decoded d := by
  obtain rfl := Except.ok.inj (text.decoded.symm.trans hd)
  exact ⟨text.body, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Lachesis.GemmSgl
