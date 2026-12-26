import Kernels.GemmListener.Contract

/-! # The decoded text -/

namespace Lachesis.GemmListener
open Front

/-- The shared array, which the launch gives its size, and the one parameter. -/
def smem : String := "_ZN7cutlass4smemE"
def par : Var := ⟨"_ZN7cutlass13device_kernelIN4vllm21enable_sm100_to_sm120INS_4gemm6kernel13GemmUniversalIN4cute5tupleIJiiiiEEENS3_10collective13CollectiveMmaINS3_35MainloopSm100TmaUmmaWarpSpecializedILi8ELi2ELi4ENS7_IJNS6_1CILi2EEESD_NSC_ILi1EEEEEENS_4arch5Sm100EEENS7_IJNSC_ILi256EEENSC_ILi128EEESK_EEENS_12float_e4m3_tENS7_IJlSE_lEEESM_SN_NS6_8TiledMMAINS6_8MMA_AtomIJNS6_25SM100_MMA_F8F6F4_2x1SM_SSISM_SM_fLi256ELi128ELNS6_4UMMA5MajorE0ELSS_0ELNSR_7ScaleInE0ELST_0EEEEEENS6_6LayoutINS7_IJSE_SE_SE_EEENS7_IJNSC_ILi0EEESY_SY_EEEEENS7_IJNS6_10UnderscoreES11_S11_EEEEENS6_28SM100_TMA_2SM_LOAD_MULTICASTENS6_14ComposedLayoutINS6_7SwizzleILi3ELi4ELi3EEENS6_18smem_ptr_flag_bitsILi8EEENSW_INS7_IJNSC_ILi8EEESK_EEENS7_IJSK_SE_EEEEEEEvNS6_8identityENS6_18SM100_TMA_2SM_LOADES1E_vS1F_EENS_8epilogue10collective18CollectiveEpilogueINS1I_23Sm100TmaWarpSpecializedILi4ELi2ELi32ELb1ELb0EEEJNS7_IJSK_SK_SK_EEENS7_IJNSW_ISK_SE_EENSW_INSC_ILi32EEESE_EEEEENS_10bfloat16_tESN_S1S_SN_NS1I_6fusion15Sm90TreeVisitorINS1T_11Sm90ComputeINS_10multipliesES1S_fLNS_15FloatRoundStyleE2EvEEJNS1T_24Sm90ColOrScalarBroadcastILi0ESL_fNS7_IJSE_SY_SY_EEELi4EEENS1U_INS1V_IS1W_ffLS1X_2EvEEJNS1T_24Sm90RowOrScalarBroadcastILi0ESL_fNS7_IJSY_SE_SY_EEELi4EEENS1T_12Sm90AccFetchEEEEEEENS6_5SM1004TMEM4LOAD26SM100_TMEM_LOAD_32dp32b32xENS6_13SM90_TMA_LOADENS15_INS16_ILi2ELi4ELi3EEENS18_ILi16EEENSW_INS7_IJS1A_S1P_EEENS7_IJS1P_SE_EEEEEEENS6_39AutoVectorizingCopyWithAssumedAlignmentILi128EEENS6_14SM90_TMA_STOREES2J_S2L_S2L_EEEvvEEEEEEvNT_6ParamsE_param_0", .param, 262144, 2048, 128, []⟩
def smemVar : Var := ⟨smem, .shared, 1024, 0, 1024, []⟩
def specials : List PTX.SReg := [.tid .x, .clusterCtarank, .ctaid .x, .clusterCtaid .x, .clusterCtaid .y, .clusterCtaid .z, .ctaid .y, .ctaid .z, .nctaid .x, .nctaid .y]

structure Decoded (d : KDecoded) : Prop where
  body : d.body = (List.range 1952).map text.line
  sregs : d.sregs = specials
  peers : d.peers = true
  paired : d.paired = true
  ext : d.ext = some smem
  vars : d.V.vars = [par, smemVar]
  shared : (d.vars 230400).vars = [par, { smemVar with size := 230400 }]
  unfused : d.warned.unfused = 0
  uni : d.warned.guardedUni = 0
  dirs : d.dirs = [.maxntid (256, 1, 1), .minnctapersm 1]

theorem Decoded.of {d : KDecoded} (hd : decodeKernelText text = .ok d) : Decoded d := by
  obtain rfl := Except.ok.inj (text.decoded.symm.trans hd)
  exact ⟨text.body, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩

end Lachesis.GemmListener
