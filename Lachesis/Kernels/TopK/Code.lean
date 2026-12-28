import Kernels.TopK.Claim
import Proofs.Kit.Warp.Inputs

/-! # The decoded text, line by line -/

namespace Lachesis.TopK
open Front

abbrev Line := Guard Nat × Instr Nat

/-- Line `i` of the kernel. -/
noncomputable abbrev line : Nat → Line := text.line

/-- The lines before the last, an exit of the decoder's own. -/
def used (i : Nat) : Bool := Nat.blt i 16370

def var (s : String) (sp : Space) (base size align : Nat) : Var := ⟨s, sp, base, size, align, []⟩
def parameter : Var := var "_ZN4vllm11cooperative20cooperative_topk_cs8ILj2048E13__nv_bfloat16EEvNS0_21CooperativeTopKParamsIXT_ET0_EE_param_0" .param 262144 40 8
def depot : Var := var "__local_depot0" .local 524288 48 16
def srVar : Var := var "_ZN4vllm11cooperative2srE" .shared 1280 0 128

/-- The shared variables of the functions that a launch of the contract can come to, with the dynamic one last; the third group is the streaming copy's. -/
def topk (b : Bool) (s : String) : String := "_ZZN4vllm11cooperative10large_topkILj2048ELj8ENS0_9SmemFusedILj" ++ (if b then "4ELj1E13__nv_bfloat16EELb1" else "2ELj2E13__nv_bfloat16EELb0") ++ "ES3_EEvPKT3_PijPjPNS_19topk_histogram_40963TieEPT1_E" ++ s
def offs (s : String) : String := "_ZZN4vllm11cooperative17candidate_offsetsILj8EEENS0_23ClusterCandidateOffsetsEjjE" ++ s
def all_ (s : String) : String := "_ZZN4vllm11cooperative11cluster_allILj8EEEbbE" ++ s

def shVars : List Var :=
  [var (offs "6counts") .shared 1024 32 4, var (offs "13packed_offset") .shared 1056 4 4, var (offs "11total_above") .shared 1060 4 4,
   var (all_ "7rank_ok") .shared 1064 32 4, var (all_ "6all_ok") .shared 1096 4 4,
   var (topk false "14s_local_counts") .shared 1100 32 4, var (topk false "15s_prefix_packed") .shared 1132 4 4, var (topk false "13s_total_above") .shared 1136 4 4, var (topk false "13s_total_equal") .shared 1140 4 4,
   var (topk true "14s_local_counts") .shared 1144 32 4, var (topk true "15s_prefix_packed") .shared 1176 4 4, var (topk true "13s_total_above") .shared 1180 4 4, var (topk true "13s_total_equal") .shared 1184 4 4, srVar]

/-- The kinds of line that the kernel has. -/
def kind (l : Line) : Bool :=
  match l with
  | (none, .bar (.imm 0) (.imm 0) .sync) | (none, .cluArrive .release) | (none, .cluWait) => true
  | (none, .ld .weak ..) | (none, .st .weak (.sp .shared) ..) | (none, .st .weak (.sp .global) ..) | (none, .st .weak (.sp .local) ..) | (none, .st .weak .cluster ..) | (none, .alu ..) | (none, .unpack ..) | (_, .bra _) | (none, .exit) | (none, .shfl ..) | (none, .vote ..) | (none, .redux ..) | (none, .mapa ..) | (none, .fence _) => true
  | (none, .atom (.strong (.relaxed, .relaxed) .gpu) (.sp .shared) 4 (.alu (.add 32)) ..) | (none, .atom (.strong (.relaxed, .relaxed) .gpu) (.sp .shared) 4 .exch ..) => true
  | (none, .mbInit ..) | (none, .arrive (.strong (.relaxed, .relaxed) .cta) (.sp .shared) ..) | (none, .waitLoop .acquire .cta ..) | (none, .cpBulk (.sp .shared) (.sp .global) _ _ (.bytes _) (some _) none false) => true
  | _ => false

/-- A line reads the parameter at a constant address, unguarded, and branches to lines of the text. -/
def tame : Line → Bool
  | (g, .ld _ (.sp .param) _ _ a) => g.isNone && (a matches .imm _)
  | (_, .bra t) => Nat.blt t 16371
  | _ => true

structure Decoded (d : KDecoded) : Prop where
  body : ∀ i, used i = true → d.body[i]? = some (line i)
  kinds : d.body.all kind = true
  length : d.body.length = 16371
  sregs : d.sregs = [.ctaid .y, .ctaid .x, .tid .x, .clusterNctarank]
  peers : d.peers = false
  paired : d.paired = false
  ext : d.ext = some srVar.name
  vars : d.V.vars = parameter :: depot :: shVars
  unfused : d.warned.unfused = 0 ∧ d.warned.guardedUni = 0
  early : Warp.earlyInputs 6 d.body = true
  tame : d.body.all tame = true
  last : d.body[16370]? = some (none, .exit)

set_option maxHeartbeats 2000000 in
theorem Decoded.of {d : KDecoded} (hd : decodeKernelText text = .ok d) : Decoded d := by
  obtain rfl := Except.ok.inj (text.decoded.symm.trans hd)
  exact { body := fun i hi => by
            have hlt : i < 16370 := of_decide_eq_true hi
            rw [text.body, List.getElem?_map, List.getElem?_range (by omega)]; rfl
          kinds := by rw [text.body]; decide +kernel
          length := by rw [text.body, List.length_map, List.length_range]
          sregs := rfl, peers := rfl, paired := rfl, ext := rfl, vars := by decide +kernel, unfused := by decide +kernel
          early := by rw [text.body]; decide +kernel
          tame := by rw [text.body]; decide +kernel
          last := by rw [text.body, List.getElem?_map, List.getElem?_range (show 16370 < 16371 by omega)]; rfl }

example : line 53 = (none, .st .weak (.sp .shared) 4 (.disp 47 32 288) [.imm 0, .imm 0, .imm 0, .imm 0]) := rfl
#print axioms Decoded.of
end Lachesis.TopK
