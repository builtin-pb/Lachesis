import Proofs.Kit.Host
import Proofs.Kit.Warp.Uniform

/-!
# FlashInfer's DeepSeek-V3 router, as emitted by nvcc 13.3

The single-entry cut in `kernels/index.json` keeps the module's globals.
No instruction was edited. The two `bra.uni` are unconditional (no guarded one is
warned of, so neither rests on D-UNI). The front end counts eight adds and two
multiplies read as unfused `.rn` (D-UNF).
`tanh.approx.f32` gives a result within PTX's 2⁻¹¹ relative error of tanh.
-/

namespace Lachesis.Router

open Front

def text : String := include_str "../../../kernels/fi-routing-dsv3.ptx"

private def entry :=
  "_ZN3moe3dev7routing15routingDeepSeek17routingMainKernelINS2_12KernelParamsIf13__nv_bfloat16Li256ELi8ELb1EEEEEvT_"

def parameter : Var := ⟨entry ++ "_param_0", .param, 262144, 224, 8, []⟩
def depot : Var := ⟨"__local_depot1", .local, 524288, 32, 16, []⟩

/-- Three consecutive shared arrays. A word past the end of the sigmoid
array may name a word in the second array (D-LAY). -/
def sigmoid : Var := ⟨"_Z" ++ (entry.drop 1).toString ++ "E16smemScoreSigmoid", .shared, 1024, 1024, 128, []⟩
def biased : Var := ⟨"_Z" ++ (entry.drop 1).toString ++ "E13smemScoreBias", .shared, 2048, 1024, 128, []⟩
def groups : Var := ⟨"_Z" ++ (entry.drop 1).toString ++ "E15smemGroupScores", .shared, 3072, 32, 128, []⟩

def Layout (d : KDecoded) : Prop :=
  d.params = [parameter] ∧ d.ext = none ∧
  d.V.vars.filter (·.space == .local) = [depot] ∧
  d.V.vars.filter (·.space == .shared) = [sigmoid, biased, groups] ∧
  (d.V.vars.map (·.name)).Nodup ∧
  (∀ v ∈ d.V.vars, v.space = .global → v.base + v.size ≤ 2^33)

instance (d : KDecoded) : Decidable (Layout d) := by unfold Layout; infer_instance

def Decoded (d : KDecoded) : Prop :=
  d.peers = false ∧ d.paired = false ∧ d.dirs = [] ∧
  d.sregs = [.tid .x, .ctaid .x, .ntid .x, .nctaid .x] ∧ Layout d ∧
  d.body.length = 691 ∧ (d.warned.unfused = 10 ∧ d.warned.guardedUni = 0) ∧
  d.body[113]? = some (none, .approx .tanh false 89 [.reg 80]) ∧
  (d.body.all fun p => !Warp.writesParam p.2) ∧
  (d.body.all fun p => match p.2 with | .bar _ x f => (x matches .imm _) && (f matches .sync | .arrive) | _ => true) ∧
  (d.body.all fun p => match p.2 with | .tryCancel .. | .ldNc .. => false | _ => true)

instance (d : KDecoded) : Decidable (Decoded d) := by unfold Decoded; infer_instance

theorem decoded : (decodeKernelText text).toOption.any (fun d => decide (Decoded d)) = true := by
  native_decide

theorem decodes : ∃ d, decodeKernelText text = .ok d := by
  have h := decoded
  cases hd : decodeKernelText text with
  | ok d => exact ⟨d,rfl⟩
  | error _ => rw [hd] at h; contradiction

theorem Decoded.of {d : KDecoded} (hd : decodeKernelText text = .ok d) : Decoded d := by
  have h := decoded
  rw [hd] at h
  exact of_decide_eq_true h

#print axioms decoded
#print axioms decodes

end Lachesis.Router
