import Proofs.Snapshot.Fp8Gemm.Reader.Sites

/-! # Reading and returning a single response -/

namespace Lachesis.Gemm.Reader
open Front Project Flow Scheduler

def sample (s : Sites) (r : Nat) (ok : Bool) : Block where
  pc := s.probe
  inputs := before s
  outputs := [s.ok,s.index,s.parity]
  bound := 24
  stop _ pc := pc == s.probe+23
  args := {
    window := r * PTX.ctaSharedWindow
    reply := fun pc => if pc = s.probe+8 then .var 3 else .var 4
    test := fun _ => ok
  }

def instructions : List Block :=
  [Client.loader,.mma,.output].flatMap fun d =>
    (List.range 4).flatMap fun r => [false,true].map fun b => sample (sites d) r b

def sampleAll (src : String) (bs : List Block) : Lean.Elab.Term.TermElabM Lean.Expr := do
  let .ok d := decodeKernelText src | throwError "could not decode the source"
  let code := d.body.toArray
  let some zs := bs.mapM (fun block => block.check code) | throwError "incomplete block"
  return Lean.toExpr zs

set_option maxHeartbeats 18000000
set_option maxRecDepth 64000

noncomputable def quoted : List Residual := by_elab sampleAll text instructions

def ordinal : Client → Nat
  | .loader => 0
  | .mma => 1
  | .output => 2

noncomputable def compiled (d : Client) (r : Nat) (ok : Bool) :=
  quoted[ordinal d * 8 + r * 2 + ok.toNat]?.getD ⟨.done 0,0,[]⟩

theorem verified (d : Client) {r : Nat} (hr : r < 4) (ok : Bool) :
    (sample (sites d) r ok).check program.body.toArray = some (compiled d r ok) := by
  cases d <;> interval_cases r <;> cases ok <;> by_reduction

def valuation (n raw : Nat) : Valuation
  | 1 => slot n
  | 2 => phase n
  | 3 => raw
  | 4 => localAt 224 n
  | _ => 0

def repay (r n k : Nat) : Script :=
  .call k (.fence (.proxy (.sp .shared))) <|
  .call 0 (.fence (.restricted (.sharedCta true))) <|
  .call 2 (.peer (base r (Scheduler.word 224 n)) 0 (localAt 224 n)) <|
  .call 0 (arrive (localAt 224 n) 0) (.done 0)

def exchange (s : Sites) (r n raw : Nat) (ok : Bool) : Script :=
  .call 5 (.wait .acquire .cta (base r (Scheduler.word 208 n)) (phase n)) <|
  .call 2 (.load .weak (.sp .shared) 16 s.raw (base r (payload n)) raw) <|
  .call 0 (.status raw 64 ok) <|
    if ok then
      .call 4 (.field raw 64) <| .call 0 (.field raw 64) <|
      .call 0 (.field raw 64) (repay r n 0)
    else repay r n 7

theorem exact_steps (d : Client) {r : Nat} (hr : r < 4) (n raw : Nat) (ok : Bool) :
    script (valuation n raw) (compiled d r ok) = exchange (sites d) r n raw ok ∧
    (compiled d r ok).pc = (sites d).probe + 23 ∧
    values (valuation n raw) (compiled d r ok).fields = sampled (sites d) n ok := by
  cases d <;> interval_cases r <;> cases ok
  all_goals
    refine ⟨?_,rfl,rfl⟩
    have h : slot n = 0 ∨ slot n = 1 := by unfold slot; omega
    unfold exchange repay arrive payload valuation localAt Scheduler.word
    rcases h with h | h <;> simp only [h] <;> rfl

end Lachesis.Gemm.Reader
