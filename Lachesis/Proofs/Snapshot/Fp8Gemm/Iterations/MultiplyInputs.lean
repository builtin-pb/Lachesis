import Proofs.Snapshot.Fp8Gemm.Iterations.Multiply

/-! # The four multiplies and the commit share the same winner -/
namespace Lachesis.Gemm.Iterations
open Front Project Flow Scheduler Reader

variable {ℓ : KLaunch}
  {t : Thread ℓ} {r : Fin 4}
  {n : Nat}

open Prologue
namespace Mma

def argValues (r t flag stage : Nat) (pick : Bool) := bindInputs r t pick fun d =>
  if d = 688 then descA else if d = 693 then descB else
  if d = 700 then descA % 2^32 else if d = 702 then descB % 2^32 else
  if d = 718 then flag else if d = 752 then stage else 0

def args (r t n : Nat) := argValues r t (ready n) (n%8)

def inputs (n : Nat) : Values :=
  constants ++ [(752,some (n%8)),(718,some (ready n)),(753,some 0)]

variable (rank tid index : Nat) (pick : Bool)
local notation "ρ" => args rank tid index pick

set_option maxRecDepth 64000
set_option maxHeartbeats 5000000

private theorem entry (f : Valuation) :
    body.regs body.first f =
      [(688,some (f 690)),(693,some (f 695)),(700,some (f 702)),(702,some (f 704)),
       (752,some (f 754)),(718,some (f 720)),(753,some (f 755))] := by by_reduction

private theorem params_eq :
    [(688,some (ρ 690)),(693,some (ρ 695)),(700,some (ρ 702)),(702,some (ρ 704)),
     (752,some (ρ 754)),(718,some (ρ 720)),(753,some (ρ 755))] = inputs index := by
  simp [inputs,constants,args,argValues,bindInputs]

theorem initial : body.regs body.first ρ = inputs index :=
  (entry ρ).trans (params_eq rank tid index pick)

theorem waiting : body.required program.body ρ 900 := by by_reduction

theorem issues :
    body.guardAt program.body ρ 921 929 928 pick ∧
    body.guardAt program.body ρ 937 948 947 pick ∧
    body.guardAt program.body ρ 956 967 966 pick ∧
    body.guardAt program.body ρ 977 986 985 pick ∧
    body.guardAt program.body ρ 996 998 997 pick := by
  simp only [← Bool.and_eq_true]
  cases pick <;> by_reduction

open Load.Part

variable (small : rank < 4)
include small

theorem waitAt : body.operands ρ 900 [.disp 756 32 0,.reg 718,.reg 757] =
    some [base rank (8*(index%8)),ready index,10000000] := by
  refine Slice.Fragment.operands_of_capture
    (terms := [fresh rank (index%8),.lit (ready index),.lit 10000000]) ?_ ?_
  · by_reduction
  exact congrArg (fun z => [z,ready index,10000000]) (words ⟨rank,small⟩ ⟨index%8,by omega⟩).1

theorem commitAt : body.operands ρ 997 [.disp 841 32 0] =
    some [base rank (64+8*(index%8))] := by
  refine Slice.Fragment.operands_of_capture
    (terms := [empty rank (index%8)]) ?_ ?_
  · by_reduction
  exact congrArg (fun z => [z]) (words ⟨rank,small⟩ ⟨index%8,by omega⟩).2.1

end Mma

end Lachesis.Gemm.Iterations
