import Proofs.Snapshot.Fp8Gemm.Iterations.Residue

/-! # Exact word addresses at each observed transfer and arrival -/
namespace Lachesis.Gemm.Iterations
open Front Project Flow Scheduler Reader

variable {k : Nat}

open Prologue
namespace Load

namespace Part
set_option maxRecDepth 64000
set_option maxHeartbeats 1200000

def poll (p : Part) : List (Src Nat) :=
  [.disp (p.barrier+1) 32 0,.reg 340,.reg (p.barrier+2)]
def arrive (p : Part) : List (Src Nat) :=
  [.disp p.barrier 32 0,.imm 1,.reg (p.barrier+4)]
def signal (p : Part) : List (Src Nat) := [.disp p.syncReg 32 0]

variable (p : Part) (rank tid index : Nat) (pay pick : Bool)
local notation "B" => Part.slice p
local notation "ρ" => args rank tid index pay pick

variable (small : rank < 4)
include small

theorem pollAt : (B).operands ρ p.waitAt p.poll =
    some [base rank (64+8*(index%8)),sent index,10000000] := by
  refine Slice.Fragment.operands_of_capture
    (terms := [empty rank (index%8),.lit (sent index),.lit 10000000]) ?_ ?_
  · cases p <;> by_reduction
  exact congrArg (fun z => [z,sent index,10000000]) (words ⟨rank,small⟩ ⟨index%8,by omega⟩).2.1

theorem arriveAt : (B).operands ρ p.armAt p.arrive =
    some [base rank (8*(index%8)),1,49152] := by
  refine Slice.Fragment.operands_of_capture
    (terms := [fresh rank (index%8),.lit 1,.lit 49152]) ?_ ?_
  · cases p <;> by_reduction
  exact congrArg (fun z => [z,1,49152]) (words ⟨rank,small⟩ ⟨index%8,by omega⟩).1

theorem on (d : Traffic.Input) : (B).operands ρ (p.copy rank d) p.signal =
    some [base (rank/2*2) (8*(index%8))] := by
  refine Slice.Fragment.operands_of_capture
    (terms := [pair rank (index%8)]) ?_ ?_
  · unfold args copy
    rcases Nat.mod_two_eq_zero_or_one rank with e|e <;> rw [e] <;> clear e small <;>
      rcases d with k|_ <;> (try fin_cases k) <;> cases p <;> by_reduction
  exact congrArg (fun z => [z]) (words ⟨rank,small⟩ ⟨index%8,by omega⟩).2.2

end Part

end Load

end Lachesis.Gemm.Iterations
