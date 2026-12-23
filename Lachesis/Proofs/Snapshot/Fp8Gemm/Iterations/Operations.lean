import Proofs.Snapshot.Fp8Gemm.Iterations.MmaLocation

/-! # The four multiply sites and their descriptor words -/
namespace Lachesis.Gemm.Iterations
open Front Project Flow Scheduler Reader

variable {a b : Nat}
  {x : Actor} {n i j : Nat}

open Prologue
namespace Mma

/-- The destinations and accumulator guards are immaterial to the
source words. We keep them in the site equation. -/
structure Product where
  pc : Nat
  ra : Nat
  rb : Nat
  desc : Nat
  mask : Nat
  cond : Nat

def product (j : Fin 4) : Product := match j.val with
  | 0 => ⟨928,777,774,778,779,780⟩
  | 1 => ⟨947,794,790,795,797,798⟩
  | 2 => ⟨966,812,808,813,815,816⟩
  | _ => ⟨985,830,827,831,833,834⟩

def Product.reads (x : Product) : List (Src Nat) := [.reg x.ra,.reg x.rb,.reg x.desc]

def Product.instr (x : Product) : Instr Nat :=
  .mma .f8f6f4 (.reg 742) 0 (.reg x.ra) none (.reg x.rb) (.reg x.desc)
    (List.replicate 8 (.reg x.mask)) none (.reg x.cond)

def wordA (s j : Nat) : Nat := descA + 1024*s + 2*j
def wordB (s j : Nat) : Nat := descB + 512*s + 2*j

def code : Nat := 270532624

set_option maxRecDepth 64000
set_option maxHeartbeats 5200000

theorem lines : ∀ j, program.body[(product j).pc]? = some (none,(product j).instr) ∧
    Slice.Fragment.once program.body (product j).pc ∧ 901 < (product j).pc ∧ (product j).pc < 997 := by
  decide +kernel

private theorem sites : program.body.zipIdx.all (fun ((_,o),p) =>
    !(o matches .mma ..) || (List.finRange 4).any fun j => (product j).pc == p) := by by_reduction

theorem position {p : Nat} {g d o a aT b i ms sc en kind}
    (atP : program.body[p]? = some (g,.mma kind d o a aT b i ms sc en)) :
    ∃ j, (product j).pc = p := by
  have yes := List.all_eq_true.mp sites (_,p) (List.mk_mem_zipIdx_iff_getElem?.mpr atP)
  change (List.finRange 4).any _ = true at yes
  obtain ⟨j,_,good⟩ := List.any_eq_true.mp yes
  exact ⟨j,beq_iff_eq.mp good⟩

private theorem slots : ∀ (j : Fin 4) (s : Fin 8),
    body.operands (argValues 0 0 0 s false) (product j).pc (product j).reads =
      some [wordA s j,wordB s j,code] := by decide +kernel

theorem operands (rank tid n : Nat) (pick : Bool) (j : Fin 4) :
    body.operands (args rank tid n pick) (product j).pc (product j).reads =
      some [wordA (n%8) j,wordB (n%8) j,code] := by
  refine Eq.trans (Slice.Fragment.agree (ν:=argValues 0 0 0 (n%8) false) ?_) (slots j ⟨n%8,by omega⟩)
  fin_cases j <;> by_reduction

end Mma

end Lachesis.Gemm.Iterations
