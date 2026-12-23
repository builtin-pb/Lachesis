import Proofs.Snapshot.Fp4Gemm.Track

/-! # The calls of the kernel, each once

`forms rank w` lists the calls that the threads of one kind make, each line once with its operands as terms. -/
namespace Lachesis.Fp4
open Lean Front Static Project Lachesis.TextProof

/-- All that a role's legs log, and which of the legs sit in the tape. -/
def Legs.logs (g : Legs) : List Leg := [g.head,g.before,g.more,g.early,g.final,g.after,g.last,g.tail]

def Legs.calls (g : Legs) : List (Nat × Instr Flow.Term) :=
  g.logs.flatMap fun l => l.log.filterMap fun a => a.op.map (a.pc,·)

def gather (rank w : Nat) : Elab.Term.TermElabM Expr := do
  let .ok d := decodeKernelText text | throwError "the text does not decode"
  let code := d.body.toArray
  let mut all := #[]
  for win in [true,false] do
    let r : Role := ⟨rank,w,win⟩
    let some o := outs code (live code) r | throwError "no registers"
    let some g := derive (code[·]?) r o | throwError "no legs"
    for x in g.calls do unless all.contains x do all := all.push x
  return toExpr (all.toList.mergeSort fun a b => a.1 ≤ b.1)

noncomputable def forms00 : List (Nat × Instr Flow.Term) := by_elab gather 0 0
noncomputable def forms01 : List (Nat × Instr Flow.Term) := by_elab gather 0 1
noncomputable def forms04 : List (Nat × Instr Flow.Term) := by_elab gather 0 4
noncomputable def forms05 : List (Nat × Instr Flow.Term) := by_elab gather 0 5
noncomputable def forms10 : List (Nat × Instr Flow.Term) := by_elab gather 1 0
noncomputable def forms11 : List (Nat × Instr Flow.Term) := by_elab gather 1 1
noncomputable def forms14 : List (Nat × Instr Flow.Term) := by_elab gather 1 4
noncomputable def forms15 : List (Nat × Instr Flow.Term) := by_elab gather 1 5

noncomputable def forms (rank w : Nat) : List (Nat × Instr Flow.Term) := match rank, w with
  | 0, 0 => forms00
  | 0, 1 => forms01
  | 0, 4 => forms04
  | 0, _ => forms05
  | _, 0 => forms10
  | _, 1 => forms11
  | _, 4 => forms14
  | _, _ => forms15

set_option maxRecDepth 100000 in
theorem Role.Ok.formed {r : Role} (ok : r.Ok) : (r.legs.calls.all (forms r.rank r.w).contains) = true := by
  refine Role.Ok.each (P := fun r => (r.legs.calls.all (forms r.rank r.w).contains) = true) ?_ ok
  simp only [List.forall_mem_cons,List.not_mem_nil,false_implies,implies_true,and_true]
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_⟩ <;> intro win <;> cases win <;> by_reduction

end Lachesis.Fp4
