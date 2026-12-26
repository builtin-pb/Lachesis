import Kernels.Adam.Output.Replay
import Kernels.Adam.Output.Sources
import Kernels.Adam.Output.Formula

/-!
# Checking the stores against the two arithmetic trees

The path checker verifies which loads and stores execute on each prefix. The origin checker then relates each store to the four loads for its own element and to launch scalars still live at the header.
-/

namespace Lachesis.Adam

set_option maxRecDepth 4096
open Front Flow

/-- Memory calls in tape order, with the index of each call in the path. -/
def calls (p : Path) : List (Nat × Call) :=
  p.log.zipIdx.filterMap fun ((_,c),j) => c.map (j,·)

def Transfer.call : Flow.Transfer → Option Call
  | .load sp k a _ => some ⟨.load sp k 1,[a]⟩
  | .store (.sp sp) k a => some ⟨.store sp k 1,[a]⟩
  | .store .. => none

def loadPos (p : Path) (i j : Nat) : Nat := ((calls p)[4*i+j]?.map Prod.fst).getD 0

def storePos (p : Path) (n i j : Nat) : Nat := ((calls p)[4*n+3*i+j]?.map Prod.fst).getD 0

/-- The element's four tensor words and the seven floating-point arguments. -/
inductive Operand
  | g | p | m | v | beta1 | beta2 | correction1 | correction2 | epsilon | rate | decay

def Operand.index : Operand → Nat
  | .g => 0
  | .p => 1
  | .m => 2
  | .v => 3
  | .beta1 => 4
  | .beta2 => 5
  | .correction1 => 6
  | .correction2 => 7
  | .epsilon => 8
  | .rate => 9
  | .decay => 11

def settingsExpr : Settings (Expr Operand) :=
  ⟨.input .beta1,.input .beta2,.input .correction1,.input .correction2,.input .epsilon,.input .rate,.input .decay⟩

def elementExpr : Element (Expr Operand) := ⟨⟨.input .p,.input .m,.input .v⟩,.input .g⟩

def argumentReg (mode j : Nat) : Nat :=
  (((live mode).find? (fun (_,v) => v == fpArg j)).map Prod.fst).getD 0

def leaf (mode : Nat) (code : List Flow.Line) (p : Path) (i : Nat) (a : Operand) : Origin :=
  let j := a.index
  if j < 4 then Origin.result code (loadPos p i j)
  else .source 0 (.reg (argumentReg mode j))

def outputExpr (mode j : Nat) : Expr Operand :=
  let u := expressions (mode != 0) settingsExpr elementExpr
  [u.p,u.m,u.v][j]?.getD .one

def storeMatches (code : List Flow.Line) (bs : Array Origin.Sources) (atStep : Nat) (expr : Origin) : Bool :=
  match code[atStep]?, bs[atStep]? with
  | some (_, .st .weak (.sp .global) 4 _ [src]), some bank =>
    decide (Origin.readList bank atStep src = expr)
  | _, _ => false

def entryPath (d : KDecoded) (mode : Nat) : Option Route :=
  Route.run (Segment.config (simplify enter) 0 (params mode)) d.body.toArray (loopPC mode) 44 0 initial

def entryOutputCheck (d : KDecoded) (mode : Nat) : Bool :=
  (entryPath d mode).any fun r =>
    let p := r.path
    decide ((calls p).map (some ∘ Prod.snd) = (params mode).map Transfer.call) &&
      header mode (.lit 0) r.next r.regs

def loopPath (d : KDecoded) (mode n : Nat) (again : Bool) : Option Route :=
  Route.run (Segment.config (simplify (tests n again)) 0 (tensors n)) d.body.toArray 393 172 (loopPC mode) (live mode)

def loopOutputCheck (d : KDecoded) (mode n : Nat) (again : Bool) : Bool :=
  (loopPath d mode n again).any fun r =>
    let p := r.path
    let code := pathCode d.body p
    let bs := Origin.sources code
    decide ((calls p).map (some ∘ Prod.snd) = (tensors n).map Transfer.call) &&
      finish mode again r.next r.regs &&
      (List.range n).all fun i => (List.range 3).all fun j =>
        storeMatches code bs (storePos p n i j) ((outputExpr mode j).origin (leaf mode code p i))

def outputsCheck (d : KDecoded) : Bool :=
  (List.range 2).all fun mode => entryOutputCheck d mode && (List.range 5).all fun n =>
    loopOutputCheck d mode n false && loopOutputCheck d mode n true

set_option maxHeartbeats 8000000 in
theorem decoded_outputs : outputsCheck text.program = true := by decide +kernel

theorem entryOutputCheck_ok {d : KDecoded} (hd : decodeKernelText text = .ok d)
    {mode : Nat} (hm : mode < 2) : entryOutputCheck d mode = true := by
  have h : outputsCheck d = true := Except.ok.inj (text.decoded.symm.trans hd) ▸ decoded_outputs
  exact (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h mode (List.mem_range.mpr hm))).1

theorem loopOutputCheck_ok {d : KDecoded} (hd : decodeKernelText text = .ok d)
    {mode n : Nat} (hm : mode < 2) (hn : n < 5) (again : Bool) :
    loopOutputCheck d mode n again = true := by
  have h : outputsCheck d = true := Except.ok.inj (text.decoded.symm.trans hd) ▸ decoded_outputs
  have h' := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (List.all_eq_true.mp h mode (List.mem_range.mpr hm))).2 n (List.mem_range.mpr hn)
  cases again
  · exact (Bool.and_eq_true_iff.mp h').1
  · exact (Bool.and_eq_true_iff.mp h').2

#print axioms decoded_outputs
#print axioms entryOutputCheck_ok
#print axioms loopOutputCheck_ok

end Lachesis.Adam
