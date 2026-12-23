import Proofs.Snapshot.Shared.Slice.Check

/-!
# Proposing an invariant from an observation

Run a backward liveness analysis with all control transfers included,
then evaluate live definitions symbolically. A seed can name a register
that changes at a join. Preserve the tighter bound of a literal seed
within its initial straight-line block. None of the search, choice of
seeds, or convergence of the sweeps is needed by `Table.invariant`.
-/

namespace Lachesis.Slice

open Flow Warp

deriving instance Lean.ToExpr for Table

structure Request where
  observe : Nat → Line → List (Src Nat)
  seed : Nat → Option Term
  cap : Valuation
  sweeps : Nat := 8

def inputs : Line → Option (Nat × List (Src Nat))
  | (none, .alu _ d args) => some (d,args)
  | (some (r,_), .alu _ d args) => some (d,.reg d :: .reg r :: args)
  | (none, .mapa d a r) => some (d,[a,r])
  | _ => none

private def sweep (b : Table) (req : Request) (supplied : Supply) (code : List Line) : Table := Id.run do
  let mut t := b
  for ((g,i),p) in code.zipIdx.reverse do
    let mut regs := ((p+1) :: succs p g i).flatMap t.live
    if let some (d,_) := supplied.lookup p then
      regs := regs.filter (· != d)
    else if let some (d,args) := inputs (g,i) then
      if regs.contains d then
        regs := (regs.filter (· != d)) ++ args.filterMap Src.reg?
    regs := regs ++ (req.observe p (g,i)).filterMap Src.reg?
    t := { t with uses := t.uses.set p regs.eraseDups }
  return t

private def targets (code : List Line) : List Nat :=
  code.zipIdx.flatMap fun ((g,i),p) => if isBranch i then succs p g i else []

def Request.infer (req : Request) (code : List Line) (supplied : Supply := []) : Table := Id.run do
  let n := code.length
  let size := 1 + (code.flatMap (fun l => Instr.dsts l.2 ++
    (inputs l).toList.flatMap (fun a => a.2.filterMap Src.reg?))).foldl max 1
  let mut b : Table := {
    forms := Index.init size fun d => (req.seed d).getD (.lit 0)
    uses := Index.init n fun _ => []
    limits := Index.init n fun _ => [] }
  for _ in [:req.sweeps] do
    let z := sweep b req supplied code
    if z.uses == b.uses then break
    b := z
  let ts := targets code
  let mut facts : List (Nat × Nat) := []
  for (l,p) in code.zipIdx do
    if ts.contains p then facts := []
    b := { b with limits := b.limits.set p facts }
    if let some (d,_) := inputs l then
      if (b.live (p+1)).contains d then
        if let some (_,t) := (supplied.lookup p).or (b.produce req.cap p l) then
          match req.seed d with
          | none => b := { b with forms := b.forms.set d t }
          | some (.var k) =>
            facts := facts.filter (fun a => a.1 != k)
            if let .lit n := t then facts := (k,n+1) :: facts
          | _ => pure ()
  return b

def propose (text : String) (req : Request) (supplied : Supply := []) : Lean.Elab.Term.TermElabM Lean.Expr := do
  let .ok d := Front.decodeKernelText text | throwError "could not read kernel"
  let b := req.infer d.body supplied
  for ((g,i),p) in d.body.zipIdx do
    unless b.line req.cap p g i supplied do
      throwError "unproved definition at {p}, live {b.live p} to {b.live (p+1)}, result {repr (b.produce req.cap p (g,i))}"
    unless (req.observe p (g,i)).all (b.available p) do
      throwError "missing operand at {p}"
  return Lean.toExpr b

end Lachesis.Slice
