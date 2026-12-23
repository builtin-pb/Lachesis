import Front.Prog
import Lean

/-!
# Constructor terms for the front end

Only propose data. The theorem linking a term to the original string
must be checked independently. In particular quoting a successful
decode proves nothing about this decode.
-/

namespace Lachesis.TextProof

open Lean Front

/-- A format has proof fields. Refer to the model constants for all
formats supported by the reader. -/
instance : ToExpr Float.Fmt where
  toTypeExpr := mkConst ``Float.Fmt
  toExpr f := mkConst <|
    if f = Float.f32 then ``Float.f32
    else if f = Float.f16 then ``Float.f16
    else if f = Float.bf16 then ``Float.bf16
    else if f = Float.f64 then ``Float.f64
    else if f = Float.tf32 then ``Float.tf32
    else if f = Float.e4m3 then ``Float.e4m3
    else if f = Float.e5m2 then ``Float.e5m2
    else if f = Float.e2m1 then ``Float.e2m1
    else if f = Float.e2m3 then ``Float.e2m3
    else if f = Float.e3m2 then ``Float.e3m2
    else panic! "unsupported format in literal"

deriving instance ToExpr for Float.Arith
deriving instance ToExpr for Float.Mode
deriving instance ToExpr for Float.Fn
deriving instance ToExpr for Float.Rel
deriving instance ToExpr for Float.Scale
deriving instance ToExpr for FOrd
deriving instance ToExpr for Space
deriving instance ToExpr for Win
deriving instance ToExpr for Scope
deriving instance ToExpr for Rd
deriving instance ToExpr for Wr
deriving instance ToExpr for Strength
deriving instance ToExpr for Restrict
deriving instance ToExpr for Fence
deriving instance ToExpr for AsyncWait
deriving instance ToExpr for TcShape
deriving instance ToExpr for CpShape
deriving instance ToExpr for MmaKind
deriving instance ToExpr for Numerics.Elt
deriving instance ToExpr for ShflMode
deriving instance ToExpr for VoteMode
deriving instance ToExpr for Src
deriving instance ToExpr for Cmp
deriving instance ToExpr for CvtSrc
deriving instance ToExpr for AluOp
deriving instance ToExpr for BarForm
deriving instance ToExpr for AtomOp
deriving instance ToExpr for Phase
deriving instance ToExpr for Span
deriving instance ToExpr for MapField
set_option maxHeartbeats 1400000 in
deriving instance ToExpr for Instr

deriving instance ToExpr for PTX.Dim3
deriving instance ToExpr for PTX.SReg
deriving instance ToExpr for PTX.EntryDir
deriving instance ToExpr for Var
deriving instance ToExpr for Vars
deriving instance ToExpr for Warned
deriving instance ToExpr for KDecoded

def literal (s : String) : Elab.Term.TermElabM Expr := do
  match decodeKernelText s with
  | .ok d => return toExpr d
  | .error msg => throwError "front end refused the proposed literal: {msg}"

end Lachesis.TextProof
