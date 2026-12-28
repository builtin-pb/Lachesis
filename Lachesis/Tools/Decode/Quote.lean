import Front.Prog
import Lean.Elab.Deriving.ToExpr

/-!
# Constructor terms for the front end

The front end's data and Lean's own as terms. They only propose: a constant built of them is checked by the kernel.
-/

namespace Lachesis.Shape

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
deriving instance ToExpr for Reduction
deriving instance ToExpr for MultiOp
set_option maxHeartbeats 1400000 in
deriving instance ToExpr for Instr

deriving instance ToExpr for PTX.Dim3
deriving instance ToExpr for PTX.SReg
deriving instance ToExpr for PTX.EntryDir
deriving instance ToExpr for PTX.Target
deriving instance ToExpr for Var
deriving instance ToExpr for Vars
deriving instance ToExpr for Warned
deriving instance ToExpr for KDecoded
deriving instance ToExpr for Tok
deriving instance ToExpr for PTX.Ty
deriving instance ToExpr for Front.Item
deriving instance ToExpr for Decl
deriving instance ToExpr for Opd
deriving instance ToExpr for Stmt
deriving instance ToExpr for BItem
deriving instance ToExpr for Front.Top
deriving instance ToExpr for Front.Bind
deriving instance ToExpr for Out

/-! ## Terms -/

def natE := mkConst ``Nat
def nat (n : Nat) : Expr := mkRawNatLit n
def boolTrue : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)
def boolFalse : Expr := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``false)
def eqE (ty a b : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) ty a b
def reflE (ty a : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [1]) ty a
def prodE (a b : Expr) : Expr := mkApp2 (mkConst ``Prod [0,0]) a b
def pairE (a b x y : Expr) : Expr := mkApp4 (mkConst ``Prod.mk [0,0]) a b x y
def okE (ty v : Expr) : Expr := mkApp3 (mkConst ``Except.ok [0,0]) (mkConst ``String) ty v
def someE (ty v : Expr) : Expr := mkApp2 (mkConst ``Option.some [0]) ty v
def optE (ty : Expr) : Option Expr → Expr := (·.elim (mkApp (mkConst ``Option.none [0]) ty) (someE ty))
def consE (ty x l : Expr) : Expr := mkApp3 (mkConst ``List.cons [0]) ty x l
def listE (ty : Expr) (xs : List Expr) : Expr := xs.foldr (consE ty) (mkApp (mkConst ``List.nil [0]) ty)
/-- `a ++ b`. -/
def appendE (ty a b : Expr) : Expr :=
  let l := mkApp (mkConst ``List [0]) ty
  mkApp6 (mkConst ``HAppend.hAppend [0,0,0]) l l l (mkApp2 (mkConst ``instHAppendOfAppend [0]) l (mkApp (mkConst ``List.instAppend [0]) ty)) a b
/-- `x₁ ++ (x₂ ++ … ++ [])`. -/
def chainE (ty : Expr) (xs : List Expr) : Expr := xs.foldr (appendE ty) (listE ty [])

end Lachesis.Shape
