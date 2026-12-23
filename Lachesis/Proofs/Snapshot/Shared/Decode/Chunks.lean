import Proofs.Snapshot.Shared.Decode.Scope

/-!
# Segment certificates for a whole entry

The elaborator proposes states and lists. Each reduction checks one
change of state. The composition theorem checks that the output of
one segment is the input to the next. The two end checks compare the
input with the actual parser result and the output, after resolving
names, with the body submitted to the assembler.
-/

namespace Lachesis.TextProof.Reader

open Lean Meta Front

private def save (name : Lean.Name) (type value : Expr) : MetaM Expr := do
  addDecl (.defnDecl {name, levelParams := [], type, value, hints := .regular 1, safety := .safe })
  return mkConst name

private def certify (name : Lean.Name) (d s t xs value : Expr) : MetaM Expr := do
  let type := mkApp4 (mkConst ``Segment) d s t xs
  addDecl (.thmDecl {name, levelParams := [], type, value})
  return mkConst name

private structure Piece where
  before : Expr
  after : Expr
  items : Expr
  proof : Expr

private def leaf (label : Lean.Name) (d s : Expr) (bs : List BItem) (out : Context) : MetaM Piece := do
  let t ← save (label ++ `state) (mkConst ``Context) (toExpr out)
  let xs ← save (label ++ `items) (toTypeExpr (List BItem)) (toExpr bs)
  let reduced ← mkEqRefl (mkApp2 (mkConst ``some [0]) (mkConst ``Context) t)
  let h ← certify (label ++ `read) d s t xs (mkApp5 (mkConst ``checked) d s t xs reduced)
  return ⟨s,t,xs,h⟩

private def dictExpr (t : Dictionary) : Expr :=
  let nat := mkConst ``Nat
  let family := mkLambda `_ .default nat (mkConst ``Frame)
  match t with
  | .leaf => mkApp2 (mkConst ``Std.DTreeMap.Internal.Impl.leaf [0,0]) nat family
  | .inner n k v l r => mkAppN (mkConst ``Std.DTreeMap.Internal.Impl.inner [0,0])
      #[nat,family,toExpr n,toExpr k,toExpr v,dictExpr l,dictExpr r]

private instance : ToExpr Dictionary where
  toTypeExpr := mkConst ``Dictionary
  toExpr := dictExpr

private def makeDirectory (name : Lean.Name) (fs : List Frame) : MetaM Unit := do
  let outer ← save (name ++ `frames) (toTypeExpr (List Frame)) (toExpr fs)
  let dict ← save (name ++ `directory) (toTypeExpr (List Dictionary)) (toExpr (fs.map directory))
  let type ← mkEq (← mkAppM ``List.map #[mkConst ``directory,outer]) dict
  let valid := name ++ `directory_ok
  addDecl (.thmDecl {name := valid,levelParams := [],type,value := ← mkEqRefl dict})

private def snapshot (depth : Nat) (name : Lean.Name) (s : Context) : MetaM Expr := do
  let fs := s.1.1.take (s.1.1.length - depth)
  let reduced : Context := ((fs,s.1.2),s.2)
  save name (mkConst ``Context) (toExpr reduced)

private def join (label : Lean.Name) (d : Expr) (p q : Piece) : MetaM Piece := do
  let xs ← save (label ++ `items) (toTypeExpr (List BItem)) (← mkAppM ``List.append #[p.items,q.items])
  let h ← certify (label ++ `read) d p.before q.after xs
    (mkAppN (mkConst ``Segment.join) #[d,p.before,p.after,q.after,p.items,q.items,p.proof,q.proof])
  return ⟨p.before,q.after,xs,h⟩

private def tree (root : Lean.Name) (d : Expr) (pieces : Array Piece) (lo n : Nat) :
    Nat → MetaM Piece
  | 0 => throwError "too many segments"
  | depth+1 => do
    if n ≤ 1 then
      let some p := pieces[lo]? | throwError "empty body"
      return p
    let i := n/2
    let left ← tree root d pieces lo i depth
    let right ← tree root d pieces (lo+i) (n-i) depth
    join (root ++ `join |>.num depth |>.num lo) d left right

/-- The directory stays valid in nested scopes. An additional
declaration in the outer scope changes it. Check those declarations
with the complete frame and use the extended directory afterwards. -/
private def fragments (xs : List BItem) (size : Nat) : Array (Bool × List BItem) := Id.run do
  let mut out : Array (Bool × List BItem) := #[]
  let mut current : Array BItem := #[]
  let mut extend := false
  let mut depth := 0
  for x in xs do
    let update := depth == 0 && (x matches .decl _)
    if !current.isEmpty && (current.size ≥ size || update != extend) then
      out := out.push (extend,current.toList)
      current := #[]
    current := current.push x
    extend := update
    match x with
    | .«open» => depth := depth+1
    | .close => depth := depth-1
    | _ => pure ()
  if !current.isEmpty then out := out.push (extend,current.toList)
  return out

/-- The decode a proposal is checked against. A plain decode declares its shared variables in the module. -/
private def outline (program : Lean.Name) : MetaM Expr := do
  let d := mkConst program
  if (← inferType d).isConstOf ``KDecoded then return mkApp2 (mkConst ``Outline.mk) d (toExpr 0)
  return d

/-- Record the boundaries as data. The starting scope and the declaration
segment are checked once, even when several modules check the statements. -/
def propose (name program : Lean.Name) (source : String) (size : Nat) (inner : Nat := 0) :
    MetaM Unit := do
  if size == 0 then throwError "zero segment size"
  let .ok d := decodeKernelText source | throwError "decoder rejected the proposal"
  let d : Outline := ⟨d,inner⟩
  let some ts := lex source | throwError "lexer rejected text"
  let .ok raw := targetsOf (ts.drop 3) | throwError "invalid header"
  let .ok items := topsOf raw | throwError "parser rejected text"
  let bs := statements items
  let root ← outline program
  let pre := bs.takeWhile (fun | .decl _ => true | _ => false)
  let some top := advance d pre (initial d) | throwError "invalid declarations"
  discard <| leaf (name ++ `header) root (mkApp (mkConst ``initial) root) pre top
  makeDirectory name top.1.1
  let depth := top.1.1.length
  discard <| snapshot depth (name ++ `start) top
  let mut s := top
  let pieces := fragments (bs.drop pre.length) size
  for (extend,here) in pieces, i in [:pieces.size] do
    let some out := advance d here s | throwError "incomplete traversal at segment {i}"
    let label := name ++ `block |>.num i
    if extend then makeDirectory label out.1.1
    discard <| snapshot depth (label ++ `state) out
    discard <| save (label ++ `items) (toTypeExpr (List BItem)) (toExpr here)
    s := out

private def parts (name : Lean.Name) : MetaM Nat := do
  let e ← getEnv
  let mut count := 0
  while e.contains ((name ++ `block |>.num count) ++ `items) do
    count := count+1
  if count == 0 then throwError "no statements recorded in {name}"
  return count

/-- Each proof compares one independently proposed final state with the
reduction from the preceding state. Interleaving the checks distributes
the longer name tables across all modules. -/
def verify (name program : Lean.Name) (index total : Nat) : MetaM Unit := do
  unless index < total do throwError "invalid group"
  let d ← outline program
  let e ← getEnv
  let mut scope := name
  let mut s := mkConst (name ++ `start)
  for i in [0:← parts name] do
    let label := name ++ `block |>.num i
    let xs := mkConst (label ++ `items)
    let t := mkConst (label ++ `state)
    let extend := e.contains (label ++ `frames)
    let newScope := if extend then label else scope
    if i%total == index then
      let outer := mkConst (scope ++ `frames)
      let before := mkApp2 (mkConst ``outside) outer s
      let after := mkApp2 (mkConst ``outside) (mkConst (newScope ++ `frames)) t
      let eq ← mkEqRefl (mkApp2 (mkConst ``some [0]) (mkConst ``Context) (if extend then after else t))
      let value := if extend then mkApp5 (mkConst ``checked) d before after xs eq else
        mkAppN (mkConst ``inScope) #[d,outer,mkConst (scope ++ `directory),xs,s,t,
          mkConst (scope ++ `directory_ok),eq]
      discard <| certify (label ++ `read) d before after xs value
    scope := newScope
    s := t

private def piece (label : Lean.Name) : MetaM Piece := do
  let decl ← getConstInfo (label ++ `read)
  let args := decl.type.getAppArgs
  unless decl.type.isAppOfArity ``Segment 4 do throwError "unrecognized segment {label}"
  return ⟨args[1]!,args[2]!,args[3]!,mkConst decl.name⟩

/-- The join checks consecutive endpoints and the complete statement list.
Omitting a segment proof leaves a missing declaration here. -/
def combine (name program : Lean.Name) : MetaM Unit := do
  let root ← outline program
  let mut pieces := #[← piece (name ++ `header)]
  for i in [0:← parts name] do
    pieces := pieces.push (← piece (name ++ `block |>.num i))
  let p ← tree name root pieces 0 pieces.size 32
  let xs ← save (name ++ `items) (toTypeExpr (List BItem)) p.items
  let t ← save (name ++ `state) (mkConst ``Context) p.after
  discard <| certify (name ++ `verified) root p.before t xs p.proof

def chunks (name program : Lean.Name) (source : String) (size : Nat) (inner : Nat := 0) : MetaM Unit := do
  propose name program source size inner
  verify name program 0 1
  combine name program

end Lachesis.TextProof.Reader
