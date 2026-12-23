import Proofs.Snapshot.Shared.Slice.Fragment
import Proofs.Snapshot.Shared.Slice.Infer

/-!
# Backward liveness and forward evaluation in a single pass

Inputs are inferred. Variable d+2 is the entry value of register d.
A new term is stored only at an assignment that contributes to an
observable. The executable analysis is untrusted. A client proves
both the fragment check and the assertions on the operands it needs.
-/

namespace Lachesis.Slice
open Flow Warp

private def shift {A : Type} (n : Nat) : Index A → Index A
  | .empty => .empty
  | .node k x l r => .node (n+k) x (shift n l) (shift n r)

def Fragment.infer (code : List Line) (a z : Nat) (out : List Nat)
    (obs : Nat → Line → List (Src Nat)) (cap : Valuation)
    (supplied : Supply := []) : Fragment := Id.run do
  let steps := ((code.drop a).take (z-a)).zipIdx a
  let mut uses : Index (List Nat) := shift a (Index.init (z-a+1) fun _ => [])
  uses := uses.set z out
  for ((g,i),p) in steps.reverse do
    let mut live := ((p+1) :: succs p g i).flatMap (uses.get · [])
    if let some (d,_) := supplied.lookup p then
      live := live.filter (· != d)
    else if let (none,.unpack _ ds a) := (g,i) then
      if ds.any live.contains then
        live := (live.filter (!ds.contains ·)) ++ a.reg?.toList
    else if let some (d,args) := inputs (g,i) then
      if live.contains d then
        live := (live.filter (· != d)) ++ args.filterMap Src.reg?
    live := live ++ (obs p (g,i)).filterMap Src.reg?
    uses := uses.set p live.eraseDups
  let live := uses.get a []
  uses := uses.set a (out.filter live.contains ++ live.filter (!out.contains ·))
  let mut b : Fragment := ⟨a,z,uses,.empty,supplied⟩
  for d in b.live a do
    b := { b with versions := b.versions.set d [(a,.var (d+2))] }
  for (l,p) in steps do
    if let some (d,t) := supplied.lookup p then
      b := { b with versions := b.versions.set d ((p+1,t) :: b.versions.get d []) }
    else if let (none,.unpack _ ds _) := l then
      if let some bank := (b.view p).unpack p l then
        for d in ds do
          if (b.live (p+1)).contains d then
            if let some (some t) := bank[d]? then
              b := { b with versions := b.versions.set d ((p+1,t) :: b.versions.get d []) }
    else if let some (d,_) := inputs l then
      if (b.live (p+1)).contains d then
        if let some (_,t) := (b.view p).produce cap p l then
          b := { b with versions := b.versions.set d ((p+1,t) :: b.versions.get d []) }
  return b

def extract (text : String) (a z : Nat) (out : List Nat)
    (obs : Nat → Line → List (Src Nat)) (cap : Valuation)
    (supplied : Supply := []) : Lean.Elab.Term.TermElabM Lean.Expr := do
  let .ok d := Front.decodeKernelText text | throwError "could not read kernel"
  let b := Fragment.infer d.body a z out obs cap supplied
  for (l,p) in ((d.body.drop a).take (z-a)).zipIdx a do
    unless b.test cap d.body.length p l do
      throwError "cannot derive {b.live (p+1)} at {p} from {b.live p}, result {repr ((b.view p).produce cap p l)}"
    unless (obs p l).all ((b.view p).available p) do
      throwError "missing operand at {p}"
  return Lean.toExpr b

end Lachesis.Slice
