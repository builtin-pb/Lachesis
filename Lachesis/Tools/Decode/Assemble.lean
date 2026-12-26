import Tools.Decode.Code
import Tools.Decode.Facts
/-! # Assembling a body: the walk of `Code.lean`, run by the kernel a chunk at a time -/
namespace Lachesis.Assembly
open Lean Meta Front Shape

/-- What `assemble` proves: `thm : codeOf [⟨code.toArray, labels, tables⟩] = .ok ((List.range lines).map line, [0])`. -/
structure Assembled where
  line : Lean.Name
  lines : Nat
  thm : Lean.Name

/-- `leaf lo` to `leaf (hi - 1)` joined in a balanced tree; `node lo m hi` joins the halves. -/
private partial def balanced {γ : Type} [Inhabited γ] (leaf : Nat → γ) (node : Nat → Nat → Nat → γ → γ → γ) (lo hi : Nat) : γ :=
  if hi ≤ lo + 1 then leaf lo else
    let m := (lo + hi) / 2
    node lo m hi (balanced leaf node lo m) (balanced leaf node m hi)

/-- **The assembled body** `b`, its statements given by the constants `chunks`, explicit lists, its labels and tables by the
constants `labels` and `tables`. -/
def assemble (name : Lean.Name) (chunks : Array Lean.Name) (labels tables : Lean.Name) (b : Body) : P Assembled := do
  let size := b.code.size
  let .ok (ls, pos) := bodyLines b.code b.labels | throwError "the body's lines"
  -- what the walk asks of the labels, compiled and as terms
  let table := Std.HashMap.ofList b.labels
  let stmts := b.labels.toArray.map (·.2)
  let keys := (b.labels.map (·.1) ++ b.tables.map (·.1)).toArray.map bytesKey
  let sorted := keys.zipIdx.qsort (·.1 < ·.1)
  let marks := (stmts.push 0).qsort (· < ·)
  let first := fun q => pos.getD q ls.length
  let back := b.code.toList.zipIdx.filterMap fun ((_, o), pc) => match o with
    | .bra l => table[l]?.filter (· ≤ pc)
    | _ => none
  let K ← tabulate "keys" natE (nat <| keys.getD · 0) keys.size
  let S ← tabulate "stmts" natE (nat <| stmts.getD · 0) stmts.size
  let ix ← tabulate "place" natE (nat <| sorted.getD · (0, 0) |>.2) sorted.size (sorted.getD · (0, 0) |>.1)
  let P ← tabulate "first" natE (nat <| first marks[·]!) marks.size (marks[·]!)
  let A : Asks := { look := (table[·]?), tables := b.tables, labelled := mask stmts.toList, heads := mask back.eraseDups, size, first }
  let AE := mkAppN (mkConst ``Asks.mk)
    #[mkApp4 (mkConst ``look) ix K S (nat stmts.size), mkConst tables, nat A.labelled, nat A.heads, nat size, P]
  -- the walk's state before each chunk and after it, and the chunk's lines
  let mut states := #[(0, 0, 0)]
  let mut trees := #[]
  for c in chunks do
    let some (_, l) := (← getConstInfo c).value?.bind (·.listLit?) | throwError "{c} is no explicit list"
    let (skip, pc, n) := states.back!
    let pc' := pc + l.length
    let some (out, state) := run A (b.code[·]?) (b.code.extract pc' size).toList
      (fun out skip pc n => some (out, skip, pc, n)) (b.code.extract pc pc').toList [] skip pc n | throwError "the walk stops in {c}"
    let leaves := out.toArray.reverse.map fun x => mkApp (mkConst ``Tr.leaf) (toExpr x)
    trees := trees.push <| ← define "lines" (mkConst ``Tr) <|
      balanced (leaves.getD · (mkConst ``Tr.nil)) (fun _ m _ => mkApp3 (mkConst ``Tr.node) (nat (n + m))) 0 leaves.size
    states := states.push state
  let k := chunks.size
  let st := states.map fun (skip, pc, n) => #[nat skip, nat pc, nat n]
  -- each chunk's walk, before the rest of the statements, and all of them joined
  let rest := (List.range (k + 1)).toArray.map fun j => chainE (toTypeExpr Stm) ((chunks.toList.drop j).map mkConst)
  let mut walks := #[]
  for h : j in [0:k] do
    let walk := mkAppN (mkConst ``Walks.piece) (#[AE, mkConst chunks[j], rest[j + 1]!] ++ st[j]! ++ st[j + 1]! ++ #[trees[j]!])
    let .forallE _ type _ _ ← inferType walk | throwError "Walks.piece"
    let h ← prove "walk" type (← forallTelescope type fun xs e => do mkLambdaFVars xs (← mkEqRefl e.appArg!))
    walks := walks.push (mkApp walk h)
  let (T, walk) := balanced (γ := Expr × Expr)
    (fun j => ((trees[j]?).getD (mkConst ``Tr.nil), (walks[j]?).getD (mkAppN (mkConst ``Walks.nil) (#[AE, rest[k]!] ++ st[k]!))))
    (fun lo m hi (t, p) (t', p') =>
      let cut := nat states[m]!.2.2
      (mkApp3 (mkConst ``Tr.node) cut t t', mkAppN (mkConst ``Walks.trans) <|
        #[AE, rest[lo]!, rest[m]!, rest[hi]!] ++ st[lo]! ++ st[m]! ++ st[hi]! ++ #[t, t', cut, p, p'])) 0 k
  let T ← define "lines" (mkConst ``Tr) T
  let r : Assembled := { line := name ++ `line, lines := ls.length + 1, thm := name ++ `assembled }
  let exit := mkApp (mkConst ``Tr.leaf) (toExpr ((none, .exit) : GI))
  let (lineT, line) := (.forallE `q natE (toTypeExpr GI) .default, mkApp (mkConst ``Tr.line) (mkApp3 (mkConst ``Tr.node) (nat ls.length) T exit))
  addDecl (.defnDecl { name := r.line, levelParams := [], type := lineT, value := line, hints := .abbrev, safety := .safe })
  let proof := mkAppN (mkConst ``codeOf_ok) <| #[rest[0]!, mkConst labels, mkConst tables, ix, K, S, P, nat stmts.size, nat keys.size,
    nat A.labelled, nat A.heads, nat size, nat ls.length, T, mkConst r.line, walk] ++ Array.replicate 6 boolTrue ++ #[reflE lineT line]
  addDecl (.thmDecl { name := r.thm, levelParams := [], value := proof, type := ← inferType proof })
  return r

end Lachesis.Assembly
