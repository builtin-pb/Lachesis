import Tools.Decode.Facts
import Tools.Decode.Compare
/-! # A body's items, one after another -/
namespace Lachesis.Shape
open Lean Meta Front


/-- A theorem applied to its arguments by name; those not named must not occur. -/
def byName (thm : Lean.Name) (args : List (Lean.Name × Expr)) : MetaM Expr := do
  let ci ← getConstInfo thm
  let mut ty := ci.type
  let mut out := #[]
  while ty.isForall do
    let some (_, e) := args.find? (·.1 == ty.bindingName!) | throwError "{thm}: no argument {ty.bindingName!}"
    out := out.push e
    ty := ty.bindingBody!
  return mkAppN (mkConst thm) out

/-- Where the walk stands. -/
structure Place where
  frames : List FrameOf
  blocks : List Nat
  nb : Nat
  next : Nat
  pc : Nat
  m : Nat
  w : Expr
  deriving Inhabited

/-- What a body is read against, as terms. -/
structure Around where
  names : Expr
  labels : Array (String × Nat)
  /-- `names` from each 64th on, a constant, and that it lies in `names`. -/
  blocks : Array (Expr × Expr)
  V : Expr
  vars : Vars
def blocksE (bs : List Nat) : Expr := listE natE (bs.map nat)

def Place.scope (p : Place) : Scope := ⟨p.frames, framesE p.frames, " ".intercalate (p.frames.map (·.id))⟩

def Place.at (p : Place) : P Expr := return mkAppN (mkConst ``At.mk) #[framesE p.frames, blocksE p.blocks, nat p.nb, nat p.next, nat p.pc, ← upToE p.m, p.w]

/-- `Names` of the entry: no name yet, its special registers' slots. -/
def namesE : P Expr := do
  let T ← read
  let none_ := .lam `s (mkConst ``String) (toExpr (none : Option Front.Bind)) .default
  return mkApp4 (mkConst ``Names.mk) none_ (← srE) (toExpr false) (toExpr T.dep)

/-! ## Frames -/

private def okTy (ps : Expr) : Expr :=
  .forallE `p (mkConst ``Part) (.forallE `h (mkApp5 (mkConst ``Membership.mem [0,0]) (mkConst ``Part) (mkApp (mkConst ``List [0]) (mkConst ``Part))
    (mkApp (mkConst ``List.instMembership [0]) (mkConst ``Part)) ps (.bvar 0)) (mkApp (mkConst ``Part.Ok) (.bvar 1)) .default) .default

/-- The frame of `qs` declared after those of `f`. -/
def join (qs : List Part) (f : FrameOf) : P FrameOf := do
  let mut f := f
  for q in qs.reverse do
    let ps := mkApp3 (mkConst ``List.cons [0]) (mkConst ``Part) (toExpr q) f.ps
    let c ← define "parts" (toTypeExpr (List Part)) ps
    let okq ← match q with
      | .range w _ _ _ _ => pure (keyProof w)
      | .one s _ _ _ => isWord s
    let ok ← prove "partsOk" (okTy c) (mkApp4 (mkConst ``ok_cons) (toExpr q) f.ps okq f.ok)
    let distinct ← prove "distinct" (mkApp (mkConst ``Distinct) (mkApp (mkConst ``ofParts) c))
      (mkAppN (mkConst ``Distinct.cons) #[toExpr q, f.ps, okq, f.ok, f.distinct, boolTrue])
    f := { parts := q :: f.parts, ps := c, ok, distinct, id := c.constName!.toString }
  return f

def emptyFrame : FrameOf :=
  { parts := [], ps := mkApp (mkConst ``List.nil [0]) (mkConst ``Part), ok := mkConst ``ok_nil, distinct := mkConst ``distinct_nil, id := "" }

/-- A name that is no range's element, bound to `b`. -/
def oneOf (s : String) (b : Front.Bind) : Part := .one s (key s) (spellE s) b

/-- A range declared whole. -/
def range? (d : Decl) : Option (String × Nat) := do
  let i ← d.items.head?
  guard i.ranged
  let (w, _, _) ← cut i.name
  guard (d.items == rangeItems w d.items.length)
  return (w, d.items.length)

/-- A declaration as a term, a range unexpanded. -/
def declE (d : Decl) : Expr := match range? d with
  | some (w, k) => mkAppN (mkConst ``Decl.mk) #[toExpr d.linkage, toExpr d.space, toExpr d.align, toExpr d.vec, toExpr d.ty, mkApp2 (mkConst ``rangeItems) (toExpr w) (nat k)]
  | none => toExpr d

/-- A register declaration's names, and that they are they. -/
def regParts (d : Decl) (n : Nat) : P (List Part × Expr) := do
  match range? d with
  | some (w, k) =>
    return ([.range w (key w) k n d.ty],
      mkAppN (mkConst ``regNames_of) #[declE d, toExpr w.toList, nat (key w), nat k, nat n, reflE (toTypeExpr (List Item)) (mkApp2 (mkConst ``rangeItems) (toExpr w) (nat k)), boolTrue, boolTrue])
  | none =>
    let .ok fr := regNamesOf d n | throwError "a declaration"
    let qs := fr.map fun (s, b) => oneOf s b
    let fr := mkApp (mkConst ``ofParts) (toExpr qs)
    let ty := mkApp2 (mkConst ``Except [0,0]) (mkConst ``String) (mkConst ``Frame)
    return (qs, reflE ty (mkApp3 (mkConst ``Except.ok [0,0]) (mkConst ``String) (mkConst ``Frame) fr))

/-! ## Labels -/

private def pairTy : Expr := toTypeExpr (String × Nat)

private def pairs : Expr := toTypeExpr (List (String × Nat))
private def memE (l x : Expr) : Expr := mkApp5 (mkConst ``Membership.mem [0,0]) pairTy pairs (mkApp (mkConst ``List.instMembership [0]) pairTy) l x

/-- The labels `names`, kept so that the place of one is found in a few steps. -/
def labelList (names : Array (String × Nat)) : P (Expr × Array (Expr × Expr)) := do
  let n := (names.size + 63) / 64
  let row := fun j => (names.extract (64 * j) (64 * j + 64)).toList.map toExpr
  let mut tails := #[]
  let mut t := mkApp (mkConst ``List.nil [0]) pairTy
  for j in (List.range n).reverse do
    t ← define "names" pairs ((row j).foldr (mkApp3 (mkConst ``List.cons [0]) pairTy) t)
    tails := tails.push t
  tails := tails.reverse
  let first := tails[0]?.getD t
  let mut out := #[]
  let mut last : Option Expr := none
  for j in [0:n] do
    let l := tails[j]!
    let x := mkBVar 1; let h := mkBVar 0
    let pf := match last with
      | none => h
      | some s => mkApp2 s x (mkApp5 (mkConst ``List.mem_append_right [0]) pairTy x (listE pairTy (row (j-1))) l h)
    let ty := Expr.forallE `x pairTy (.forallE `h (memE l (.bvar 0)) (memE first (.bvar 1)) .default) .default
    let s ← prove "within" ty (.lam `x pairTy (.lam `h (memE l (.bvar 0)) pf .default) .default)
    out := out.push (l, s); last := some s
  return (first, out)

/-- `(l, b) ∈ names`, by its place. -/
private def labelAt (A : Around) (l : String) (b : Nat) : P Expr := do
  let some i := A.labels.findIdx? (· == (l, b)) | throwError "a label {l}"
  once s!"label {l} {b}" do
    let x := toExpr (l, b)
    let some (t, sub) := A.blocks[i / 64]? | throwError "a label {l}"
    let h := reflE (toTypeExpr (Option (String × Nat))) (optE pairTy (some x))
    return (memE A.names x, mkApp2 sub x (mkApp5 (mkConst ``List.mem_of_getElem? [0]) pairTy t (nat (i % 64)) x h))

/-- `keyIn names bs l = k`. -/
def keyFact (A : Around) (bs : List Nat) (l : String) : P (String × Expr) := do
  let names := A.labels.toList
  let k := keyIn names bs l
  let ty := fun bs => eqE (mkConst ``String) (mkApp3 (mkConst ``keyIn) A.names (blocksE bs) (toExpr l)) (toExpr k)
  let pf ← once s!"key {bs} {l}" do
    let rec go : List Nat → P Expr
      | [] => throwError "a branch to no label: {l}"
      | b :: bs => do
        if names.contains (l, b) then
          byName ``keyIn_here [(`names, A.names), (`b, nat b), (`bs, blocksE bs), (`l, toExpr l), (`k, toExpr k), (`h, ← labelAt A l b),
            (`e, mkAppN (mkConst ``label_key) #[toExpr l.toList, toExpr (Nat.toDigits 10 b), nat b, reflE (toTypeExpr (List Char)) (toExpr (Nat.toDigits 10 b))])]
        else
          let no ← once s!"no {l} {b}" do
            let lhs ← mkAppM ``List.contains #[A.names, toExpr (l, b)]
            let ty := eqE (mkConst ``Bool) lhs (mkConst ``false)
            if names.all (·.2 != b) then return (ty, mkAppN (mkConst ``no_block) #[A.names, nat b, toExpr l, boolTrue]) else return (ty, boolFalse)
          byName ``keyIn_past [(`names, A.names), (`b, nat b), (`bs, blocksE bs), (`l, toExpr l), (`k, toExpr k), (`h, no), (`t, ← go bs)]
    return (ty bs, ← go bs)
  return (k, pf)

/-! ## Stretches -/

private def itemTy : Expr := mkConst ``BItem
private def stmTy : Expr := mkConst ``Stm
private def labelTy : Expr := toTypeExpr (String × Nat × Nat)
private def tableTy : Expr := toTypeExpr (String × List Nat × List String)
/-- What a stretch of items gives, as terms, with its proof (`Goes`). -/
structure Tail where
  xs : Expr
  code : Expr
  ls : Expr
  ts : Expr
  pf : Expr
  /-- The labels and tables, their values. -/
  vl : List (String × Nat × Nat) := []
  vt : List (String × List Nat × List String) := []

/-- The terms every rule takes, for a stretch `t` begun at `p`, ending at `uE`. -/
private def common (A : Around) (p : Place) (uE : Expr) (t : Tail) : P (List (Lean.Name × Expr)) := do
  let T ← read
  return [(`names, A.names), (`sr, ← srE), (`dep, toExpr T.dep), (`E, ← namesE), (`V, A.V), (`fs, framesE p.frames),
    (`rest, framesE (p.frames.drop 1)), (`bs, blocksE p.blocks), (`nb, nat p.nb), (`n, nat p.next), (`pc, nat p.pc), (`rs, ← upToE p.m), (`w, p.w),
    (`xs, t.xs), (`code, t.code), (`ls, t.ls), (`ts, t.ts), (`u, uE), (`t, t.pf)]

/-- One item: the place after it, and its rule applied to what follows. -/
def item (A : Around) (p : Place) (it : BItem) : P (Place × (Expr → Tail → P Tail)) := do
  match it with
  | .open => return ({ p with frames := emptyFrame :: p.frames, blocks := p.nb :: p.blocks, nb := p.nb + 1 }, fun uE t => do
      return { t with xs := consE itemTy (mkConst ``BItem.open) t.xs, pf := ← byName ``Goes.open (← common A p uE t) })
  | .close =>
    let q := { p with frames := p.frames.drop 1, blocks := p.blocks.drop 1 }
    return (q, fun uE t => do
      let xs := (← common A q uE t) ++ [(`f, mkApp (mkConst ``ofParts) p.frames.head!.ps), (`b, nat p.blocks.head!)]
      return { t with xs := consE itemTy (mkConst ``BItem.close) t.xs, pf := ← byName ``Goes.close xs })
  | .label l => return (p, fun uE t => do
      let b := p.blocks.head!
      let xs := [(`l, toExpr l), (`b, nat b), (`bs, blocksE (p.blocks.drop 1))] ++ (← common A p uE t)
      return { t with xs := consE itemTy (mkApp (mkConst ``BItem.label) (toExpr l)) t.xs, ls := consE labelTy (toExpr (l, b, p.pc)) t.ls, vl := (l, b, p.pc) :: t.vl, pf := ← byName ``Goes.label xs })
  | .targets l l' => return (p, fun uE t => do
      let xs := [(`l, toExpr l), (`l', toExpr l')] ++ (← common A p uE t)
      return { t with xs := consE itemTy (mkApp2 (mkConst ``BItem.targets) (toExpr l) (toExpr l')) t.xs, ts := consE tableTy (toExpr (l, p.blocks, l')) t.ts, vt := (l, p.blocks, l') :: t.vt, pf := ← byName ``Goes.targets xs })
  | .decl d =>
    let f := p.frames.head!
    let dE := declE d
    let more := fun (thm : Lean.Name) (qs : List Part) (f' : FrameOf) (h : Expr) (extra : List (Lean.Name × Expr)) (uE : Expr) (t : Tail) => do
      let xs := extra ++ [(`d, dE), (`qs, toExpr qs), (`ps, f.ps), (`h, h), (`o, f'.distinct)] ++ (← common A p uE t)
      return { t with xs := consE itemTy (mkApp (mkConst ``BItem.decl) dE) t.xs, pf := ← byName thm xs }
    if d.space == "reg" then
      let (qs, h) ← regParts d p.next
      let f' ← join qs f
      let n' := p.next + d.items.length
      return ({ p with frames := f' :: p.frames.drop 1, next := n' }, more ``Goes.reg qs f' h
        [(`n', nat n'), (`hs, reflE (mkConst ``String) (toExpr "reg")), (`l, reflE natE (nat n'))])
    else if d.space == "param" then
      let T ← read
      let .ok (fr, st) := (frameVars d).run { regs := T.regs.toList.take p.m } | throwError "a call's variables"
      let qs := fr.map fun (s, b) => oneOf s b
      let f' ← join qs f
      let thm ← freshName "frame"
      shape (← ctxIn p.scope) thm ``frameVars (mkApp (mkConst ``id [1])) [] false fun _ _ => return #[dE]
      let D ← instanceOf thm p.scope [] p.m p.w
      unless D.m == st.regs.length do throwError "a call's variables"
      return ({ p with frames := f' :: p.frames.drop 1, m := D.m }, more ``Goes.param qs f' (← mkAppM ``Gives.eq #[D.pf])
        [(`rs', ← upToE D.m), (`hs, reflE (mkConst ``String) (toExpr "param"))])
    else
      let qs := (varFrame A.vars d).map fun (s, b) => oneOf s b
      let f' ← join qs f
      let (_, h) ← shorten (mkApp2 (mkConst ``varFrame) A.V dE)
      let h ← mkEqTrans h (reflE (mkConst ``Frame) (mkApp (mkConst ``ofParts) (toExpr qs)))
      return ({ p with frames := f' :: p.frames.drop 1 }, more ``Goes.var qs f' h [(`hs, boolTrue)])
  | .stmt st =>
    let D ← readOne p.scope st p.m p.w
    let q := { p with pc := p.pc + 1, m := D.m, w := D.w }
    let (guard, out) := (D.value.appFn!.appArg!, D.value.appArg!)
    return (q, fun uE t => do
      let stE ← stmtE st ((stWords st).map toExpr)
      let guardTy := mkApp (mkConst ``Guard) (mkConst ``Reg)
      let pair := mkApp4 (mkConst ``Prod.mk [0,0]) guardTy (mkConst ``Out) guard
      let (x, e) ← match out.getAppFn.constName?, out.getAppArgs with
        | some ``Out.bra, #[.lit (.strVal l)] =>
          let (k, h) ← keyFact A p.blocks l
          pure (pair (mkApp (mkConst ``Out.bra) (toExpr k)),
            ← byName ``resolve_bra [(`names, A.names), (`bs, blocksE p.blocks), (`l, toExpr l), (`k, toExpr k), (`g, guard), (`h, h)])
        | some ``Out.brx, #[i, .lit (.strVal l)] =>
          let (k, h) ← keyFact A p.blocks l
          pure (pair (mkApp2 (mkConst ``Out.brx) i (toExpr k)),
            ← byName ``resolve_brx [(`names, A.names), (`bs, blocksE p.blocks), (`l, toExpr l), (`k, toExpr k), (`g, guard), (`i, i), (`h, h)])
        | _, _ => let x := pair out; pure (x, reflE stmTy x)
      let xs := [(`st, stE), (`g, guard), (`o, out), (`rs', ← upToE D.m), (`w', D.w), (`x, x), (`h, D.pf), (`e, e)] ++ (← common A p uE t)
      return { t with xs := consE itemTy (mkApp (mkConst ``BItem.stmt) stE) t.xs, code := consE stmTy x t.code, pf := ← byName ``Goes.step xs })

/-- The names of a body's labels and tables with their blocks, as `readBody` lists them. -/
def labelsIn (items : List BItem) : List (String × Nat) := Id.run do
  let mut labels := #[]
  let mut tabs := #[]
  let mut blocks := [0]; let mut nb := 1
  for it in items do
    match it with
    | .open => blocks := nb :: blocks; nb := nb + 1
    | .close => blocks := blocks.drop 1
    | .label l => labels := labels.push (l, blocks.headD 0)
    | .targets l _ => tabs := tabs.push (l, blocks.headD 0)
    | _ => pure ()
  return (labels ++ tabs).toList

/-- A body read: its code's chunks, its labels and tables with their keys, where it ends, and `readBody`'s equation. -/
structure BodyDone where
  codes : List Expr
  labels : Expr
  tables : Expr
  body : Expr
  after : Place
  thm : Expr

/-- Prove what a body gives: `bodyE` its constant, `chunks` its chunks, read from `start`. -/
def walkBody (A : Around) (start : Place) (bodyE : Expr) (chunks : List (Expr × List BItem)) : P BodyDone := do
  let names := labelsIn (chunks.flatMap (·.2))
  let (namesE_, blocks) ← labelList names.toArray
  let A := { A with names := namesE_, labels := names.toArray, blocks }
  let E ← namesE
  let goes := fun (s xs code ls ts t : Expr) => mkAppN (mkConst ``Goes) #[A.names, E, A.V, s, xs, code, ls, ts, t]
  let nil := fun (s : Expr) => do
    return { xs := listE itemTy [], code := listE stmTy [], ls := listE labelTy [], ts := listE tableTy [],
             pf := ← byName ``Goes.nil [(`names, A.names), (`E, E), (`V, A.V), (`s, s)] : Tail }
  -- forwards, each chunk proved
  let mut p := start
  let mut done : Array (Expr × Expr × Tail) := #[]
  for (chunk, items) in chunks do
    let s₀ ← p.at
    let mut steps := #[]
    for it in items do
      let (p', s) ← item A p it
      steps := steps.push s; p := p'
    let u₀ ← p.at
    let mut t ← nil u₀
    for s in steps.reverse do t ← s u₀ t
    let named := fun (s : String) (ty e : Expr) => if e.isAppOf ``List.nil then pure e else define s (mkApp (mkConst ``List [0]) ty) e
    let code ← named "code" stmTy t.code
    let ls ← named "labels" labelTy t.ls
    let ts ← named "tables" tableTy t.ts
    done := done.push (s₀, u₀, { t with xs := chunk, code, ls, ts, pf := ← prove "chunk" (goes s₀ chunk code ls ts u₀) t.pf })
  -- backwards, one before the other
  let uE ← p.at
  let mut t ← nil uE
  for (s₀, u₀, c) in done.reverse do
    let pf ← byName ``Goes.append [(`names, A.names), (`E, E), (`V, A.V), (`s, s₀), (`t, u₀), (`u, uE), (`xs, c.xs), (`ys, t.xs), (`code, c.code), (`code', t.code),
      (`ls, c.ls), (`ls', t.ls), (`ts, c.ts), (`ts', t.ts), (`a, c.pf), (`b, t.pf)]
    t := { xs := appendE itemTy c.xs t.xs, code := appendE stmTy c.code t.code, ls := appendE labelTy c.ls t.ls, ts := appendE tableTy c.ts t.ts, pf, vl := c.vl ++ t.vl, vt := c.vt ++ t.vt }
  let h ← prove "goes" (goes (← start.at) bodyE t.code t.ls t.ts uE) t.pf
  -- the labels and tables, their keys as literals
  let labels ← define "keys" pairs (toExpr (t.vl.map fun (l, b, q) => (s!"{l}@{b}", q)))
  let tables ← define "tables" (toTypeExpr (List (String × List String))) (toExpr (t.vt.map fun (l, c, ls) => (s!"{l}@{c.headD 0}", ls.map (keyIn names c))))
  let body := mkApp3 (mkConst ``Body.mk) (mkApp2 (mkConst ``List.toArray [0]) stmTy t.code) labels tables
  let thm ← byName ``Goes.body ((`t, uE) :: (← common A start uE { t with xs := bodyE, pf := h }) ++ [(`h, h), (`hn, reflE pairs A.names)])
  -- the same, of the body with literal keys
  let ty := (← instantiateMVars (← inferType thm)).replace fun e => if e.isAppOfArity ``Body.mk 3 then some body else none
  return { codes := done.toList.map (·.2.2.code), labels, tables, body, after := p, thm := ← prove "body" ty thm }

end Lachesis.Shape
