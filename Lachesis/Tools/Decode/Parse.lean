import Tools.Decode.Modules
import Tools.Decode.Quote
/-!
# The parse of a text, by Lean's kernel

`parseText` cuts a text into items and proves, from its end, what each reads as before what follows it. A statement is an
instance of its shape's theorem and a label of `go_label`; every other item is read by evaluation. The code here only
proposes: the kernel checks each constant.
-/
namespace Lachesis.Text
open Front Lean Meta
open private debugLoc from Front.Decl

/-! ## The text's pieces -/

/-- A piece of the text: a word, a character of punctuation, a string literal, white space or one comment. -/
inductive Lx
  | word (s : String) | punct (c : Char) | str (s : String) | gap (s : String)
  deriving BEq, Inhabited

def Lx.raw : Lx → String
  | .word s | .str s | .gap s => s
  | .punct c => c.toString

def Lx.tok : Lx → List Tok
  | .word s => [.word s] | .str s => [.str s] | .punct c => [.punct c] | .gap _ => []

private def raw (l : List Lx) : String := String.join (l.map Lx.raw)
private def toksOf (l : List Lx) : List Tok := l.flatMap Lx.tok

private def blockEnd : List Char → Nat
  | '*' :: '/' :: _ => 2 | _ :: cs => blockEnd cs + 1 | [] => 0
private def strEnd : List Char → Nat
  | '\\' :: _ :: cs => strEnd cs + 2 | '"' :: _ => 1 | _ :: cs => strEnd cs + 1 | [] => 0

private partial def cut (cs : List Char) (out : Array Lx := #[]) : List Lx :=
  let take (n : Nat) (mk : String → Lx) := cut (cs.drop n) (out.push (mk (String.ofList (cs.take n))))
  let span (p : Char → Bool) (mk : String → Lx) := take (cs.takeWhile p).length mk
  match cs with
  | [] => out.toList
  | '/' :: '/' :: _ => take (cs.idxOf '\n' + 1) .gap
  | '/' :: '*' :: r => take (blockEnd r + 2) .gap
  | '"' :: r => take (strEnd r + 1) .str
  | c :: r => if c.isWhitespace then span Char.isWhitespace .gap else if isWordChar c then span isWordChar .word
    else cut r (out.push (.punct c))

/-- The pieces that hold the first `n` tokens, with the space after them, and the rest. -/
private def splitToks : Nat → List Lx → List Lx × List Lx
  | 0, .gap s :: l => ([.gap s], l)
  | 0, l => ([], l)
  | _, [] => ([], [])
  | n + 1, x :: l => let (a, b) := splitToks (if x matches .gap _ then n + 1 else n) l; (x :: a, b)

/-! ## Constants -/

/-- What `parseText` gives: the theorem, the module's constant and value, and each body's constant with its chunks'. -/
structure ParsedNames where
  parsed : Lean.Name
  tops : Lean.Name
  bodies : Array (Lean.Name × Array Lean.Name)
  value : List Front.Top

private structure State where
  memo : Std.HashMap String Expr := {}
  /-- The units from the last read, each its characters' constant and its text. -/
  units : List (Expr × String) := []
  bodies : Array (Lean.Name × Array Lean.Name) := #[]

private abbrev P := ReaderT Lean.Name (StateRefT State MetaM)

private def defn (n : Lean.Name) (type value : Expr) (height : UInt32 := 1) : P Expr := do
  addDecl (.defnDecl { name := n, levelParams := [], type, value, hints := .regular height, safety := .safe })
  return mkConst n

private def thm (n : Lean.Name) (type value : Expr) : P Expr := do
  addDecl (.thmDecl { name := n, levelParams := [], type, value })
  return mkConst n

/-- One constant a key. -/
private def once (kind key : String) (mk : Lean.Name → P Expr) : P Expr := do
  if let some e := (← get).memo[kind ++ key]? then return e
  let e ← mk ((← read) ++ Lean.Name.mkSimple kind |>.num (← get).memo.size)
  modify fun s => { s with memo := s.memo.insert (kind ++ key) e }
  return e

private def ap (f : Lean.Name) (xs : Array Expr) : Expr := mkAppN (mkConst f) xs
private def refl (ty e : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [1]) ty e
private def eqE (ty a b : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) ty a b
private def boolRefl (b : Bool) : Expr := refl (mkConst ``Bool) (toExpr b)
private def listT (ty : Expr) : Expr := mkApp (mkConst ``List [0]) ty
private def listE (ty : Expr) (xs : List Expr) (r : Expr := mkApp (mkConst ``List.nil [0]) ty) : Expr :=
  xs.foldr (fun x l => mkApp3 (mkConst ``List.cons [0]) ty x l) r
private def tyC := mkConst ``Char
private def tyT := mkConst ``Tok
private def tyI := mkConst ``BItem
private def tyTop := mkConst ``Front.Top
private def tyS := mkConst ``String

private def chr (c : Char) : Expr := mkApp (mkConst ``Char.ofNat) (mkRawNatLit c.toNat)
/-- The characters of `s` before `r`, as the kernel writes out a literal. -/
private def chars (s : String) (r : Expr := listE tyC []) : Expr := listE tyC (s.toList.map chr) r
private def tokE : Tok → Expr
  | .word s => ap ``Tok.word #[mkStrLit s]
  | .punct c => ap ``Tok.punct #[chr c]
  | .str s => ap ``Tok.str #[mkStrLit s]

/-- `isWordChar c`, as it is. -/
private def isWord (c : Char) : P Expr := once "c" c.toString fun n =>
  thm n (eqE (mkConst ``Bool) (ap ``isWordChar #[chr c]) (toExpr (isWordChar c))) (boolRefl (isWordChar c))

private def wordE (s : String) : P Expr := once "w" s fun n => do
  let cs := chars s
  let r := mkBVar 0
  let all ← s.toList.foldrM (init := (listE tyC [], mkConst ``all_nil)) fun c (l, h) => do
    return (listE tyC [chr c] l, ap ``all_cons #[chr c, l, ← isWord c, h])
  defn n (mkConst ``Word) <| ap ``Word.mk #[.lam `r (listT tyC) (chars s r) .default, mkStrLit s, cs,
    .lam `r (listT tyC) (refl (listT tyC) (ap ``app #[cs, r])) .default, refl tyS (mkStrLit s), all.2, boolRefl true]

private def strE (w : Expr) : Expr := ap ``Word.str #[w]

private def opE (s : String) : P Expr := once "op" s fun n => do
  let parts := toExpr (s.splitOn ".")
  defn n (mkConst ``Op) <| ap ``Op.mk #[← wordE s, parts, refl (listT tyS) parts, boolRefl true]

private def labelE (s : String) : P Expr := once "label" s fun n => do
  let name := (s.dropEnd 1).toString
  defn n (mkConst ``Label) <| ap ``Label.mk #[← wordE s, chars name, mkStrLit name, refl tyS (mkStrLit name), refl (listT tyC) (chars s), boolRefl true]

/-! ## Reading characters to tokens -/

/-- `∀ cs ts, Lexes cs ts → Lexes (l ++ cs) (toksOf l ++ ts)`, for closed pieces. -/
private def textE (l : List Lx) : P Expr := once "text" (raw l) fun n => do
  let s := raw l
  let r := mkBVar 0
  let ty := .forallE `cs (listT tyC) (.forallE `ts (listT tyT) (.forallE `h (ap ``Lexes #[mkBVar 1, r])
    (ap ``Lexes #[chars s (mkBVar 2), listE tyT ((toksOf l).map tokE) (mkBVar 1)]) .default) .default) .default
  let S (s : String) := .lam `r (listT tyC) (chars s r) .default
  thm n ty <| if s.startsWith "//" then
      ap ``Lexes.comment #[S (s.drop 2).toString, .lam `cs (listT tyC) (refl (mkApp (mkConst ``Option [0]) (listT tyC)) (mkApp2 (mkConst ``some [0]) (listT tyC) r)) .default]
    else
      let U := listE tyT ((toksOf l).map tokE)
      let out := listE tyT ((toksOf l).reverse.map tokE) r
      let after := ap ``lexAux #[mkBVar 1, ap ``LexMode.code #[listE tyC []], out]
      ap ``Lexes.text #[S s, U, .lam `cs (listT tyC) (.lam `out (listT tyT) (refl (mkApp (mkConst ``Option [0]) (listT tyT)) after) .default) .default]

/-- Pieces, each word with its constant. -/
private def closed (l : List Lx) : P (List (Lx × Option Expr)) := l.mapM fun x => do
  return (x, ← if x matches .word _ && x != .word "_" then some <$> wordE x.raw else pure none)

private def charsE (l : List (Lx × Option Expr)) (cs : Expr) : Expr := l.foldr (init := cs) fun (x, w) cs =>
  match w with | some w => ap ``Word.run #[w, cs] | none => chars x.raw cs

/-- Pieces before the characters `cs`: their characters and `cs`, their tokens, and `∀ ts, Lexes cs ts → Lexes cs' (tokens ++ ts)`. -/
private def lexE (l : List (Lx × Option Expr)) (cs : Expr) : P (Expr × List Expr × Expr) := do
  let groups := l.splitBy fun (a, w) (b, w') => w.isNone && w'.isNone && !a.raw.startsWith "//" && !b.raw.startsWith "//"
  let (cs', us, h) ← groups.foldrM (init := (cs, [], mkBVar 0)) fun g (cs, us, h) => do
    let ts := listE tyT us (mkBVar 1)
    if let [(_, some w)] := g then
      let #[_, c, r] := cs.getAppArgs | throwError "a word before no separator"
      return (charsE g cs, ap ``Tok.word #[strE w] :: us,
        ap ``Lexes.word #[w, c, r, ts, ← isWord (Char.ofNat (c.appArg!.rawNatLit?.getD 0)), h])
    let l := g.map (·.1)
    return (charsE g cs, (toksOf l).map tokE ++ us, mkApp3 (← textE l) cs ts h)
  return (cs', us, .lam `ts (listT tyT) (.lam `h (ap ``Lexes #[cs, mkBVar 0]) h .default) .default)

private def lexL (l : List Lx) (cs : Expr) : P (Expr × List Expr × Expr) := do lexE (← closed l) cs

/-! ## Items -/

/-- A declaration, a register range's names not written out. -/
private def declE (d : Decl) : Expr := Id.run do
  let some i := d.items.head? | return toExpr d
  let w := (i.name.dropEnd 1).toString
  if d.items != Shape.rangeItems w d.items.length then return toExpr d
  return .app (toExpr d).appFn! (ap ``Shape.rangeItems #[mkStrLit w, mkRawNatLit d.items.length])

private def itemE : BItem → Expr
  | .decl d => ap ``BItem.decl #[declE d]
  | i => toExpr i

/-- A module's item, with `b` for its body. -/
private def topE (b : Expr) : Front.Top → Expr
  | .decl d => ap ``Front.Top.decl #[declE d]
  | .entry nm ps dirs _ => ap ``Front.Top.entry #[toExpr nm, toExpr ps, toExpr dirs, b]
  | t => toExpr t

private def exceptT (ty : Expr) : Expr := mkApp2 (mkConst ``Except [0, 0]) tyS ty
private def lam (ty : Expr) (e : Expr) : Expr := .lam `x ty e .default

/-- What `read : Nat → List Tok → Except String ty` gives of the tokens `U` before `next`, by evaluation. -/
private def evaluate (U : List Tok) (next : List Expr) (ty read : Expr) : Expr :=
  lam (mkConst ``Nat) (lam (listT tyT) (refl (exceptT ty) (mkApp2 read (ap ``Nat.succ #[mkBVar 1]) (listE tyT (U.map tokE ++ next) (mkBVar 0)))))

/-! ## Bodies -/

/-- What is read from some place on: the first token, the characters, the items, and the proof. -/
private structure Now where
  first : Expr
  cs : Expr
  items : Expr
  proof : Expr

/-- An item of a body, or white space: its text, its items' terms, and from what is read after it, before the characters
`rest` after the body, what is read from it. -/
private structure Line where
  text : String
  items : List Expr := []
  depth : Nat
  build : (rest : Expr) → Now → P Now

private def nat (n : Nat) : Expr := mkRawNatLit n
/-- The first token of `l`, if any. -/
private def next (l : List Lx) : List Expr := ((l.findSome? (·.tok.head?)).map tokE).toList
private def prodT (a b : Expr) : Expr := mkApp2 (mkConst ``Prod [0, 0]) a b

private def gapLine (x : Lx) (d : Nat) : Line := { text := x.raw, depth := d, build := fun rest b => do
  let (cs, _, h) ← lexL [x] b.cs
  return { b with cs, proof := ap ``Body.skip #[nat d, b.first, b.cs, cs, b.items, rest, h, b.proof] } }

/-- A label and the white space after it. -/
private def labelLine (w : String) (g : Lx) (d : Nat) : P Line := do
  let l ← labelE w
  let item := ap ``BItem.label #[mkStrLit (w.dropEnd 1).toString]
  return { text := w ++ g.raw, items := [item], depth := d, build := fun rest b => do
    let (cs, us, h) ← lexE [(.word w, some (ap ``Label.toWord #[l])), (g, none)] b.cs
    let s := lam (mkConst ``Nat) <| lam (listT tyT) <| ap ``go_label #[l, b.first, boolRefl false, mkBVar 1, nat d, mkBVar 0]
    return ⟨us.head!, cs, listE tyI [item] b.items, ap ``Body.step #[us.head!, listE tyT [], b.first, nat d, nat d, listE tyI [item], b.cs, cs, b.items, rest, h, s, b.proof]⟩ }

/-- An item that evaluation reads, from depth `d` to `d'`. -/
private def runLine (l : List Lx) (after : List Lx) (d d' : Nat) : P Line := do
  let U := toksOf l
  let .ok (its, _) := bodyOf.go (U.length + d' + 2) d (U ++ List.replicate (d' + 1) (.punct '}')) | throwError "an item not read: {raw l}"
  let items := (its.take (its.length - d')).map itemE
  let s := evaluate U (next after) (prodT (listT tyI) (listT tyT)) (ap ``goBody #[nat d])
  return { text := raw l, items, depth := d', build := fun rest b => do
    let (cs, us, h) ← lexL l b.cs
    return ⟨us.head!, cs, listE tyI items b.items,
      ap ``Body.run #[us.head!, listE tyT us.tail, b.first, nat d, nat d', listE tyI items, b.cs, cs, b.items, rest, h, s, b.proof]⟩ }

/-- The statement `l`, its words but the sink variables, before any items: a theorem once a shape, of its opcode, its words, and
what is read after it. -/
private def shapeE (l : List Lx) (opAt : Nat) : P (Expr × List String) := do
  let vars := l.zipIdx.filterMap fun (x, i) => if i != opAt && x matches .word _ && x != .word "_" then some i else none
  let key := String.join <| l.zipIdx.map fun (x, i) => if i == opAt then "\x01" else if vars.contains i then "\x02" else x.raw
  let e ← once "shape" key fun n => do
    let ty (c : Lean.Name) := mkConst c
    withLocalDeclsDND (#[(`op, ty ``Op)] ++ vars.toArray.map (fun _ => (`a, ty ``Word)) ++
      #[(`p, tyT), (`d, ty ``Nat), (`cs, listT tyC), (`is, listT tyI), (`rest, listT tyC)]) fun xs => do
    let #[p, d, cs, is, rest] := xs.extract (vars.length + 1) xs.size | throwError "variables"
    withLocalDeclD `h (ap ``Body #[d, p, cs, is, rest]) fun h => do
    let op := xs[0]!
    let var (i : Nat) : Option Expr := (vars.idxOf? i).map (xs[· + 1]!)
    -- the compiled reader's run on the words' places, and the words for them in what it gives
    let some st := Stmt.of (l.zipIdx.flatMap fun (x, i) => match vars.idxOf? i with | some k => [.word s!"\x02{k}"] | none => x.tok).dropLast
      | throwError "not a statement: {raw l}"
    let sub (e : Expr) : Expr := e.replace fun
      | .lit (.strVal s) => if s.startsWith "\x02" then some (strE xs[(s.drop 1).toNat! + 1]!) else none
      | _ => none
    let args := (l.zipIdx.drop (opAt + 1)).dropLast.filterMap fun (x, i) => match x with
      | .word _ => some <| match var i with | some a => ap ``Arg.word #[a] | none => mkConst ``Arg.sink
      | .punct c => some (ap ``Arg.punct #[chr c])
      | _ => none
    let args := listE (ty ``Arg) args
    let gT := prodT (ty ``Word) (ty ``Bool)
    let g := match st.guard with
      | none => mkApp (mkConst ``Option.none [0]) gT
      | some (_, b) => mkApp2 (mkConst ``Option.some [0]) gT (mkApp4 (mkConst ``Prod.mk [0, 0]) (ty ``Word) (ty ``Bool) xs[1]! (toExpr b))
    let os := sub (toExpr st.opds)
    let osT := listT (ty ``Opd)
    let some' := mkApp2 (mkConst ``Option.some [0]) osT os
    let (cs', us, lx) ← lexE (l.zipIdx.map fun (x, i) => (x, if i == opAt then some (ap ``Op.toWord #[op]) else var i)) cs
    let s := lam (ty ``Nat) <| lam (listT tyT) <| ap ``go_stmt #[g, op, args, os, refl (mkApp (mkConst ``Option [0]) osT) some', boolRefl true,
      mkBVar 1, d, listE tyT [p] (mkBVar 0)]
    let item := ap ``BItem.stmt #[ap ``Stmt.mk #[sub (toExpr st.guard), ap ``Op.parts #[op], os, sub (toExpr st.words)]]
    let pf := ap ``Body.step #[us.head!, listE tyT us.tail, p, d, d, listE tyI [item], cs, cs', is, rest, lx, s, h]
    thm n (← mkForallFVars (xs.push h) (ap ``Body #[d, us.head!, cs', listE tyI [item] is, rest])) (← mkLambdaFVars (xs.push h) pf)
  return (e, vars.map fun i => l[i]!.raw)

private def stmtLine (l : List Lx) (d : Nat) : P Line := do
  let some opAt := (l.zipIdx.filter (·.1 matches .word _))[if l.head? == some (.punct '@') then 1 else 0]?.map (·.2) | throwError "not a statement: {raw l}"
  let (shape, ws) ← shapeE l opAt
  let op ← opE l[opAt]!.raw
  let ws ← ws.toArray.mapM wordE
  let xs := (← closed l).set opAt (l[opAt]!, some (ap ``Op.toWord #[op]))
  let some st := Stmt.of (toksOf l).dropLast | throwError "not a statement: {raw l}"
  let item := itemE (.stmt st)
  return { text := raw l, items := [item], depth := d, build := fun rest b => do
    return ⟨(next l).head!, charsE xs b.cs, listE tyI [item] b.items, mkAppN (mkAppN (mkApp shape op) ws) #[b.first, nat d, b.cs, b.items, rest, b.proof]⟩ }

/-- A body's lines from `l` to its closing brace, and what follows. -/
private partial def body (l : List Lx) (d : Nat := 0) (out : Array Line := #[]) : P (Array Line × List Lx) := do
  let run (n d' : Nat) := do let (a, r) := splitToks n l; body r d' (out.push (← runLine a r d d'))
  let some x := l.head? | throwError "a body without its closing brace"
  match x, l.tail with
  | .gap _, r => body r d (out.push (gapLine x d))
  | .punct '{', _ => run 1 (d + 1)
  | .punct '}', r => if d == 0 then return (out, r) else run 1 (d - 1)
  | _, r =>
    let w := x.raw
    if w == ".loc" then
      let ts := toksOf l
      let some r := debugLoc ts | throwError "a location not read: {raw (l.take 20)}"
      return ← run (ts.length - r.length) d
    if w.endsWith ":" && !w.endsWith "::" then
      let g :: r := r | throwError "a label without space after it: {w}"
      match (r.findSome? (·.tok.head?) : Option Tok) with
      | some (.word ".branchtargets") => pure ()
      | some (.word w') => return ← if w'.startsWith "." then run 1 d else body r d (out.push (← labelLine w g d))
      | _ => return ← body r d (out.push (← labelLine w g d))
    let (a, _ :: r) := l.span (· != .punct ';') | throwError "an item without its ;: {raw (l.take 20)}"
    if w.startsWith "." || w.endsWith ":" then run ((toksOf a).length + 1) d
    else body r d (out.push (← stmtLine (a ++ [.punct ';']) d))

/-- A unit of the text: a constant for its characters and those after it. -/
private def unit (text : String) (cs : Expr) : P Expr := do
  let c ← defn ((← read) ++ `cs |>.num (← get).units.length) (listT tyC) cs 1000000
  modify fun s => { s with units := (c, text) :: s.units }
  return c

/-- A body's constants and theorems, before the characters `rest`: its first token, its characters, its constant, and `Body`. -/
private def bodyE (name : Lean.Name) (lines : Array Line) (rest : Expr) : P Now := do
  -- groups of at most 64 items, each with the depth after it
  let groups := lines.foldl (init := #[(#[], 0, 0)]) fun gs l =>
    let (g, n, _) := gs.back!
    if n + l.items.length > 64 then gs.push (#[l], l.items.length, l.depth) else gs.pop.push (g.push l, n + l.items.length, l.depth)
  let (c, us, h) ← lexL [.punct '}'] rest
  let cs ← unit "}" c
  let mut now : Now := ⟨us.head!, cs, listE tyI [], ap ``Body.close #[cs, rest, h]⟩
  let mut chunks := #[]
  for i in (Array.range groups.size).reverse do
    let (ls, _, d') := groups[i]!
    let ty (d : Nat) (b : Now) := ap ``Body #[nat d, b.first, b.cs, b.items, rest]
    let mut b : Now := { now with items := mkBVar 1, proof := mkBVar 0 }
    for l in ls.reverse do b ← l.build rest b
    let n := name ++ Lean.Name.mkSimple s!"c{i}"
    let chunk ← defn n (listT tyI) (listE tyI (ls.toList.flatMap (·.items)))
    let cs ← unit (String.join (ls.toList.map (·.text))) b.cs
    let all (is : Expr) := mkApp6 (mkConst ``HAppend.hAppend [0, 0, 0]) (listT tyI) (listT tyI) (listT tyI)
      (mkApp2 (mkConst ``instHAppendOfAppend [0]) (listT tyI) (mkApp (mkConst ``List.instAppend [0]) tyI)) chunk is
    let d := if i == 0 then 0 else groups[i - 1]!.2.2
    let bind (f : Lean.Name → Expr → Expr → BinderInfo → Expr) (e : Expr) :=
      f `is (listT tyI) (f `h (ty d' { now with items := mkBVar 0 }) e .default) .default
    let t ← thm (n ++ `reads) (bind .forallE (ty d { b with cs, items := all (mkBVar 1) })) (bind .lam b.proof)
    now := ⟨b.first, cs, all now.items, mkApp2 t now.items now.proof⟩
    chunks := chunks.push n
  let b ← defn name (listT tyI) now.items
  modify fun s => { s with bodies := s.bodies.push (name, chunks.reverse) }
  return { now with items := b }

/-! ## The module -/

/-- The module's items from `l`, whose next body is the `j`th: their characters, their terms and `Tops`, from the list of
their first token. -/
private partial def modul (l : List Lx) (j : Nat := 0) : P Now := do
  let emit (text : String) (first : List Expr) (cs items proof : Expr) : P Now := do
    let cs ← unit text cs
    let first := listE tyT first
    return ⟨first, cs, items, ← thm ((← read) ++ `top |>.num (← get).units.length) (ap ``Tops #[first, cs, items]) proof⟩
  match l with
  | [] => return ⟨listE tyT [], chars "", listE tyTop [], mkConst ``Tops.nil⟩
  | .gap s :: r =>
    let b ← modul r j
    let (cs, _, h) ← lexL [.gap s] b.cs
    emit s (next r) cs b.items (ap ``Tops.skip #[b.first, b.cs, cs, b.items, h, b.proof])
  | x :: _ =>
    let entry := (toksOf (l.take 4)).take 2 |>.contains (.word ".entry")
    let n := match debugDir (if [".loc", ".file", ".section"].contains x.raw then toksOf l else []) with
      | some r => (toksOf l).length - r.length
      | none => if x.raw == ".address_size" then 2 else
        (toksOf (l.takeWhile (· != .punct (if entry then '{' else ';')))).length + 1
    let (a, r) := splitToks n l
    let U := toksOf a
    let (p, U') := ((U.map tokE).head!, listE tyT (U.map tokE).tail)
    let evaluate (next : List Expr) := evaluate U next (listT tyTop) (mkConst ``Runs.Lachesis.Front.topsOf.go)
    if entry then
      let .ok [.entry nm ps dirs _] := topsOf (U ++ [.punct '}']) | throwError "an entry not read: {raw a}"
      let (lines, r) ← body r
      let b ← modul r (j + 1)
      let i ← bodyE ((← read) ++ Lean.Name.mkSimple s!"body_{j}") lines b.cs
      let (cs, _, h) ← lexL a i.cs
      return ← emit (raw a) [p] cs (listE tyTop [topE i.items (.entry nm ps dirs [])] b.items) <| ap ``Tops.entry
        #[p, U', i.first, b.first, i.cs, cs, b.cs, i.items, b.items, toExpr nm, toExpr ps, toExpr dirs, h, evaluate [], i.proof, b.proof]
    let .ok its := topsOf U | throwError "a module's item not read: {raw a}"
    let its := its.map (topE default)
    if (next r).isEmpty then
      let (cs, us, h) ← lexL l (chars "")
      let s := lam (mkConst ``Nat) (refl (exceptT (listT tyTop)) (mkApp3 (mkConst ``Except.ok [0, 0]) tyS (listT tyTop) (listE tyTop its)))
      return ← emit (raw l) [p] cs (listE tyTop its)
        (ap ``Tops.last #[p, us[1]!, listE tyT (us.drop 2), listE tyTop its, cs, mkApp2 h (listE tyT []) (mkConst ``Lexes.nil), s])
    let b ← modul r j
    let (cs, _, h) ← lexL a b.cs
    emit (raw a) [p] cs (listE tyTop its b.items)
      (ap ``Tops.run #[p, U', b.first, listE tyTop its, b.cs, cs, b.items, h, evaluate (next r), b.proof])

/-- The parse of the text `textE`, whose value is `s`. -/
private def run (name : Lean.Name) (textE : Expr) (s : String) : P Unit := do
  let l := cut s.toList
  -- the header: `.version V .target T, …`
  let rec targets : List Tok → Nat
    | .word _ :: .punct ',' :: ts => targets ts + 2
    | _ => 1
  let (a, r) := splitToks (3 + targets ((toksOf (l.take 200)).drop 3)) l
  let b ← modul r
  let tops ← defn (name ++ `tops) (listT tyTop) b.items
  let (cs, _, h) ← lexL a b.cs
  let cs ← unit (raw a) cs
  -- the characters: `text = String.ofList cs`, a unit at a time
  let of (k cs : Expr) := .app k cs
  let whole := of (mkConst ``String.ofList) cs
  let units := (← get).units
  let mut (k, now, eq) := (mkConst ``String.ofList, whole, refl tyS whole)
  for ((_, text), after, i) in units.zip (((units.drop 1).map (·.1) ++ [chars ""]).zipIdx) do
    let n := name ++ `page |>.num i
    let k' ← defn n (.forallE `r (listT tyC) tyS .default) (lam (listT tyC) (.app k (chars text (mkBVar 0)))) (1000 + i.toUInt32)
    let now' := of k' after
    eq ← thm (n ++ `eq) (eqE tyS whole now') (mkAppN (mkConst ``Eq.trans [1]) #[tyS, whole, now, now', eq, refl tyS now'])
    (k, now) := (k', now')
  let whole := mkAppN (mkConst ``Eq.trans [1]) #[tyS, textE, now, whole, refl tyS now, mkAppN (mkConst ``Eq.symm [1]) #[tyS, whole, now, eq]]
  let T := toksOf a |>.drop 3 |>.map tokE
  let tail := listE tyT (next r) (mkBVar 0)
  let .ok (target, _) := targetOf ((toksOf a).drop 3) | throwError "the target is refused"
  let pairT := prodT (mkConst ``PTX.Target) (listT tyT)
  let targets := lam (listT tyT) <| refl (exceptT pairT) <| mkApp3 (mkConst ``Except.ok [0, 0]) tyS pairT <|
    mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``PTX.Target) (listT tyT) (toExpr target) tail
  let _ :: .word v :: _ := toksOf a | throwError "no version"
  let args := #[textE, mkStrLit v, toExpr target, cs, b.cs, listE tyT T, b.first, tops, h, targets, b.proof, whole]
  discard <| thm (name ++ `parsed) (← instantiateForall (← getConstInfo ``Text.parsed).type args) (ap ``Text.parsed args)

/-- Adds the constants and the theorem `name.parsed`, that the text reads as the module `name.tops`. -/
def parseText (name : Lean.Name) (text : Expr) (s : String) : MetaM ParsedNames := do
  let (_, st) ← ((run name text s).run name).run {}
  let some ts := lex s | throwError "the text does not lex"
  let .ok value := targetOf (ts.drop 3) >>= (topsOf ·.2) | throwError "the text does not parse"
  return { parsed := name ++ `parsed, tops := name ++ `tops, bodies := st.bodies.reverse, value }

end Lachesis.Text
