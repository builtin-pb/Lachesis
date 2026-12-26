import Tools.Decode.Whole
import Tools.Decode.Gather
import Tools.Decode.Assemble
import Tools.Decode.Parse
/-!
# A text's decoding, proved

`decode_kernel text`, for a constant `text : String`, proves by Lean's kernel alone what the front end decodes it to:

* `text.program : KDecoded`, and `text.body : text.program.body = (List.range n).map text.line`, where `text.line i` reduces in a few steps;
* `text.decoded : decodeKernelText text = .ok text.program`.

The compiled decoder and the code here only propose: every constant is checked by the kernel. `Whole.lean`'s `decode_of` joins the parts.
-/
namespace Lachesis.Shape
open Lean Meta Front


/-- `thm` with the arguments given by name; every other hypothesis by evaluation. -/
def closing (thm : Lean.Name) (args : List (Lean.Name × Expr)) : P Expr := do
  let mut ty := (← getConstInfo thm).type
  let mut out := #[]
  while ty.isForall do
    let n := ty.bindingName!; let d := ty.bindingDomain!
    let a ← match args.find? (·.1 == n) with
      | some (_, e) => pure e
      | none =>
        -- its proof: `rfl` under its binders, or its decision
        let pf ← forallTelescope d fun xs b => do
          match b.eq? with
          | some (ty, l, r) =>
            let (l', h) ← shorten l
            if l' == l then mkLambdaFVars xs (← mkEqRefl r) else
              let .sort u ← whnf (← inferType ty) | throwError "sort"
              mkLambdaFVars xs (mkApp6 (mkConst ``Eq.trans [u]) ty l l' r h (← mkEqRefl r))
          | none => do
            let inst ← synthInstance (mkApp (mkConst ``Decidable) b)
            mkLambdaFVars xs (mkApp3 (mkConst ``of_decide_eq_true) b inst boolTrue)
        prove n.toString d pf
    out := out.push a
    ty := ty.bindingBody!.instantiate1 a
  return mkAppN (mkConst thm) out

/-- The length of the explicit list the constant `n` is. -/
private def lengthOf (n : Lean.Name) : MetaM Nat := do
  let some v := (← getConstInfo n).value? | throwError "{n} has no value"
  let some (_, l) := v.listLit? | throwError "{n} is no explicit list"
  return l.length

/-- The notes of a body given by its chunks, a constant, and their proof. -/
private def bodyNotes (U S : Apart) (bodyE : Expr) (chunks : List (Expr × List BItem)) (want : List String) : P (Expr × List String × Expr) := do
  let mut want := want
  let mut gs := #[]
  for (c, items) in chunks do
    let (g, h, want') ← gather U S c items want
    gs := gs.push (c, g, h); want := want'
  let mut (g, pf, xs) : Gather × Expr × Expr := ({}, mkApp2 (mkConst ``Notes.nil) U.e S.e, chainE (mkConst ``BItem) [])
  for (c, g', h) in gs.reverse do
    pf ← byName ``Notes.append [(`U, U.e), (`S, S.e), (`xs, c), (`ys, xs), (`n, g'.e), (`m, g.e), (`used, toExpr g'.used), (`used', toExpr g.used), (`a, h), (`b, pf)]
    g := g'.add g; xs := appendE (mkConst ``BItem) c xs
    pf ← mkExpectedTypeHint pf (mkAppN (mkConst ``Notes) #[U.e, S.e, xs, g.e, toExpr g.used])
  let n ← define "note" (mkConst ``Note) g.e
  return (n, g.used, ← prove "notes" (mkAppN (mkConst ``Notes) #[U.e, S.e, bodyE, n, toExpr g.used]) pf)

/-- **The proof that `text` decodes**: constants under `name`; `name.program`, what it decodes to; and `name.decoded`, that it does. -/
def decode (name : Lean.Name) (text : Expr) (s : String) (dep : Bool := false) : MetaM Unit := do
  let .ok d := decodeKernelText s none dep | throwError "the front end refuses the text"
  let M ← Text.parseText name text s
  let tops := M.value
  let ([(nm, ps, dirs, body)], #[(bodyC, cs)]) := (tops.filterMap fun | .entry nm ps dirs b => some (nm, ps, dirs, b) | _ => none, M.bodies) | throwError "one entry expected"
  let mods := tops.filterMap fun | .decl d => some d | _ => none
  let used := launchedUsedOf body
  let (sreg, init) := launchedSlots used
  let module := mods.flatMap (varFrame d.V)
  let pframe := ps.flatMap (varFrame d.V)
  let .ok ((b, _), st) := (readBody { name := fun _ => none, sreg, dependent := dep } d.V [[], pframe, module] init.regs.length body).run init
    | throwError "the body's reading"
  let regs := st.regs.toArray
  -- the entry's body, its chunks
  let bodyE := mkConst bodyC
  let mut rest := body
  let mut chunks := []
  for c in cs do
    let k ← lengthOf c
    chunks := chunks ++ [(mkConst c, rest.take k)]; rest := rest.drop k
  let strT := mkConst ``String
  let place := regs.zipIdx.foldl (fun (m : Std.HashMap Nat Nat) (x, k) => (match x with | some x => m.insert x k | none => m)) {}
  let nilE := mkConst ``Unit
  let T₀ : Text := { pre := name ++ `read, used, usedE := nilE, usedOk := nilE, dep, r := nilE, regs, place, table := nilE }
  let prep : P Text := do
    let usedE ← define "used" (toTypeExpr (List (String × PTX.SReg))) (toExpr used)
    let usedOk ← prove "usedOk" (eqE (mkConst ``Bool) (mkApp (mkConst ``areLaunched) usedE) (mkConst ``true)) boolTrue
    let r ← tabulate "r" (toTypeExpr (Option Nat)) (fun i => optE natE ((regs[i]!).map nat)) regs.size
    let table ← prove "table" (mkApp2 (mkConst ``Table) r (nat regs.size)) (mkApp3 (mkConst ``Table.mk) r (nat regs.size) boolTrue)
    return { T₀ with usedE, usedOk, r, table }
  let (T, F) ← (prep.run T₀).run {}
  let act : P Unit := do
    let V ← define "V" (mkConst ``Vars) (toExpr d.V)
    let fp ← join (pframe.map fun (s, b) => oneOf s b) emptyFrame
    let fm ← join (module.map fun (s, b) => oneOf s b) emptyFrame
    let A : Around := { names := nilE, labels := #[], blocks := #[], V, vars := d.V }
    let start : Place := { frames := [emptyFrame, fp, fm], blocks := [0], nb := 1, next := used.length, pc := 0, m := used.length, w := toExpr ({} : Warned) }
    let B ← walkBody A start bodyE chunks
    let p := B.after
    unless p.m == regs.size && p.pc == b.code.size do throwError "the walk ends elsewhere"
    let as ← Assembly.assemble name (B.codes.toArray.map (·.constName!)) B.labels.constName! B.tables.constName! b
    let codeL := mkApp4 (mkConst ``List.map [0,0]) natE (mkApp2 (mkConst ``Prod [0,0]) (mkApp (mkConst ``Guard) (mkConst ``Reg)) (mkApp (mkConst ``Instr) (mkConst ``Reg)))
      (mkConst as.line) (mkApp (mkConst ``List.range) (toExpr as.lines))
    let vars := ps ++ bodyVars body ++ mods
    let wordSet := Std.HashSet.ofList (bodyWords body)
    let varNames := (vars.flatMap (·.items)).map (·.name)
    let U ← apartOf (varNames.filter (!wordSet.contains ·))
    let S ← apartOf ((vars.filter (·.space == "shared")).flatMap fun d => d.items.map (·.name))
    let (n, noted, notes) ← bodyNotes U S bodyE chunks (varNames.filter wordSet.contains)
    let .ok namedV := namedOf vars [nm] body | throwError "the variables named"
    let named := toExpr namedV
    let hnamed ← closing ``namedOf_of [(`xs, bodyE), (`n, n), (`U, U.e), (`S, S.e), (`used, toExpr noted), (`named, named), (`others, toExpr [nm]), (`ds, toExpr vars), (`h, notes)]
    let whole ← closing ``decode_of [(`text, text), (`nm, toExpr nm), (`dep, toExpr dep), (`target, toExpr d.target), (`tops, mkConst M.tops), (`ps, toExpr ps), (`mods, toExpr mods), (`dirs, toExpr dirs), (`body, bodyE),
      (`U, U.e), (`used, toExpr noted), (`S, S.e), (`n, n), (`us, T.usedE), (`paired, toExpr d.paired), (`V, V), (`module, mkApp (mkConst ``ofParts) fm.ps),
      (`pframe, mkApp (mkConst ``ofParts) fp.ps), (`b, B.body), (`x, nat p.next), (`y, nat p.nb), (`fr, mkApp (mkConst ``ofParts) p.frames.head!.ps), (`rs, ← upToE p.m), (`w, p.w), (`code, codeL),
      (`starts, toExpr [0]), (`parsed, mkConst M.parsed), (`notes, notes), (`named, named), (`hnamed, hnamed), (`hread, B.thm), (`hcode, mkConst as.thm)]
    let program := mkAppN (mkConst ``KDecoded.mk) #[codeL, toExpr d.sregs, V, toExpr d.ext, toExpr d.target, toExpr d.dirs, toExpr d.peers, toExpr d.paired, p.w]
    addDecl (.defnDecl { name := name ++ `program, levelParams := [], type := mkConst ``KDecoded, value := program, hints := .abbrev, safety := .safe })
    let lineT := mkApp2 (mkConst ``Prod [0,0]) (mkApp (mkConst ``Guard) (mkConst ``Reg)) (mkApp (mkConst ``Instr) (mkConst ``Reg))
    let ofBody := eqE (mkApp (mkConst ``List [0]) lineT) (mkApp (mkConst ``KDecoded.body) (mkConst (name ++ `program))) codeL
    addDecl (.thmDecl { name := name ++ `body, levelParams := [], type := ofBody, value := reflE (mkApp (mkConst ``List [0]) lineT) codeL })
    let run := mkApp3 (mkConst ``decodeKernelText) text (toExpr (none : Option String)) (toExpr dep)
    let exc := mkApp2 (mkConst ``Except [0,0]) strT (mkConst ``KDecoded)
    addDecl (.thmDecl { name := name ++ `decoded, levelParams := [], type := eqE exc run (mkApp3 (mkConst ``Except.ok [0,0]) strT (mkConst ``KDecoded) (mkConst (name ++ `program))), value := whole })
  let _ ← (act.run T).run F

/-- `decode_kernel text`: the program `text` decodes to, `text.program`, and the proof `text.decoded`. With `dependent`, the text is
read as one of several launches' (`LaunchesClaim`). -/
elab "decode_kernel " t:ident dep:(&" dependent")? : command => Elab.Command.liftTermElabM do
  let name ← Elab.realizeGlobalConstNoOverloadWithInfo t
  let mut v := mkConst name
  repeat
    if v.isStringLit then break
    let some v' ← unfoldDefinition? v | throwError "{name} is no string literal"
    v := v'
  let .lit (.strVal s) := v | throwError "{name} is no string literal"
  -- each constant is checked before the next is made (waiting ones hold gigabytes); the work grows with the text: some 200,000 heartbeats a hundred lines
  withOptions (fun o => Elab.async.set (maxRecDepth.set (maxHeartbeats.set o 400000000) 100000) false) <|
    withTheReader Core.Context ({ · with maxHeartbeats := 400000000 * 1000, maxRecDepth := 100000 }) <| decode name (mkConst name) s dep.isSome

end Lachesis.Shape
