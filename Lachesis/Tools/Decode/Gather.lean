import Tools.Decode.Walk
import Tools.Decode.Notes
/-! # A body's notes, item by item -/
namespace Lachesis.Shape
open Lean Meta Front

theorem Ordinary.of {U : List String} {UK : List Nat} {a : String} {r k} (i : Is a r k) (hU : U.map key = UK) (h : UK.all (fun u => !Nat.beq u k) = true)
    (s : isSpecial k = false) : Ordinary U a := ⟨plain_launched i s, unlike i hU h⟩

/-- Names set apart, a constant, their numbers, and that they are. -/
structure Apart where
  names : List String
  e : Expr
  keys : Expr
  pf : Expr
  deriving Inhabited

def apartOf (names : List String) : P Apart := do
  let str := mkConst ``String
  let e ← define "apart" (toTypeExpr (List String)) (toExpr names)
  let keys := natsE (names.map key)
  let ty := eqE (toTypeExpr (List Nat)) (mkApp4 (mkConst ``List.map [0,0]) str natE (mkConst ``Shape.key) e) keys
  -- from each name's characters
  let mut pf := reflE (toTypeExpr (List Nat)) (toExpr ([] : List Nat))
  let mut tl := (toExpr ([] : List String), natsE [])
  for a in names.reverse do
    pf := mkAppN (mkConst ``map_cons_of) #[toExpr a, tl.1, nat (key a), tl.2, keyProof a, pf]
    let l := mkApp3 (mkConst ``List.cons [0]) str (toExpr a) tl.1
    let k := mkApp3 (mkConst ``List.cons [0]) natE (nat (key a)) tl.2
    tl := (l, k)
  return { names, e, keys, pf := ← prove "apart" ty pf }

private def forallE (p : Expr → MetaM Expr) (xs : List String) (h : String → P Expr) : P Expr := do
  let str := mkConst ``String
  let pE ← withLocalDeclD `a str fun a => do mkLambdaFVars #[a] (← p a)
  let mut pf := mkApp (mkConst ``all_nil) pE
  let mut l := toExpr ([] : List String)
  for x in xs.reverse do
    pf := mkAppN (mkConst ``all_cons) #[pE, toExpr x, l, ← h x, pf]
    l := mkApp3 (mkConst ``List.cons [0]) str (toExpr x) l
  return pf

private def differs (U : Apart) (a : Expr) : MetaM Expr := do
  withLocalDeclD `u (mkConst ``String) fun u => do
    let m ← mkAppM ``Membership.mem #[U.e, u]
    withLocalDeclD `h m fun h => do mkForallFVars #[u, h] (← mkAppM ``Ne #[u, a])

/-- `∀ u ∈ U, u ≠ a`. -/
def unlikeE (tag : String) (U : Apart) (a : String) : P Expr := once s!"unlike {tag} {a}" do
  return (← differs U (toExpr a), mkAppN (mkConst ``unlike) #[U.e, U.keys, toExpr a, toExpr (spellE a), nat (key a), ← isWord a, U.pf, boolTrue])

def ordinaryE (U : Apart) (a : String) : P Expr := once s!"ordinary {a}" do
  return (mkApp2 (mkConst ``Ordinary) U.e (toExpr a),
    mkAppN (mkConst ``Ordinary.of) #[U.e, U.keys, toExpr a, toExpr (spellE a), nat (key a), ← isWord a, U.pf, boolTrue, boolFalse])

private def srTy : Expr := toTypeExpr (String × PTX.SReg)
private def declTy : Expr := mkConst ``Decl
private def itemTy : Expr := mkConst ``BItem
private def strs (l : List String) : Expr := toExpr l

/-- A note being gathered: its lists, their terms made at the end. -/
structure Gather where
  groups : List String := []
  peers : Nat := 0
  pool : List (Bool × Nat) := []
  launched : List (String × PTX.SReg) := []
  decls : List Expr := []
  used : List String := []

def Gather.add (a b : Gather) : Gather :=
  ⟨a.groups ++ b.groups, a.peers + b.peers, a.pool ++ b.pool, a.launched ++ b.launched, a.decls ++ b.decls, a.used ++ b.used⟩

def unitsE (n : Nat) : Expr := listE (mkConst ``Unit) (List.replicate n (mkConst ``Unit.unit))

def Gather.fields (g : Gather) : List Expr :=
  [strs g.groups, unitsE g.peers, toExpr g.pool, toExpr g.launched, listE declTy g.decls]
def Gather.e (g : Gather) : Expr := mkAppN (mkConst ``Note.mk) g.fields.toArray

private def opNote (op : List String) (st : Stmt) : P (List String × Nat × Bool × Expr) := do
  let groups := (if st.op.head? == some "tcgen05" then st.ctaGroup else none).toList
  let peers := if st.ctaGroup == some "cta_group::2" then 1 else 0
  let window := st.clusterWindow
  let pf ← once s!"opnote {op}" do
    let args := #[toExpr op, strs groups, unitsE peers, toExpr window]
    let ty := mkAppN (mkConst ``OpNote) args
    -- each field by evaluation, the operands left open
    let ci ← getConstInfo ``OpNote.mk
    let mut t ← instantiateForall ci.type args
    let mut fs := #[]
    while t.isForall && fs.size < 4 do
      let f ← forallTelescope t.bindingDomain! fun xs b => do
        let some (ty, _, r) := b.eq? | throwError "a field"
        mkLambdaFVars xs (← mkEqRefl r) <* pure ty
      fs := fs.push f
      t := t.bindingBody!.instantiate1 f
    return (ty, mkAppN (mkConst ``OpNote.mk) (args ++ fs))
  return (groups, peers, window, pf)

/-- The notes of a chunk: `Notes U S chunk n used`, naming on the way those of `want` it names first. -/
def gather (U S : Apart) (chunk : Expr) (items : List BItem) (want : List String) : P (Gather × Expr × List String) := do
  -- which of the wanted names each statement names first
  let mut want := want
  let mut firsts : Array (List String) := #[]
  for it in items do
    let f := match it with
      | .stmt st => want.filter st.words.contains
      | _ => []
    firsts := firsts.push f
    want := want.filter (!f.contains ·)
  let mut g : Gather := {}
  let mut xs := listE itemTy []
  let mut pf := mkApp2 (mkConst ``Notes.nil) U.e S.e
  for (it, f) in (items.zip firsts.toList).reverse do
    let base := fun (g : Gather) (pf : Expr) => [(`U, U.e), (`S, S.e), (`xs, xs), (`n, g.e), (`used, strs g.used), (`t, pf)]
    match it with
    | .open => pf ← byName ``Notes.open (base g pf); xs := mkApp3 (mkConst ``List.cons [0]) itemTy (mkConst ``BItem.open) xs
    | .close => pf ← byName ``Notes.close (base g pf); xs := mkApp3 (mkConst ``List.cons [0]) itemTy (mkConst ``BItem.close) xs
    | .label l =>
      pf ← byName ``Notes.label ([(`l, toExpr l), (`h, ← unlikeE "S" S l)] ++ base g pf)
      xs := mkApp3 (mkConst ``List.cons [0]) itemTy (mkApp (mkConst ``BItem.label) (toExpr l)) xs
    | .targets l ls =>
      pf ← byName ``Notes.targets ([(`l, toExpr l), (`ls, strs ls), (`h, ← unlikeE "S" S l)] ++ base g pf)
      xs := mkApp3 (mkConst ``List.cons [0]) itemTy (mkApp2 (mkConst ``BItem.targets) (toExpr l) (strs ls)) xs
    | .decl d =>
      let dE := declE d
      let h ← if d.laid then pure (mkApp3 (mkConst ``own_laid) S.e dE boolTrue) else match range? d with
        | some (w, k) =>
          let kw := key w
          let off ← forallE (fun a => return mkApp2 (mkConst ``Off) (nat kw) a) S.names fun x => do
            let is ← isWord x
            let r := toExpr (spellE x)
            once s!"off {kw} {x}" do
              let ty := mkApp2 (mkConst ``Off) (nat kw) (toExpr x)
              return (ty, mkAppN (mkConst ``Off.of) #[nat kw, toExpr x, r, nat (key x), is, boolTrue])
          pure (mkAppN (mkConst ``own_range) #[S.e, dE, toExpr w, nat k, nat kw, reflE (toTypeExpr (List Item)) (mkApp2 (mkConst ``rangeItems) (toExpr w) (nat k)), keyProof w, boolTrue, off])
        | none =>
          let l := d.items.map (·.name)
          let all ← forallE (differs S) l (unlikeE "S" S)
          pure (mkAppN (mkConst ``own_names) #[S.e, dE, strs l, reflE (toTypeExpr (List String)) (strs l), all])
      pf ← byName ``Notes.decl ([(`d, dE), (`h, h)] ++ base g pf)
      g := { g with decls := dE :: g.decls }
      xs := mkApp3 (mkConst ``List.cons [0]) itemTy (mkApp (mkConst ``BItem.decl) dE) xs
    | .stmt st =>
      let ws := st.words
      let stE ← stmtE st ((stWords st).map toExpr)
      let args := stE.getAppArgs
      let parts := [(`g, args[0]!), (`op, args[1]!), (`os, args[2]!), (`ws, args[3]!)]
      if st.op.head? == some "setmaxnreg" then
        let m := noteOf (.stmt st)
        let mE : Gather := { groups := m.groups, peers := m.peers.length, pool := m.pool, launched := m.launched }
        let w ← forallE (differs U) ws (unlikeE "U" U)
        pf ← byName ``Notes.alone ([(`st, stE), (`m, mE.e), (`e, reflE (mkConst ``Note) mE.e), (`w, w)] ++ base g pf)
        g := { g with groups := m.groups ++ g.groups, peers := mE.peers + g.peers, pool := m.pool ++ g.pool, launched := m.launched ++ g.launched }
      else
        let (groups, peers, window, o) ← opNote st.op st
        let special := ws.any fun a => isSpecial (key a)
        if groups.isEmpty && peers == 0 && !window && !special then
          let w ← forallE (fun a => return mkApp2 (mkConst ``Ordinary) U.e a) ws (ordinaryE U)
          pf ← byName ``Notes.quiet (parts ++ [(`o, o), (`w, w)] ++ base g pf)
        else
          let L := ws.filterMap launchedIn
          let w ← forallE (differs U) ws (unlikeE "U" U)
          pf ← byName ``Notes.stmt (parts ++ [(`groups, strs groups), (`peers, unitsE peers), (`window, toExpr window), (`L, toExpr L), (`o, o), (`w, w),
            (`l, reflE (mkApp (mkConst ``List [0]) srTy) (toExpr L))] ++ base g pf)
          let more := L ++ if window then [("%cluster_nctarank", PTX.SReg.clusterNctarank)] else []
          g := { g with groups := groups ++ g.groups, peers := peers + g.peers, launched := more ++ g.launched }
      for a in f do
        let some i := ws.findIdx? (· == a) | throwError "a word"
        let m := mkApp5 (mkConst ``List.mem_of_getElem? [0]) (mkConst ``String) args[3]! (nat i) (toExpr a) (reflE (toTypeExpr (Option String)) (toExpr (some a)))
        pf ← byName ``Notes.names ([(`st, stE), (`a, toExpr a), (`h, m)] ++ base g pf)
        g := { g with used := a :: g.used }
      xs := mkApp3 (mkConst ``List.cons [0]) itemTy (mkApp (mkConst ``BItem.stmt) stE) xs
  let ty := mkAppN (mkConst ``Notes) #[U.e, S.e, chunk, g.e, strs g.used]
  return (g, ← prove "notes" ty pf, want)

end Lachesis.Shape
