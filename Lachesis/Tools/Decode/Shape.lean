import Tools.Decode.Table
import Tools.Decode.Quote
/-! # One reading for all statements of a shape

A text's statements have few shapes: an opcode, and what kinds of words its operands hold. The kernel runs the trusted
reader (`readStmt`) once a shape, with the words, the registers' ids and numbers and the literals' values as variables. What
the reader asks of them (`Ask`) is a hypothesis of the shape's theorem; a statement is an instance.
-/
namespace Lachesis.Shape
open Lean Meta Front


/-! ## What is said of a statement -/

/-- A reader's run `x` gives, seen through `p`, the value `b`, and leaves the state `s`. -/
def Gives {α β : Type} (x : Except String (α × DState)) (p : α → β) (b : β) (s : DState) : Prop := ∃ a, x = .ok (a, s) ∧ p a = b

theorem Gives.eq {α : Type} {x : Except String (α × DState)} {b : α} {s : DState} (h : Gives x id b s) : x = .ok (b, s) := by
  obtain ⟨a, h, rfl⟩ := h; exact h

theorem Gives.of {α β : Type} {x : Except String (α × DState)} {p : α → β} {a : α} {b : β} {s : DState} (h : x = .ok (a, s)) (e : p a = b) :
    Gives x p b s := ⟨a, h, e⟩

/-- A statement's reading but the reader's own accounts (`Rest`): its guard and what it reads as. -/
def reading (x : Guard Reg × Out × Rest) : Guard Reg × Out := (x.1, x.2.1)

/-- An offset the reader takes (`disp`). -/
def Disp (disp : Int → R Int) (v : Int) : Prop := ∀ E r s, disp v E r s = .ok ((v, r), s)

/-- A variable's address and an offset in it (`varAt`). -/
def AddrAt (varAt : Var → Int → R (Src Reg)) (x : Var) (v : Int) (a : Src Reg) : Prop := ∀ E r s, varAt x v E r s = .ok ((a, r), s)

theorem disp_ok {v : Int} (h : (decide (-2 ^ 31 ≤ v) && decide (v < 2 ^ 31)) = true) : Disp disp v := by
  intro E r s
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  have a : (decide (v < -2 ^ 31) || decide (v ≥ 2 ^ 31)) = false := by simp; omega
  unfold disp
  rw [a]; rfl

theorem varAt_ok {x : Var} {n : Nat} (h : Nat.ble slotSize n = false) :
    AddrAt varAt x n (if x.space == .shared then .shared (x.base + n) else .imm (x.base + n)) := by
  intro E r s
  have h : n < slotSize := by
    rcases Nat.lt_or_ge n slotSize with h' | h'
    · exact h'
    · rw [Nat.ble_eq_true_of_le h'] at h; cases h
  have d := @disp_ok n (by simp [slotSize] at h ⊢; omega) E r s
  have a : ¬ (n : Int) < 0 := by omega
  have b : ¬ (n : Int) ≥ slotSize := by omega
  unfold varAt
  show ((disp n) E r s).bind _ = _
  rw [d]
  simp only [Except.bind, a, b, ite_false, Int.toNat_natCast]
  rfl

/-- Whether a list names a register twice (`done`). -/
def twice (l : List Reg) : Bool := l.eraseDups.length != l.length

private theorem pick_ok {op : List String} {f : Form} {qs : List String} (h : formAt (table.map (·.2)) op = some (f, qs)) :
    real.pick (Asked.Lachesis.Front.table real) op = some (f, qs) := by
  show lookupForm _ op = _
  rw [← Asked.Lachesis.Front.table.eq, formAt_ok, h]

/-! ## The reading, by the kernel -/

def kwhnf (e : Expr) : MetaM Expr := do ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) e)

private def formats : List Lean.Name :=
  [``Float.f32, ``Float.f16, ``Float.bf16, ``Float.f64, ``Float.tf32, ``Float.e4m3, ``Float.e5m2, ``Float.e2m1, ``Float.e2m3, ``Float.e3m2]

/-- `e` in constructor form as far as the kernel takes it; a part that is no constructor stays as it was. -/
partial def nf (e : Expr) : MetaM Expr := do
  if e.isFVar || e.isRawNatLit then return e
  if let .const n _ := e then if formats.contains n then return e
  let w ← kwhnf e
  match w with
  | .lit _ | .fvar _ | .sort _ | .lam .. | .forallE .. | .proj _ _ (.fvar _) => return w
  | _ =>
    let some (.ctorInfo c) := w.getAppFn.constName?.bind (← getEnv).find? | return e
    if c.induct == ``FloatLib.Floats.Formats.BinaryInterchange.FloatFormat || c.induct == ``Float.Fmt then
      for f in formats do
        if ← ofExceptKernelException (Kernel.isDefEq (← getEnv) (← getLCtx) w (mkConst f)) then return mkConst f
      return e
    let args := w.getAppArgs
    let mut out := args
    for i in [c.numParams:args.size] do out := out.set! i (← nf args[i]!)
    return mkAppN w.getAppFn out

/-- Warnings `v`, counted on from the variable `w`. -/
private def tidy (w v : Expr) : MetaM Expr := do
  if v == w then return w
  let zero := toExpr ({} : Warned)
  let v0 ← nf (v.replaceFVar w zero)
  let fields := v0.getAppArgs.mapIdx fun i n => match n with
    | .lit (.natVal 0) => Expr.proj ``Warned i w
    | n => mkApp2 (mkConst ``Nat.add) (.proj ``Warned i w) n
  return mkAppN v0.getAppFn fields

/-- What the words of a text stand for. -/
structure Ctx where
  name : String → Option Front.Bind
  sreg : String → Option Nat
  dep : Bool := false

/-- A reading under way. -/
private structure Sym where
  cx : Ctx
  o : Expr
  w : Expr
  nm : Expr
  sr : Expr
  /-- What its words are here. -/
  words : Array (Expr × String)
  /-- Whether its literals stay. -/
  fixed : Bool
  /-- The variables and hypotheses, in order; an answer's variables stand just before the hypothesis that fixes them. -/
  lctx : LocalContext
  vars : Array Expr
  /-- Each question asked, its answer and the proof that it is. -/
  asked : Std.HashMap Expr (Expr × Expr) := {}
  /-- The hypotheses that hold as they stand, with their proofs. -/
  known : Array (Expr × Expr) := #[]

private abbrev E := StateRefT Sym MetaM

/-- `x`, among the variables so far. -/
private def here {α} (x : MetaM α) : E α := do let s ← get; withLCtx s.lctx (← getLocalInstances) x

private def newVar (n : Lean.Name) (ty : Expr) : E Expr := do
  let id ← mkFreshFVarId
  modify fun s => { s with lctx := s.lctx.mkLocalDecl id n ty, vars := s.vars.push (.fvar id) }
  return .fvar id

private def regsE := toTypeExpr (List (Option Nat))

/-- `some x` and `ok x` with `x` made a variable. -/
private partial def opened (a : Expr) : E Expr := do
  if a.isAppOf ``Option.none || a.isAppOf ``Except.error then return a
  else if a.isAppOf ``Option.some || a.isAppOf ``Except.ok then return mkApp a.appFn! (← opened a.appArg!)
  else newVar `v (← here (inferType a))

/-- The answer to the question `q`, open where the reader may leave it open, and the proof `q = ` that. -/
private def ask (q : Expr) : E (Expr × Expr) := do
  let s ← get
  let args := q.getAppArgs
  -- `q = a` by a hypothesis, of type `ty` if that proves it once applied to `xs`
  let hyp := fun (q a : Expr) (ty? : Option Expr) (xs : Array Expr) => do
    let h ← newVar `h (← match ty? with | some ty => pure ty | none => here (mkEq q a))
    let r := (a, mkAppN h xs)
    modify fun s => { s with asked := s.asked.insert q r }
    return r
  let again := fun (q : Expr) (new : E (Expr × Expr)) => do match (← get).asked[q]? with | some r => return r | none => new
  let word := fun (e : Expr) => do
    if let .lit (.strVal v) := e then return v
    let some (_, v) := s.words.find? (·.1 == e) | throwError "a question about{indentExpr e}"
    return v
  -- a register's number: the state after, and the question with its state in order
  let numbered := fun (st : Expr) (q : Expr → Expr) => do
    let st ← here (nf st)
    let w ← here (tidy s.w st.getAppArgs[1]!)
    let dst := mkConst ``DState
    let x ← newVar `k natE
    let rs ← newVar `rs regsE
    hyp (q (mkApp2 st.getAppFn st.getAppArgs[0]! w)) (okE (prodE natE dst) (pairE natE dst x (mkApp2 st.getAppFn rs w))) none #[]
  let bindE := mkConst ``Front.Bind
  if q.getAppFn == s.nm then
    let e ← here (nf args[0]!)
    let q := mkApp s.nm e
    again q do match s.cx.name (← word e) with
      | some (.reg _ t) => hyp q (someE bindE (mkApp2 (mkConst ``Front.Bind.reg) (← newVar `i natE) (toExpr t))) none #[]
      | some (.var x) =>
        let v := #[← newVar `n (mkConst ``String), toExpr x.space, ← newVar `b natE, ← newVar `z natE, ← newVar `l natE, ← newVar `d (toTypeExpr (List (Fin 256)))]
        hyp q (someE bindE (mkApp (mkConst ``Front.Bind.var) (mkAppN (mkConst ``Var.mk) v))) none #[]
      | b => hyp q (toExpr b) none #[]
  else if q.getAppFn == s.sr then
    let e ← here (nf args[0]!)
    let q := mkApp s.sr e
    again q do hyp q (← opened (toExpr (s.cx.sreg (← word e)))) none #[]
  else
  let .proj ``Ask f _ := q.getAppFn | throwError "an unknown question{indentExpr q}"
  match f with
  | 0 | 1 | 2 | 3 | 4 =>
    -- of a word: a literal's value may stay open
    let q := mkAppN q.getAppFn (← here (args.mapM nf))
    again q do
      let a ← nf ((q.replaceFVar s.o (mkConst ``Shape.real)).replaceFVars (s.words.map (·.1)) (s.words.map (toExpr ·.2)))
      hyp q (← if f ≤ 1 && !s.fixed then opened a else pure a) none #[]
  | 5 => let id ← here (nf args[0]!); numbered args[1]! fun st => mkApp2 q.getAppFn id st
  | 6 => numbered args[0]! fun st => mkApp q.getAppFn st
  | 7 => hyp (mkApp q.getAppFn (← here (nf args[0]!))) (toExpr false) none #[]
  | 8 | 9 =>
    -- of an offset, in a state `r` and a number state after it
    let xs := args.extract (args.size - 3) args.size
    let ys ← here ((args.extract 0 (args.size - 3)).mapM nf)
    let v := ys.back!
    let rest := mkConst ``Rest
    let after := fun (ty a : Expr) =>
      let p := prodE ty rest; let dst := mkConst ``DState
      okE (prodE p dst) (pairE p dst (pairE ty rest a xs[1]!) xs[2]!)
    let q := mkAppN q.getAppFn (ys ++ xs)
    if f == 8 then hyp q (after (mkConst ``Int) v) (some (mkApp2 (mkConst ``Disp) (.proj ``Ask 8 s.o) v)) xs else
      let shared := ys[0]!.getAppArgs[1]!.isConstOf ``Space.shared
      let a := mkApp2 (mkConst (if shared then ``Src.shared else ``Src.imm)) (mkConst ``Reg) (← newVar `n natE)
      hyp q (after (mkApp (mkConst ``Src) (mkConst ``Reg)) a) (some (mkApp4 (mkConst ``AddrAt) (.proj ``Ask 9 s.o) ys[0]! v a)) xs
  | 10 =>
    -- the form of an opcode, found by the compiled table and proved at once
    let op ← here (nf args[1]!)
    let some (_, ops) := op.listLit? | throwError "an opcode"
    let ops := ops.filterMap fun | .lit (.strVal s) => some s | _ => none
    let hits := table.zipIdx.filterMap fun ((n, _), j) =>
      let ks := n.splitOn "."; if ops.take ks.length == ks then some (ks.length, j) else none
    let some (n, j) := hits.foldl (fun b h => if b.all (·.1 < h.1) then some h else b) none | throwError "no form"
    let f ← here do
      let e ← kwhnf (← mkAppM ``GetElem?.getElem? #[args[0]!, toExpr j])
      return (← kwhnf e.appArg!).appArg!
    let ls := toTypeExpr (List String)
    let a := someE (prodE (mkConst ``Form) ls) (pairE (mkConst ``Form) ls f (toExpr (ops.drop n)))
    let r ← hyp (mkApp2 q.getAppFn args[0]! op) a none #[]
    let real := fun (e : Expr) => e.replaceFVar s.o (mkConst ``Shape.real)
    let pf := mkApp4 (mkConst ``pick_ok) op (real f) (toExpr (ops.drop n)) (← mkEqRefl (real a))
    modify fun s => { s with known := s.known.push (r.2, pf) }
    return r
  | _ => throwError "an unknown question{indentExpr q}"

/-! A decision `Decidable.decide` with its proof, which a recursion on it takes too: the proof goes along when the decision is found. -/

theorem reflects_of {Q : Prop} {b v : Bool} (h : b = v) (e : b.Reflects Q) : v.Reflects Q := h ▸ e

theorem rec_true {R : Type} {Q : Prop} (f : Bool.Reflects false Q → R) (g : Bool.Reflects true Q → R) (b : Bool) (e : b.Reflects Q) (h : b = true) :
    @Bool.rec (fun x => x.Reflects Q → R) f g b e = g (reflects_of h e) := by subst h; rfl

theorem rec_false {R : Type} {Q : Prop} (f : Bool.Reflects false Q → R) (g : Bool.Reflects true Q → R) (b : Bool) (e : b.Reflects Q) (h : b = false) :
    @Bool.rec (fun x => x.Reflects Q → R) f g b e = f (reflects_of h e) := by subst h; rfl

private def trans (h h' : Option Expr) : MetaM (Option Expr) := match h, h' with
  | some h, some h' => some <$> mkEqTrans h h'
  | none, h | h, none => return h

/-- `t` in weak head normal form, its questions answered on the way, and the proof `t = ` that; none where the kernel sees it itself. -/
private partial def eval (t : Expr) : E (Expr × Option Expr) := do
  let t ← here (kwhnf t)
  let args := t.getAppArgs
  -- go on from the major `m` in its value, `f x` being `t` with `x` for it
  let major := fun (m : Expr) (f : Expr → Expr) (dependent : Bool) => do
    let (v, h) ← eval m
    let (t, h) ← match h with
      | none => pure (f v, none)
      | some h =>
        if dependent then
          let .lam _ _ (.forallE _ (.app _ Q) _ _) _ := args[0]! | throwError "a decision{indentExpr t}"
          let R := (← here (inferType t)).headBeta
          let (thm, way) := if v.isConstOf ``true then (``rec_true, args[2]!) else (``rec_false, args[1]!)
          pure (mkApp way (mkAppN (mkConst ``reflects_of) #[Q, m, v, h, args[4]!]), some (mkAppN (mkConst thm) (#[R, Q] ++ args.extract 1 5 ++ #[h])))
        else
          let c ← here do
            let α ← inferType m
            let .sort u ← whnf (← inferType α) | throwError "sort"
            let c ← withLocalDeclD `x α fun x => mkLambdaFVars #[x] (f x)
            return mkAppN (mkConst ``congrArg [u, 1]) #[α, (← inferType t).headBeta, m, v, c, h]
          pure (f v, some c)
    let (v, h') ← eval t
    return (v, ← here (trans h h'))
  let question := do
    let (a, h) ← ask t
    return (a, some h)
  match t.getAppFn with
  | .fvar _ => question
  | .proj s i m => if m.isFVar then question else major m (fun x => mkAppN (.proj s i x) args) false
  | .const n us =>
    match (← getEnv).find? n with
    | some (.recInfo r) =>
      let i := r.getMajorIdx
      let some m := args[i]? | return (t, none)
      -- a decision (`Decidable.decide` with its proof) between two readers: first which, then what it reads
      if n == ``Bool.rec && args.size > 5 then return ← major (mkAppN (.const n us) (args.extract 0 5)) (mkAppN · (args.extract 5 args.size)) false
      -- a proof about the major, applied after it, speaks of it too
      major m (fun x => mkAppN (.const n us) ((args.extract 0 i).push x ++ (args.extract (i+1) args.size).map (·.replace fun z => if z == m then some x else none)))
        (n == ``Bool.rec && args.size == 5)
    | _ => return (t, none)
  | _ => return (t, none)

/-- The trusted function a question at `real` is. -/
private def trusted (e : Expr) : Expr := e.replace fun
  | .app (.proj ``Ask 2 _) a => some (mkApp5 (mkConst ``List.lookup [0,0]) (mkConst ``String) natE (mkApp2 (mkConst ``instBEqOfDecidableEq [0]) (mkConst ``String) (mkConst ``instDecidableEqString)) a (mkConst ``varying))
  | .app (.proj ``Ask 3 _) a => some (mkApp5 (mkConst ``List.lookup [0,0]) (mkConst ``String) (mkConst ``PTX.SReg) (mkApp2 (mkConst ``instBEqOfDecidableEq [0]) (mkConst ``String) (mkConst ``instDecidableEqString)) a (mkConst ``PTX.launched))
  | .app (.proj ``Ask 4 _) a => some (mkApp5 (mkConst ``List.lookup [0,0]) (mkConst ``String) (toTypeExpr (List (Instr Reg))) (mkApp2 (mkConst ``instBEqOfDecidableEq [0]) (mkConst ``String) (mkConst ``instDecidableEqString)) a (mkConst ``runtime))
  | .app (.proj ``Ask 7 _) l => some ((mkConst ``Shape.twice).app l)
  | .proj ``Ask 0 _ => some (mkConst ``litAt) | .proj ``Ask 1 _ => some (mkConst ``parseIntLit?)
  | .proj ``Ask 8 _ => some (mkConst ``disp) | .proj ``Ask 9 _ => some (mkConst ``varAt)
  | .proj ``Ask 5 _ => some (mkConst ``regOf) | .proj ``Ask 6 _ => some (mkConst ``freshReg)
  | _ => none

private def pop : StateT (List Expr) MetaM Expr := do
  match ← get with
  | x :: r => set r; return x
  | [] => throwError "words"

/-- An operand, its words replaced in order. -/
partial def opdE : Opd → StateT (List Expr) MetaM Expr
  | .word _ => return mkApp (mkConst ``Opd.word) (← pop)
  | .sink => return mkConst ``Opd.sink
  | .neg a => return mkApp (mkConst ``Opd.neg) (← opdE a)
  | .pipe a b => do let a ← opdE a; return mkApp2 (mkConst ``Opd.pipe) a (← opdE b)
  | .sum _ _ => do let a ← pop; return mkApp2 (mkConst ``Opd.sum) a (← pop)
  | .mem xs => return mkApp (mkConst ``Opd.mem) (← opdsE xs)
  | .vec xs => return mkApp (mkConst ``Opd.vec) (← opdsE xs)
  | .paren xs => return mkApp (mkConst ``Opd.paren) (← opdsE xs)
where opdsE (xs : List Opd) : StateT (List Expr) MetaM Expr := do
  let ys ← xs.mapM opdE
  return ys.foldr (mkApp3 (mkConst ``List.cons [0]) (mkConst ``Opd)) (mkApp (mkConst ``List.nil [0]) (mkConst ``Opd))

partial def opdWords : Opd → List String
  | .word s => [s] | .sink => [] | .neg a => opdWords a | .pipe a b => opdWords a ++ opdWords b | .sum a k => [a, k]
  | .mem xs | .vec xs | .paren xs => xs.flatMap opdWords

/-- The words of a statement's guard and operands, in order. -/
def stWords (st : Stmt) : List String := (st.guard.map (·.1)).toList ++ st.opds.flatMap opdWords

/-- A statement, its words replaced in order. -/
def stmtE (st : Stmt) (as : List Expr) : MetaM Expr := do
  let str := mkConst ``String
  let (g, as') := match st.guard, as with
    | some (_, b), a :: r => (someE (prodE str (mkConst ``Bool)) (pairE str (mkConst ``Bool) a (toExpr b)), r)
    | _, as => (toExpr (none : Option (String × Bool)), as)
  let (os, _) ← (opdE.opdsE st.opds).run as'
  -- the statement's words are these and its sinks'
  let mut rest := as
  let mut ws := #[]
  for w in st.words do
    if w == "_" then ws := ws.push (mkStrLit "_") else
      let a :: r := rest | throwError "a statement's words"
      ws := ws.push a; rest := r
  unless rest.isEmpty do throwError "a statement's words"
  let wsE := ws.foldr (mkApp3 (mkConst ``List.cons [0]) str) (mkApp (mkConst ``List.nil [0]) str)
  return mkApp4 (mkConst ``Stmt.mk) g (toExpr st.op) os wsE

/-- **A shape's theorem**, added as `name`: `∀ nm sr w words rs …, … → Gives (f args ⟨rs, w⟩) p b ⟨rs', w'⟩`, for the trusted reader `f`, its
arguments over the names and the words, here `ws`, and `p` by the reading's type. Each hypothesis fixes the variables just before it. With `fixed`, literals stay as they are. -/
def shape (cx : Ctx) (name f : Lean.Name) (p : Expr → Expr) (ws : List String) (fixed : Bool) (args : Expr → List Expr → MetaM (Array Expr)) : MetaM Unit := do
  let str := mkConst ``String
  let nmTy ← mkArrow str (toTypeExpr (Option Front.Bind))
  let srTy ← mkArrow str (toTypeExpr (Option Nat))
  withLocalDeclD `o (mkConst ``Ask) fun o => withLocalDeclD `nm nmTy fun nm => withLocalDeclD `sr srTy fun sr =>
  withLocalDeclD `w (mkConst ``Warned) fun w => withLocalDeclsD (ws.toArray.map fun _ => (`a, fun _ => pure str)) fun as =>
  withLocalDeclD `rs regsE fun rs => do
    let names := mkApp4 (mkConst ``Names.mk) nm sr (toExpr false) (toExpr cx.dep)
    let trust := mkAppN (mkConst f) ((← args names as.toList).push (mkApp2 (mkConst ``DState.mk) rs w))
    -- the copies with their questions at `x`, and that at `real` they are the trusted readers
    let copy := fun (x : Expr) => trust.replace fun e => if e.isConstOf f || e.isConstOf ``table then some (mkApp (mkConst (`Asked ++ e.constName!)) x) else none
    let ty ← inferType trust
    let mut same ← mkEqRefl trust
    for c in [f, ``table] do
      let some (_, _, e) := (← inferType same).eq? | throwError "an equation"
      if e.find? (·.isConstOf c) |>.isSome then
        let motive ← withLocalDeclD `g (← inferType (mkConst c)) fun g => mkLambdaFVars #[g] (e.replace fun z => if z.isConstOf c then some g else none)
        same ← mkEqTrans same (← mkCongrArg motive (mkConst (`Asked ++ c ++ `eq)))
    let start : Sym := { cx, o, w, nm, sr, fixed, words := as.zip ws.toArray, lctx := ← getLCtx, vars := as.push rs }
    let ((v, h), s) ← (eval (copy o)).run start
    withLCtx s.lctx (← getLocalInstances) do
      unless v.isAppOf ``Except.ok do throwError "refused:{indentExpr v}"
      -- `v` is `ok (a, state)`
      let #[α, dst, a, st] := (← kwhnf v.appArg!).getAppArgs | throwError "a reading{indentExpr v}"
      let p := p α
      let b ← nf (mkApp p a)
      let st ← nf st
      let st := mkApp st.appFn! (← tidy w st.appArg!)
      let v := okE (prodE α dst) (pairE α dst a st)
      let xs := #[o, nm, sr, w] ++ s.vars
      let asked := mkApp3 (mkConst ``Eq [1]) ty (copy o) v
      addDecl (.thmDecl { name := name ++ `asked, levelParams := [], type := ← mkForallFVars xs asked, value := ← mkLambdaFVars xs (h.getD (mkApp2 (mkConst ``Eq.refl [1]) ty v)) })
      let real := fun (e : Expr) => e.replaceFVar o (mkConst ``Shape.real)
      let ys := xs.filter fun x => x != o && !s.known.any (·.1 == x)
      let β ← inferType b
      let given := mkAppN (mkConst (name ++ `asked)) (xs.map fun x => ((s.known.find? (·.1 == x)).map (·.2)).getD x)
      let eq := mkAppN (mkConst ``Eq.trans [1]) #[ty, trust, copy o, v, same, given]
      let pf := mkAppN (mkConst ``Gives.of) #[α, β, trust, p, a, b, st, eq, mkApp2 (mkConst ``Eq.refl [1]) β b]
      addDecl (.thmDecl { name, levelParams := [], type := trusted (real (← mkForallFVars ys (mkAppN (mkConst ``Gives) #[α, β, trust, p, b, st]))), value := real (← mkLambdaFVars ys pf) })

/-! ## Shapes -/

private def tyKey : PTX.Ty → String
  | .b w => s!"b{w}" | .u w => s!"u{w}" | .s w => s!"s{w}" | .f f n => s!"f{f.bits}x{n}" | .pred => "p"

private def wordKey (cx : Ctx) (fixed : Bool) (w : String) : String := match cx.name w with
  | some (.reg _ t) => s!"%{tyKey t}"
  | some (.var x) => s!"&{(toExpr x.space).constName!}"
  | some (.frame al bs) => s!"{w}{al}{bs}"
  | none => if (cx.sreg w).isSome || (varying.lookup w).isSome || (runtime.lookup w).isSome || (PTX.launched.lookup w).isSome then w else if (parseIntLit? w).isSome then (if fixed then w else "#")
      else if (litAt (.f Float.f32 1) w).isSome || (litAt (.f Float.f64 1) w).isSome then (if fixed then w else ".") else "?"

private partial def opdKey (f : String → String) : Opd → String
  | .word s => f s | .sink => "_" | .neg a => "!" ++ opdKey f a | .pipe a b => opdKey f a ++ "|" ++ opdKey f b
  | .sum a k => f a ++ "+" ++ f k | .mem xs => "[" ++ all f xs ++ "]" | .vec xs => "{" ++ all f xs ++ "}" | .paren xs => "(" ++ all f xs ++ ")"
where all (f : String → String) (xs : List Opd) : String := ",".intercalate (xs.map (opdKey f))

/-- What two statements of one shape share. -/
def shapeKey (cx : Ctx) (fixed : Bool) (st : Stmt) : String :=
  let f := wordKey cx fixed
  (match st.guard with | none => "" | some (p, b) => (if b then "@" else "@!") ++ f p) ++ " " ++ ".".intercalate st.op ++ " " ++
    opdKey.all f st.opds

end Lachesis.Shape
