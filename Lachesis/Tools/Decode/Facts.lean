import Tools.Decode.Shape
import Tools.Decode.Body
import Tools.Decode.Registers
/-! # Reading a text's statements by their shapes -/
namespace Lachesis.Shape
open Lean Meta Front

deriving instance ToExpr for Part

/-- A statement by its shape. -/
theorem Goes.step {names sr dep V fs bs nb n pc st xs rs w g o rs' w' x code ls ts u}
    (h : Gives (readStmt table ⟨nameIn fs, sr, false, dep⟩ st ⟨rs, w⟩) reading (g, o) ⟨rs', w'⟩) (e : resolve names ((g, o), bs) = x)
    (t : Goes names ⟨fun _ => none, sr, false, dep⟩ V ⟨fs, bs, nb, n, pc + 1, rs', w'⟩ xs code ls ts u) :
    Goes names ⟨fun _ => none, sr, false, dep⟩ V ⟨fs, bs, nb, n, pc, rs, w⟩ (.stmt st :: xs) (x :: code) ls ts u := by
  obtain ⟨⟨_, _, _⟩, h, r⟩ := h
  cases r
  exact .stmt h e t

/-! ## Labels -/

theorem resolve_bra {names bs l k g} (h : keyIn names bs l = k) : resolve names ((g, .bra l), bs) = (g, .bra k) := by rw [← h]; rfl

theorem resolve_brx {names bs l k g i} (h : keyIn names bs l = k) : resolve names ((g, .brx i l), bs) = (g, .brx i k) := by rw [← h]; rfl

theorem keyIn_here {names b bs l k} (h : (l, b) ∈ names) (e : s!"{l}@{b}" = k) : keyIn names (b :: bs) l = k := by
  simp [keyIn, h, ← e]

theorem keyIn_past {names b bs l k} (h : names.contains (l, b) = false) (t : keyIn names bs l = k) : keyIn names (b :: bs) l = k := by
  unfold keyIn
  rw [List.find?_cons]
  simp only [h]
  exact t

theorem no_block {names : List (String × Nat)} {b : Nat} {l : String} (h : names.all (fun x => !Nat.beq x.2 b) = true) : names.contains (l, b) = false := by
  rw [List.contains_eq_any_beq, List.any_eq_false]
  intro x hx e
  have := List.all_eq_true.1 h x hx
  have e := eq_of_beq e
  subst e
  simp at this

theorem label_key {L D : List Char} {b : Nat} (h : Nat.toDigits 10 b = D) : s!"{String.ofList L}@{b}" = String.ofList (L ++ '@' :: D) := by
  subst h
  apply String.toList_inj.1
  simp [toString, ToString.toString]

/-! ## The special registers' names -/

def specials : List String := varying.map (·.1) ++ PTX.launched.map (·.1)

/-- A search tree on `k` over the places `lo` to `hi - 1`, of values of type `ty`: place `i` holds `leaf i` and begins at `cut i`. -/
def searchE (ty k : Expr) (cut : Nat → Nat) (leaf : Nat → Expr) (lo hi : Nat) : Expr := go 32 lo hi
where go : Nat → Nat → Nat → Expr
  | 0, lo, _ => leaf lo
  | n + 1, lo, hi => if hi ≤ lo + 1 then leaf lo else
    let m := (lo + hi) / 2
    mkApp4 (mkConst ``Bool.rec [1]) (.lam `_b (mkConst ``Bool) ty .default) (go n m hi) (go n lo m) (mkApp2 (mkConst ``Nat.blt) k (mkRawNatLit (cut m)))

/-- Whether a word's number is a special register's name's: a search tree. -/
def isSpecial : Nat → Bool := by_elab do
  let ks := (specials.map key).toArray.qsort (· < ·)
  let b := mkBVar 0
  return .lam `k (mkConst ``Nat) (searchE (mkConst ``Bool) b (ks[·]!) (fun i => mkApp2 (mkConst ``Nat.beq) b (mkRawNatLit ks[i]!)) 0 ks.size) .default

private theorem special (s : String) (h : s ∈ specials) : isSpecial (key s) = true := by
  have : specials.all (fun s => isSpecial (key s)) = true := by decide +kernel
  exact List.all_eq_true.1 this s h

theorem plain_varying {a r k} (i : Is a r k) (h : isSpecial k = false) : varying.lookup a = none := by
  have : ∀ p ∈ varying, a ≠ p.1 := by
    rintro p hp rfl
    rw [← i.num, special p.1 (List.mem_append_left _ (List.mem_map_of_mem hp))] at h
    cases h
  rw [List.lookup_eq_none_iff]
  exact fun p hp => by simpa using this p hp

theorem plain_launched {a r k} (i : Is a r k) (h : isSpecial k = false) : PTX.launched.lookup a = none := by
  have : ∀ p ∈ PTX.launched, a ≠ p.1 := by
    rintro p hp rfl
    rw [← i.num, special p.1 (List.mem_append_right _ (List.mem_map_of_mem hp))] at h
    cases h
  rw [List.lookup_eq_none_iff]
  exact fun p hp => by simpa using this p hp

/-- Whether each entry names a launched special register. -/
def areLaunched (used : List (String × PTX.SReg)) : Bool := used.all fun x => (PTX.launched.lookup x.1).isSome

theorem plain_slot {a r k} {used : List (String × PTX.SReg)} (i : Is a r k) (h : isSpecial k = false)
    (u : areLaunched used = true) : (launchedSlots used).1 a = none := by
  have e := plain_launched i h
  show used.findIdx? (·.1 == a) = none
  rw [List.findIdx?_eq_none_iff]
  intro x hx
  have := List.all_eq_true.1 u x hx
  simp only [beq_eq_false_iff_ne, ne_eq]
  rintro rfl
  rw [e] at this; cases this

/-! ## Facts of a text, each proved once -/

/-- A frame of a text: its parts, a constant, and what is proved of them. -/
structure FrameOf where
  parts : List Part
  ps : Expr
  ok : Expr
  distinct : Expr
  id : String
  deriving Inhabited

def framesE (fs : List FrameOf) : Expr := listE (mkConst ``Front.Frame) (fs.map (mkApp (mkConst ``ofParts) ·.ps))

/-- The frames around a stretch of a body, the innermost first, and their list, a constant. -/
structure Scope where
  frames : List FrameOf
  fs : Expr
  id : String
  deriving Inhabited

/-- What a text's facts are proved from. -/
structure Text where
  pre : Lean.Name
  /-- The launched special registers used, and that they are such. -/
  used : List (String × PTX.SReg)
  usedE : Expr
  usedOk : Expr
  dep : Bool
  /-- The table of registers' numbers (`Table`), and each id's place. -/
  r : Expr
  regs : Array (Option Nat)
  place : Std.HashMap Nat Nat
  table : Expr

structure Facts where
  count : Nat := 0
  memo : Std.HashMap String Expr := {}
  /-- The values of closed questions, with their proofs. -/
  values : Std.HashMap Expr (Expr × Expr) := {}
  /-- The shapes' theorems; none where the reader looked at a literal. -/
  shapes : Std.HashMap String (Option Lean.Name) := {}

abbrev P := ReaderT Text (StateRefT Facts MetaM)

def freshName (s : String) : P Lean.Name := do
  let n := (← get).count
  modify ({ · with count := n + 1 })
  return (← read).pre ++ (Lean.Name.mkSimple s).num n

def define (s : String) (type value : Expr) : P Expr := do
  let name ← freshName s
  addDecl (.defnDecl { name, levelParams := [], type, value, hints := .abbrev, safety := .safe })
  return mkConst name

def prove (s : String) (type value : Expr) : P Expr := do
  let name ← freshName s
  addDecl (.thmDecl { name, levelParams := [], type, value })
  return mkConst name

/-- A function `Nat → ty` with the value `leaf i` from `cut i` on, for `i` below `n`: a search tree over constants of 64 places each. -/
def tabulate (name : String) (ty : Expr) (leaf : Nat → Expr) (n : Nat) (cut : Nat → Nat := id) : P Expr := do
  let k := mkBVar 0
  let fty := .forallE `k natE ty .default
  let mut blocks := #[]
  for j in [0:max 1 ((n + 63) / 64)] do
    blocks := blocks.push (← define name fty (.lam `k natE (searchE ty k cut leaf (64 * j) (min n (64 * j + 64))) .default))
  define name fty (.lam `k natE (searchE ty k (cut <| 64 * ·) (fun j => mkApp blocks[j]! k) 0 blocks.size) .default)

/-- The proof under `key`, made once. -/
def once (key : String) (mk : P (Expr × Expr)) : P Expr := do
  if let some e := (← get).memo[key]? then return e
  let (type, value) ← mk
  let e ← prove (key.takeWhile (· != ' ')).toString type value
  modify fun s => { s with memo := s.memo.insert key e }
  return e

/-- A word's prefix and digits, as `rangeKey` cuts it. -/
def cut (a : String) : Option (String × List Char × Nat) :=
  let cs := a.toList
  let ds := (cs.reverse.takeWhile Char.isDigit).reverse
  let w := cs.take (cs.length - ds.length)
  if ds.isEmpty || w.isEmpty then none else some (String.ofList w, ds, Nat.ofDigitChars 10 ds 0 % 2 ^ 32)

def spellE (a : String) : Option (String × Nat × Nat) := (cut a).map fun (w, _, v) => (w, key w, v)

def natsE (l : List Nat) : Expr := listE natE (l.map nat)
def codes (a : String) : List Nat := a.toList.map Char.toNat

/-- `key a = …`. -/
def keyProof (a : String) : Expr := mkApp3 (mkConst ``key_of) (natsE (codes a)) (nat (key a)) boolTrue

/-- `Is a …`. -/
def isWord (a : String) : P Expr := once s!"is {a}" do
  let ty := mkApp3 (mkConst ``Is) (toExpr a) (toExpr (spellE a)) (nat (key a))
  match cut a with
  | some (w, ds, v) =>
    let ws := codes w
    return (ty, mkAppN (mkConst ``Is.spelled) #[nat ws.getLast!, natsE ws.dropLast, natsE (ds.map Char.toNat), nat (key a), nat (key w), nat v, boolTrue])
  | none => return (ty, mkApp3 (mkConst ``Is.alone) (natsE (codes a)) (nat (key a)) boolTrue)

/-- `r[i]? = some p`, for the `i`th part of a frame. -/
private def partAt (f : FrameOf) (i : Nat) : P Expr := once s!"part {f.id} {i}" do
  let pt := mkConst ``Part
  let some p := f.parts[i]? | throwError "a part"
  let rhs := optE pt (some (toExpr p))
  let ty := toTypeExpr (Option Part)
  return (eqE ty (← mkAppM ``GetElem?.getElem? #[f.ps, nat i]) rhs, reflE ty rhs)

private def bindTy : Expr := toTypeExpr (Option Front.Bind)

/-- What the word `a` is in a scope, and its proof `nameIn fs a = …`. -/
def nameFact (sc : Scope) (a : String) : P (Option Front.Bind × Expr) := do
  let sp := spellE a
  let hit := fun (f : FrameOf) => f.parts.zipIdx.findSome? fun (p, i) => match p, sp with
    | .one s _ _ b, _ => if s == a then some (i, b) else none
    | .range w _ k n t, some (w', _, v) => if w == w' && v < k then some (i, Front.Bind.reg (n + v) t) else none
    | _, none => none
  let b := (sc.frames.findSome? hit).map (·.2)
  let pf ← once s!"name {sc.id} {a}" do
    let aE := toExpr a
    let is ← isWord a
    let goal := fun fs => eqE bindTy (mkApp2 (mkConst ``nameIn) fs aE) (toExpr b)
    let rec go : List FrameOf → P (Expr × Expr)
      | [] => return (framesE [], mkApp (mkConst ``nameIn_nil) aE)
      | f :: fs => do
        let F := mkApp (mkConst ``ofParts) f.ps
        let (tail, whole) := (framesE fs, framesE (f :: fs))
        match hit f with
        | some (i, x) =>
          let xE := toExpr x
          let at_ ← partAt f i
          let h ← match f.parts[i]!, sp with
            | .range w kw k n t, some (_, kw', v) =>
              pure (mkAppN (mkConst ``in_range) #[nat i, f.ps, toExpr w, nat kw, nat k, nat n, toExpr t, nat v, aE, nat (key a), nat kw', f.distinct, at_, is, boolTrue])
            | .one _ k r b, _ => pure (mkAppN (mkConst ``in_one) #[nat i, f.ps, aE, nat k, toExpr r, toExpr b, f.distinct, at_])
            | _, _ => throwError "a part"
          return (whole, mkAppN (mkConst ``nameIn_here) #[F, tail, aE, xE, h])
        | none =>
          let (_, t) ← go fs
          let no := mkAppN (mkConst ``absent_named) #[aE, toExpr sp, nat (key a), f.ps, is, f.ok, boolTrue]
          return (whole, mkAppN (mkConst ``nameIn_past) #[F, tail, aE, toExpr b, no, t])
    let (_, pf) ← go sc.frames
    return (goal sc.fs, pf)
  return (b, pf)

/-- `r k = some id` (or `none`, a fresh register's). -/
private def entry (k : Nat) : P Expr := once s!"entry {k}" do
  let some x := (← read).regs[k]? | throwError "a register's number"
  let ty := toTypeExpr (Option Nat)
  let v := optE (mkConst ``Nat) (x.map nat)
  return (eqE ty (mkApp (← read).r (nat k)) v, reflE ty v)

/-- A reading in a scope: its proof (`Gives`), its value, the registers numbered and the warnings after. -/
structure Done where
  pf : Expr
  value : Expr
  m : Nat
  w : Expr

def upToE (m : Nat) : P Expr := return mkApp2 (mkConst ``upTo) (← read).r (nat m)

def srE : P Expr := return mkProj ``Prod 0 (mkApp (mkConst ``launchedSlots) (← read).usedE)

/-- The answer to a closed question, and its proof, by evaluation, once. -/
def evaluated (ty q : Expr) : P (Expr × Expr) := do
  if let some r := (← get).values[q]? then return r
  let v ← nf q
  let r := (v, ← prove "value" (eqE ty q v) (reflE ty v))
  modify fun s => { s with values := s.values.insert q r }
  return r

/-- What stands in `some` and `ok`. -/
private partial def payload (a : Expr) : Expr := if a.isAppOf ``Option.some || a.isAppOf ``Except.ok then payload a.appArg! else a

/-- One hypothesis `d` of a shape's theorem, from `m` registers numbered: the values of the variables it fixes, its proof, and the registers after. -/
private def answer (sc : Scope) (m : Nat) (d : Expr) : P (Array Expr × Expr × Nat) := do
  let T ← read
  let N := nat T.regs.size
  match d.getAppFn.constName?, d.getAppArgs with
  | some ``Eq, #[ty, q, _] =>
    let wordOf := fun (e : Expr) => match e with | .lit (.strVal a) => pure a | _ => throwError "no word{indentExpr e}"
    let numbered := fun (st : Expr) => do
      let w := st.appArg!
      if w.find? (·.isConstOf ``Nat.add) |>.isSome then nf w else pure w
    match q.getAppFn.constName?, q.getAppArgs with
    | some ``nameIn, #[_, a] =>
      let (b, pf) ← nameFact sc (← wordOf a)
      return (match b with
        | some (.reg id _) => #[nat id]
        | some (.var x) => #[toExpr x.name, nat x.base, nat x.size, nat x.align, toExpr x.init]
        | _ => #[], pf, m)
    | some ``regOf, #[.lit (.natVal id), st] =>
      let some k := T.place[id]? | throwError "a register without a number"
      let (e, w) := (← entry k, ← numbered st)
      let (m', pf) := if k < m then (m, mkAppN (mkConst ``regOf_old) #[T.r, N, w, nat k, nat id, nat m, T.table, e, boolTrue, boolTrue])
        else (m + 1, mkAppN (mkConst ``regOf_new) #[T.r, N, w, nat k, nat id, T.table, e, boolTrue])
      return (#[nat k, ← upToE m'], pf, m')
    | some ``freshReg, #[st] => return (#[nat m, ← upToE (m+1)], mkAppN (mkConst ``fresh_new) #[T.r, ← numbered st, nat m, ← entry m], m + 1)
    | some ``twice, _ => return (#[], boolFalse, m)
    | some ``List.lookup, #[_, _, _, a, l] =>
      let a ← wordOf a
      if l.isConstOf ``varying && !isSpecial (key a) then
        let is ← isWord a
        return (#[], ← once s!"varying {a}" do return (eqE ty q (toExpr (none : Option Nat)), mkAppN (mkConst ``plain_varying) #[toExpr a, toExpr (spellE a), nat (key a), is, boolFalse]), m)
      return (#[], (← evaluated ty q).2, m)
    | none, #[a] =>
      -- a special register's slot
      let a ← wordOf a
      match T.used.findIdx? (·.1 == a) with
      | some id => return (#[nat id], (← evaluated ty q).2, m)
      | none =>
        let is ← isWord a
        return (#[], ← once s!"sreg {a}" do return (eqE ty q (toExpr (none : Option Nat)),
          mkAppN (mkConst ``plain_slot) #[toExpr a, toExpr (spellE a), nat (key a), T.usedE, is, boolFalse, T.usedOk]), m)
    | _, _ => let (v, pf) ← evaluated ty q; return (#[payload v], pf, m)
  | some ``Disp, #[_, v] => return (#[], mkApp2 (mkConst ``disp_ok) v boolTrue, m)
  | some ``AddrAt, #[_, x, v, _] =>
    let (.lit (.natVal n), .lit (.natVal b)) := (v.appArg!, x.getAppArgs[2]!) | throwError "an address"
    unless v.isAppOf ``Int.ofNat do throwError "a negative offset"
    return (#[nat (b + n)], mkApp3 (mkConst ``varAt_ok) x (nat n) boolFalse, m)
  | _, _ => throwError "an unknown hypothesis{indentExpr d}"

/-- The shape's theorem `thm` at the words `ws` in a scope: its hypotheses answered one after another, each fixing the variables before it. -/
def instanceOf (thm : Lean.Name) (sc : Scope) (ws : List String) (m : Nat) (w : Expr) : P Done := do
  let mut ty := (← getConstInfo thm).type
  let mut args := #[mkApp (mkConst ``nameIn) sc.fs, ← srE, w] ++ ws.toArray.map toExpr ++ #[← upToE m]
  for _ in args do ty := ty.bindingBody!
  let mut open_ := 0
  let mut m := m
  while ty.isForall do
    let d := ty.bindingDomain!
    if [``Eq, ``Disp, ``AddrAt].any d.isAppOf then
      let (vs, pf, m') ← answer sc m (d.instantiateRev args)
      args := (args.extract 0 (args.size - open_) ++ vs.extract 0 open_).push pf
      open_ := 0; m := m'
    else args := args.push (mkConst ``Unit); open_ := open_ + 1
    ty := ty.bindingBody!
  let #[_, _, _, _, b, s] := (ty.instantiateRev args).getAppArgs | throwError "a shape's theorem"
  return { pf := mkAppN (mkConst thm) args, value := b, m, w := ← if s.appArg! == w then pure w else nf s.appArg! }

/-- What a word is in a scope. -/
def Scope.look (sc : Scope) (a : String) : Option Front.Bind := sc.frames.findSome? fun f => f.parts.findSome? fun p => match p, spellE a with
  | .one s _ _ b, _ => if s == a then some b else none
  | .range w _ k n t, some (w', _, v) => if w == w' && v < k then some (Front.Bind.reg (n + v) t) else none
  | _, none => none

def ctxIn (sc : Scope) : P Ctx := do
  let T ← read
  return { name := sc.look, sreg := fun a => T.used.findIdx? (·.1 == a), dep := T.dep }

/-- Read one statement by its shape, proving the shape's theorem when it is new: with its literals open if the reader allows. -/
def readOne (sc : Scope) (st : Stmt) (m : Nat) (w : Expr) : P Done := do
  let cx ← ctxIn sc
  let ws := stWords st
  for fixed in [false, true] do
    let k := shapeKey cx fixed st
    let thm ← match (← get).shapes[k]? with
      | some r => pure r
      | none =>
        let name ← freshName "shape"
        let r ← try
            shape cx name ``readStmt (fun _ => mkConst ``reading) ws fixed fun names as => return #[mkConst ``table, names, ← stmtE st as]
            pure (some name)
          catch e => if fixed || shapeKey cx true st == k then throwError "{".".intercalate st.op}: {e.toMessageData}" else pure none
        modify fun s => { s with shapes := s.shapes.insert k r }
        pure r
    if let some thm := thm then return ← instanceOf thm sc ws m w
  throwError "no shape"

end Lachesis.Shape
