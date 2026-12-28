import Kernels.TopK.Sym

/-! # The text's tree, written by a program

`#walk` reads the lines that a launch can come to, cuts them at the points where ways join and at the heads of loops, and for each such line `n` writes the tree `T<n>` of what follows, over the registers that are live there, and proves that the text follows it (`go<n>`). A register that depends on the thread alone is a definition of its own, `v<n>`. The tree of a loop's head has a number of rounds, after which it is `more`; `B<n>` is one round. `F` is the number of rounds given to each loop on entering it. All is checked by the kernel.
-/

namespace Lachesis.TopK.Gen
open Front Lean Meta Elab

abbrev Set' := Std.HashSet Nat

/-- A register's number at a cut as a term: an argument, a static value, or what a line computed from such. -/
inductive Term
  | arg (r : Nat)
  | stat (n : Nat)
  | op (pc r : Nat) (as : List Term)
  deriving Inhabited

/-- What `Cuts.txt` says of a cut: its trees' name, the registers that are their arguments, each with its name, and every other live register's term. -/
structure Cut where
  name : Nat
  args : Array (Nat × Nat)
  terms : Array (Nat × Term)
  deriving Inhabited

structure Table where
  cuts : Std.HashMap Nat Cut := {}
  /-- By line and register, the name of a static value. -/
  stat : Std.HashMap (Nat × Nat) Nat := {}
  /-- The static lines, with their operands' names; a move of a static value has the value's name and is none of them. -/
  ops : Array (Nat × Nat × List Nat) := #[]

partial def Term.parse (s : List String) : Term × List String :=
  let rec many (s : List String) : List Term × List String := match s with
    | ")" :: s => ([], s)
    | [] => ([], [])
    | s => let (t, s) := Term.parse s; let (ts, s) := many s; (t :: ts, s)
  match s with
  | "(" :: p :: r :: s => let (ts, s) := many s; (.op p.toNat! r.toNat! ts, s)
  | x :: s => (if x.startsWith "a" then .arg (x.drop 1).toNat! else .stat (x.drop 1).toNat!, s)
  | [] => (.stat 0, [])

def table : Table := Id.run do
  let mut T : Table := {}
  for l in (include_str "Cuts.txt").splitOn "\n" do
    match l.splitOn " | " with
    | [l, ds] =>
      let _ :: pc :: n :: as := l.splitOn " " | continue
      let args := ((as.headD "").splitOn ",").filterMap fun x => match x.splitOn ":" with | [r, n] => some (r.toNat!, n.toNat!) | _ => none
      let terms := (ds.splitOn "; ").filterMap fun x => match x.splitOn "=" with
        | [r, t] => some (r.toNat!, (Term.parse ((((t.replace "(" "( ").replace ")" " )").splitOn " ").filter (· != ""))).1)
        | _ => none
      T := { T with cuts := T.cuts.insert pc.toNat! ⟨n.toNat!, args.toArray, terms.toArray⟩ }
    | [l] =>
      let c :: pc :: r :: n :: os := (l.splitOn " ").filter (· != "") | continue
      T := { T with stat := T.stat.insert (pc.toNat!, r.toNat!) n.toNat!, ops := if c == "S" then T.ops.push (pc.toNat!, r.toNat!, os.map (·.toNat!)) else T.ops }
    | _ => continue
  return T

structure Info where
  src : Array Line
  used : Array Nat
  succ : Std.HashMap Nat (List Nat)
  cut : Set'
  loops : Std.HashMap Nat (List Nat)   -- enclosing heads, outermost first; a head's own included
  heads : Set'
  live : Std.HashMap Nat (Array Nat)
  tab : Table
  order : Array Nat                    -- cuts, callees first



section
variable (src : Array Line)
/-- Line `pc` as the decoder gives it, to run over; what is proved is of `line`. -/
def srcLine (pc : Nat) : Line := src.getD pc (none, .exit)

def succs (pc : Nat) : List Nat := match srcLine src pc with
  | (none, .bra q) => [q] | (some _, .bra q) => [pc + 1, q] | (_, .exit) => [] | _ => [pc + 1]

def rds (pc : Nat) : List Nat :=
  let (g, i) := srcLine src pc
  ((Guard.srcs g ++ i.srcs).filterMap Src.reg?)
def wrs (pc : Nat) : List Nat := match (srcLine src pc).2 with
  | .waitLoop .. => [] | i => i.dsts

partial def analyse : Info := Id.run do
  -- reach, iteratively, with a postorder
  let mut seen : Set' := {}
  let mut onst : Set' := {}
  let mut post : Array Nat := #[]
  let mut back : Array (Nat × Nat) := #[]
  let mut st : List (Nat × List Nat) := [(0, succs src 0)]
  seen := seen.insert 0; onst := onst.insert 0
  while !st.isEmpty do
    match st with
    | [] => break
    | (p, []) :: rest => post := post.push p; onst := onst.erase p; st := rest
    | (p, q :: qs) :: rest =>
      st := (p, qs) :: rest
      if onst.contains q then back := back.push (p, q)
      else if !seen.contains q then
        seen := seen.insert q; onst := onst.insert q; st := (q, succs src q) :: st
  let used := (seen.toArray).qsort (· < ·)
  let mut succ : Std.HashMap Nat (List Nat) := {}
  let mut pred : Std.HashMap Nat (List Nat) := {}
  for p in used do
    let ss := succs src p
    succ := succ.insert p ss
    for q in ss do pred := pred.insert q (p :: pred.getD q [])
  -- loops
  let mut body : Std.HashMap Nat Set' := {}
  for (u, h) in back do
    let mut b := body.getD h (({} : Set').insert h)
    let mut wk := [u]
    while !wk.isEmpty do
      match wk with
      | [] => break
      | x :: r =>
        wk := r
        if !b.contains x then
          b := b.insert x
          wk := pred.getD x [] ++ wk
    body := body.insert h b
  let hs := (body.toArray.map fun (h, b) => (h, b.size)).qsort fun a b => a.2 > b.2
  let mut loops : Std.HashMap Nat (List Nat) := {}
  for p in used do
    loops := loops.insert p ((hs.filter fun (h, _) => (body.getD h {}).contains p).toList.map (·.1))
  let mut heads : Set' := {}
  for (h, _) in hs do heads := heads.insert h
  let mut cut : Set' := heads.insert 0
  for p in used do if (pred.getD p []).length ≥ 2 then cut := cut.insert p
  let mut change := true
  -- live registers
  let mut live : Std.HashMap Nat Set' := {}
  while change do
    change := false
    for p in post do
      let mut l : Set' := {}
      for q in succ.getD p [] do for r in live.getD q {} do l := l.insert r
      for r in wrs src p do l := l.erase r
      for r in rds src p do l := l.insert r
      if l.size != (live.getD p {}).size then change := true
      live := live.insert p l
  let mut lv : Std.HashMap Nat (Array Nat) := {}
  let tab := table
  -- an argument need not be live
  for c in cut do lv := lv.insert c ((((tab.cuts.getD c default).args.foldl (fun l (r, _) => l.insert r) (live.getD c {})).toArray).qsort (· < ·))
  return { src, used, succ, cut, loops, heads, live := lv, tab, order := post.filter cut.contains }
end

/-! ## Expressions -/

def nat (n : Nat) : Expr := mkRawNatLit n |> fun l => mkApp3 (mkConst ``OfNat.ofNat [.zero]) (mkConst ``Nat) l (mkApp (mkConst ``instOfNatNat) l)
def tT : Expr := mkConst ``Bool.true
def rflT : Expr := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) tT
def natT : Expr := mkConst ``Nat
def pairT : Expr := mkApp2 (mkConst ``Prod [.zero, .zero]) natT natT
def pair (a b : Expr) : Expr := mkApp4 (mkConst ``Prod.mk [.zero, .zero]) natT natT a b
def cons (x v b : Expr) : Expr := mkApp3 (mkConst ``List.cons [.zero]) pairT (pair x v) b
def nilE : Expr := mkApp (mkConst ``List.nil [.zero]) pairT
def natList (l : List Expr) : Expr := l.foldr (fun a b => mkApp3 (mkConst ``List.cons [.zero]) natT a b) (mkApp (mkConst ``List.nil [.zero]) natT)
def add (a b : Expr) : Expr := mkNatAdd a b
def someN (v : Expr) : Expr := mkApp2 (mkConst ``Option.some [.zero]) natT v
def optN : Expr := mkApp (mkConst ``Option [.zero]) natT
def tyListNat : Expr := mkApp (mkConst ``List [.zero]) natT
def treeT : Expr := mkConst ``Tree
def fnT (n : Nat) : Expr := (List.range n).foldr (fun _ b => .forallE `x natT b .default) treeT

/-- The rule `c` with its arguments given by name, and the tree of its conclusion. -/
def rule (c : Lean.Name) (as : List (Lean.Name × Expr)) : MetaM (Expr × Expr) := do
  let info ← getConstInfo c
  let mut ty := info.type
  let mut args := #[]
  while ty.isForall do
    let n := ty.bindingName!
    let some (_, a) := as.find? (·.1 == n) | throwError "{c}: no argument {n}"
    args := args.push a
    ty := ty.bindingBody!
  let concl := ty.instantiateRev args
  return (mkAppN (mkConst c) args, concl.appArg!)

structure Ctx where
  info : Info
  k : Expr
  d : Expr
  t : Expr
  h : Expr
  F : Expr
  l : Expr
  hl : Expr
  strong : Bool
  recs : List (Nat × Expr × Expr)   -- head, its next round, and what is known of it
  self : Nat
  counts : Std.HashMap Nat Nat

structure St where
  vals : Std.HashMap Nat Expr
  b : Expr

def St.set (s : St) (r : Nat) (v : Expr) : St := { s with vals := s.vals.insert r v, b := cons (nat r) v s.b }

def name (p : String) (n : Nat) : Lean.Name := (`Lachesis.TopK).str (p ++ toString n)

/-- The name of a cut's declaration. -/
def Info.name (i : Info) (p : String) (pc : Nat) : Lean.Name := Gen.name p (i.tab.cuts.getD pc default).name
def Info.args (i : Info) (pc : Nat) : Array Nat := (i.tab.cuts.getD pc default).args.map (·.1)

partial def listOf (e : Expr) : MetaM (List Expr) := do
  let e ← whnf e
  match e.getAppFnArgs with
  | (``List.nil, _) => return []
  | (``List.cons, #[_, a, l]) => return a :: (← listOf l)
  | _ => throwError "not a list {e}"

def Ctx.win (c : Ctx) : Expr := mkApp2 (mkConst ``TopK.win) c.k c.t

/-- The value that line `pc` gives register `r`: a name where it is static. -/
def Ctx.stat (c : Ctx) (pc r : Nat) (v : Expr) : Expr := match c.info.tab.stat[(pc, r)]? with | some n => mkApp2 (mkConst (name "v" n)) c.k c.t | none => v

def opv (c : Ctx) (s : St) (a : Src Nat) (e : Expr) : MetaM Expr := do
  let get (r : Nat) : MetaM Expr := match s.vals[r]? with
    | some v => pure v | none => throwError "register {r} has no number"
  match a with
  | .reg r => get r
  | .imm n => return nat n
  | .shared n => return add c.win (nat n)
  | .disp r _ _ =>
    let v ← get r
    let e ← whnf e
    let .app (.app _ w) j := e | throwError "disp"
    return mkApp3 (mkConst ``TopK.dis) w v j

partial def value (src : Array Line) (k t : Expr) (arg : Nat → MetaM Expr) : Term → MetaM Expr
  | .arg r => arg r
  | .stat n => return mkApp2 (mkConst (name "v" n)) k t
  | .op p x as => do
    let I := toExpr (srcLine src p).2
    let ia := I.getAppArgs
    let mut vs := as
    let one (a : Src Nat) (e : Expr) (ts : List Term) : MetaM (Expr × List Term) := do
      match a, ts with
      | .imm n, _ => return (nat n, ts)
      | .shared n, _ => return (add (mkApp2 (mkConst ``TopK.win) k t) (nat n), ts)
      | .reg _, u :: ts => return (← value src k t arg u, ts)
      | .disp .., u :: ts =>
        let .app (.app _ w) j := (← whnf e) | throwError "disp"
        return (mkApp3 (mkConst ``TopK.dis) w (← value src k t arg u) j, ts)
      | _, [] => throwError "term {p}"
    match srcLine src p with
    | (_, .alu op _ as) =>
      let mut es := []
      for (a, e) in as.zip (← listOf ia[3]!) do
        let (e, r) ← one a e vs
        es := es ++ [e]; vs := r
      return match op with | .mov => es.head! | _ => mkApp2 (mkConst ``AluOp.apply) ia[1]! (natList es)
    | (_, .unpack _ ds a) =>
      let (v, _) ← one a ia[3]! vs
      return mkApp3 (mkConst ``bits) v (mkNatMul (nat ((ds.idxOf? x).getD 0)) ia[1]!) ia[1]!
    | _ => throwError "term {p}"

/-- The number of register `r` at cut `pc`, whose arguments are `args`. -/
def Info.at (i : Info) (k t : Expr) (pc : Nat) (args : Array Expr) (r : Nat) : MetaM Expr := do
  let as := i.args pc
  match as.idxOf? r with
  | some j => return args[j]!
  | none =>
    let some (_, u) := (i.tab.cuts.getD pc default).terms.find? (·.1 == r) | throwError "register {r} at {pc}"
    value i.src k t (fun x => match as.idxOf? x with | some j => pure args[j]! | none => throwError "argument {x} at {pc}") u

def QbE : Expr := mkConst ``Qb
def succE (l : Expr) : Expr := add l (nat 1)
def predE (l : Expr) : Expr := mkApp6 (mkConst ``HSub.hSub [.zero, .zero, .zero]) natT natT natT (mkApp2 (mkConst ``instHSub [.zero]) natT (mkConst ``instSubNat)) l (nat 1)

partial def exec (c : Ctx) (pc : Nat) (s : St) (first : Bool) : MetaM (Expr × Nat × Expr) := do
  let strong := first && c.strong
  let lvl := if strong then succE c.l else c.l
  let base : List (Lean.Name × Expr) := [(`k, c.k), (`d, c.d), (`t, c.t), (`h, c.h), (`b, s.b), (`l, lvl), (`hp, rflT), (`pc, nat pc)]
  /- the level goes down by a step -/
  let dn (p : Expr) (n : Expr) (pc : Nat) (b T : Expr) : MetaM Expr := do
    if strong then return p
    return (← rule ``Go.dn [(`k, c.k), (`d, c.d), (`t, c.t), (`l, c.l), (`n, n), (`pc, nat pc), (`b, b), (`T, T), (`h, p)]).1
  let toQ (p : Expr) (n : Nat) (pc : Nat) (b T : Expr) : MetaM Expr := do
    if n > 4000 then throwError "{n} quiet records"
    return (← rule ``Go.up [(`k, c.k), (`d, c.d), (`t, c.t), (`l, c.l), (`n, nat n), (`n', QbE), (`pc, nat pc), (`b, b), (`T, T), (`h, p), (`hc, rflT)]).1
  if c.info.cut.contains pc && !first then
    let rs := c.info.live.getD pc #[]
    let args ← (c.info.args pc).mapM fun r => match s.vals[r]? with | some v => pure v | none => throwError "argument {r} at {pc}"
    let bk ← rs.toList.mapM fun r => return (nat r, ← c.info.at c.k c.t pc args r)
    let b' := bk.foldr (fun (x, v) b => cons x v b) nilE
    let sub := (bk.foldr (fun (x, v) (acc : Expr × Expr) =>
      (cons x v acc.1, mkAppN (mkConst ``Sub.cons) #[s.b, x, v, acc.1, mkApp2 (mkConst ``Eq.refl [.succ .zero]) optN (someN v), acc.2])) (nilE, mkApp (mkConst ``Sub.nil) s.b)).2
    let fin (T : Expr) (n : Nat) (p : Expr) : MetaM (Expr × Nat × Expr) := do
      let (q, _) ← rule ``Go.into ([(`b', b'), (`hb, sub), (`n, nat n), (`T, T), (`h, p)] ++ base.filter (·.1 != `h))
      return (T, n, q)
    if let some (_, r, hr) := c.recs.find? (·.1 == pc) then
      return ← fin (mkAppN r args) 0 (mkAppN hr args)
    let outer := (c.info.loops.getD pc []).filter (· != pc)
    let recs := outer.toArray.map fun x => match c.recs.find? (·.1 == x) with | some (_, r, _) => r | none => c.l
    let hrecs := outer.toArray.map fun x => match c.recs.find? (·.1 == x) with | some (_, _, r) => r | none => c.l
    let ps := #[c.k, c.d, c.t, c.h, c.F, c.l, c.hl] ++ recs ++ hrecs
    if c.info.heads.contains pc then
      let T := mkAppN (mkConst (c.info.name "T" pc)) (#[c.k, c.t, c.F] ++ recs ++ #[c.F] ++ args)
      let p := mkAppN (mkConst (c.info.name "go" pc)) (ps ++ #[c.F] ++ args)
      let (p, _) ← rule ``Go.low [(`k, c.k), (`d, c.d), (`t, c.t), (`l, mkApp2 (mkConst ``lv) c.l c.F), (`n, nat 0), (`pc, nat pc), (`b, b'), (`T, T), (`l', c.l), (`h, p), (`hl, mkApp3 (mkConst ``lv_all) c.l c.F c.hl)]
      return ← fin T 0 p
    else
      let T := mkAppN (mkConst (c.info.name "T" pc)) (#[c.k, c.t, c.F] ++ recs ++ args)
      return ← fin T (c.counts.getD pc 0) (mkAppN (mkConst (c.info.name "go" pc)) (ps ++ args))
  let I ← whnf (← whnf (mkApp (mkConst ``line) (nat pc))).appArg!
  let hc : Expr := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Line) (mkApp (mkConst ``line) (nat pc))
  let ia := I.getAppArgs
  let base := (`hc, hc) :: base
  let refl (v : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [.succ .zero]) optN (someN v)
  let refls (vs : Expr) : Expr := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkApp (mkConst ``Option [.zero]) tyListNat) (mkApp2 (mkConst ``Option.some [.zero]) tyListNat vs)
  let none' : Expr := mkApp2 (mkConst ``Eq.refl [.succ .zero]) optN (mkApp (mkConst ``Option.none [.zero]) natT)
  let many (as : List (Src Nat)) (e : Expr) : MetaM (List Expr) := do (as.zip (← listOf e)).mapM fun (a, e) => opv c s a e
  /- a line that goes on at the next one, its answers in `rs` -/
  let answered (nm : Lean.Name) (rs : List Nat) (as : List (Lean.Name × Expr)) : MetaM (Expr × Nat × Expr) := do
    withLocalDeclD `a tyListNat fun a => do
      let s' := (rs.zipIdx).foldl (fun (s : St) (r, i) => s.set r (mkApp4 (mkConst ``List.getD [.zero]) natT a (nat i) (nat 0))) s
      let (T, n, p) ← exec c (pc + 1) s' false
      let p ← dn (← toQ p n (pc + 1) s'.b T) QbE (pc + 1) s'.b T
      let K ← mkLambdaFVars #[a] T
      let cont ← mkLambdaFVars #[a] p
      let (q, T) ← rule nm ([(`n, nat 0), (`K, K), (`cont, cont)] ++ as ++ base)
      return (T, 0, q)
  /- one without an answer: what follows does not ask for it -/
  let plain (nm : Lean.Name) (as : List (Lean.Name × Expr)) : MetaM (Expr × Nat × Expr) := do
    let (T, n, p) ← exec c (pc + 1) s false
    let p ← dn (← toQ p n (pc + 1) s.b T) QbE (pc + 1) s.b T
    let K := .lam `a tyListNat T .default
    let (q, T) ← rule nm ([(`n, nat 0), (`K, K), (`cont, p)] ++ as ++ base)
    return (T, 0, q)
  /- one that makes no record of note -/
  let quiet (nm : Lean.Name) (pc' : Nat) (s' : St) (as : List (Lean.Name × Expr)) : MetaM (Expr × Nat × Expr) := do
    let (T, n, p) ← exec c pc' s' false
    let p ← dn p (nat n) pc' s'.b T
    let (q, T) ← rule nm ([(`n, nat n), (`T, T), (`cont, p)] ++ as ++ base)
    return (T, n + 1, q)
  match srcLine c.info.src pc with
  | (none, .alu (.fcvt ..) x as) | (none, .alu (.flt .neg ..) x as) =>
    let vs ← many as ia[3]!
    answered ``Go.pick [x] [(`op, ia[1]!), (`x, ia[2]!), (`as, ia[3]!), (`ns, natList vs), (`hs, refls (natList vs)), (`hl, rflT), (`hstd, rflT)]
  | (none, .alu .mov x [a]) =>
    let [ae] ← listOf ia[3]! | throwError "mov"
    let v0 ← opv c s a ae
    let v := c.stat pc x v0
    quiet ``Go.mov (pc + 1) (s.set x v) [(`x, ia[2]!), (`a, ae), (`v, v0), (`ha, refl v0)]
  | (none, .alu (.flt (.pick mx true 2) _ w _ _ _) x [a, _]) =>
    let [ae, ce] ← listOf ia[3]! | throwError "min or max"
    let v ← opv c s a ae
    let (nm, r, i) := match mx, w == 1 with
      | false, true => (``nan1, ``Go.nan1, 31744) | false, false => (``nan2, ``Go.nan2, 2080406528)
      | true, true => (``pos1, ``Go.pos1, 0) | true, false => (``pos2, ``Go.pos2, 0)
    quiet r (pc + 1) (s.set x (mkApp (mkConst nm) v)) [(`x, ia[2]!), (`a, ae), (`c, ce), (`v, v), (`ha, refl v), (`hi, refl (nat i))]
  | (none, .alu op x as) =>
    let vs ← many as ia[3]!
    /- a quotient whose divisor may be 0 is any number, and the tree asks for it, but where `in<n>` shows that it is not -/
    if op matches .div .. && c.info.tab.stat[(pc, x)]?.isNone then
      return ← answered ``Go.pick [x] [(`op, ia[1]!), (`x, ia[2]!), (`as, ia[3]!), (`ns, natList vs), (`hs, refls (natList vs)), (`hl, rflT), (`hstd, rflT)]
    let hu := match op, c.info.tab.stat[(pc, x)]? with | .div .., some n => mkAppN (mkConst (name "in" n)) #[c.k, c.d, c.h, c.t] | _, _ => rflT
    let raw := mkApp2 (mkConst ``AluOp.apply) ia[1]! (natList vs)
    let v := c.stat pc x (match op with | .mov => vs.head! | _ => raw)
    quiet ``Go.alu (pc + 1) (s.set x v) [(`op, ia[1]!), (`x, ia[2]!), (`as, ia[3]!), (`ns, natList vs), (`hs, refls (natList vs)), (`hl, rflT), (`hu, hu)]
  | (none, .unpack _ ds a) =>
    let v ← opv c s a ia[3]!
    let w := ia[1]!
    let s' := (ds.zipIdx).foldl (fun (s : St) (r, i) => s.set r (c.stat pc r (mkApp3 (mkConst ``bits) v (mkNatMul (nat i) w) w))) s
    quiet ``Go.unpack (pc + 1) s' [(`ds, ia[2]!), (`w, w), (`v, v), (`a, ia[3]!), (`ha, refl v)]
  | (none, .ld _ (.sp .param) w [x] (.imm A)) =>
    let off := A - 262144
    let W := nat w
    let prop ← do
      let o := nat off
      let one := nat 1
      let mul := mkNatMul W one
      let md (a b : Expr) := mkApp6 (mkConst ``HMod.hMod [.zero, .zero, .zero]) natT natT natT (mkApp2 (mkConst ``instHMod [.zero]) natT (mkConst ``Nat.instMod)) a b
      let eq0 (a : Expr) := mkApp3 (mkConst ``Eq [.succ .zero]) natT a (nat 0)
      let lt := mkApp4 (mkConst ``LT.lt [.zero]) natT (mkConst ``instLTNat) (nat 0) W
      let le := mkApp4 (mkConst ``LE.le [.zero]) natT (mkConst ``instLENat) (add o mul) (nat 40)
      pure (mkAnd lt (mkAnd (eq0 (md (nat 8) mul)) (mkAnd (eq0 (md o mul)) le)))
    let hs ← mkDecideProof prop
    quiet ``Go.arg (pc + 1) (s.set x (c.stat pc x (nat 0))) [(`off, nat off), (`w, W), (`x, nat x), (`hs, hs)]
  | (none, .ld _ _ _ ds a) =>
    let addr ← opv c s a ia[5]!
    answered ``Go.ld ds [(`sp, ia[2]!), (`w, ia[3]!), (`ds, ia[4]!), (`a, ia[5]!), (`addr, addr), (`ha, refl addr)]
  | (none, .st _ _ _ a xs) =>
    let addr ← opv c s a ia[4]!
    let vs ← many xs ia[5]!
    plain ``Go.st [(`sp, ia[2]!), (`w, ia[3]!), (`a, ia[4]!), (`xs, ia[5]!), (`addr, addr), (`vs, natList vs), (`ha, refl addr), (`hx, refls (natList vs))]
  | (none, .atom _ _ _ _ x a [cc]) =>
    let addr ← opv c s a ia[6]!
    let [ce] ← listOf ia[7]! | throwError "atom"
    let v ← opv c s cc ce
    answered ``Go.atom [x] [(`op, ia[4]!), (`x, ia[5]!), (`a, ia[6]!), (`c, ce), (`addr, addr), (`v, v), (`ha, refl addr), (`hx, refl v), (`hop, mkApp2 (mkConst ``Eq.refl [.succ .zero]) natT (nat 1))]
  | (none, .mapa x a r) =>
    let v ← opv c s a ia[2]!
    let r' ← opv c s r ia[3]!
    answered ``Go.mapa [x] [(`x, ia[1]!), (`a, ia[2]!), (`c, ia[3]!), (`v, v), (`r, r'), (`ha, refl v), (`hr, refl r')]
  | (none, .shfl _ x p a y z mk) =>
    let v ← opv c s a ia[4]!; let bv ← opv c s y ia[5]!; let cv ← opv c s z ia[6]!; let mkv ← opv c s mk ia[7]!
    let ne ← mkDecideProof (← mkAppM ``Ne #[nat x, nat p])
    answered ``Go.shfl [x] [(`md, ia[1]!), (`x, ia[2]!), (`p, ia[3]!), (`a, ia[4]!), (`y, ia[5]!), (`z', ia[6]!), (`mk, ia[7]!), (`v, v), (`bv, bv), (`cv, cv), (`hk, refl mkv), (`ha, refl v), (`hb, refl bv), (`hz, refl cv), (`hpb, none'), (`hpx, ne)]
  | (none, .redux _ _ x a mk) =>
    let v ← opv c s a ia[4]!; let mkv ← opv c s mk ia[5]!
    answered ``Go.redux [x] [(`op, ia[1]!), (`e0, ia[2]!), (`x, ia[3]!), (`a, ia[4]!), (`mk, ia[5]!), (`v, v), (`hk, refl mkv), (`ha, refl v)]
  | (none, .vote _ x a false mk) =>
    let v ← opv c s a ia[3]!; let mkv ← opv c s mk ia[5]!
    answered ``Go.vote [x] [(`md, ia[1]!), (`x, ia[2]!), (`a, ia[3]!), (`mk, ia[5]!), (`v, v), (`hk, refl mkv), (`ha, refl v)]
  | (none, .bar ..) => plain ``Go.bar []
  | (none, .cluArrive _) => plain ``Go.arr []
  | (none, .cluWait) => plain ``Go.await []
  | (none, .mbInit a n) =>
    let addr ← opv c s a ia[1]!; let v ← opv c s n ia[2]!
    plain ``Go.mbInit [(`a, ia[1]!), (`c, ia[2]!), (`addr, addr), (`v, v), (`ha, refl addr), (`hv, refl v)]
  | (none, .arrive _ _ x a n tx) =>
    let addr ← opv c s a ia[4]!; let v ← opv c s n ia[5]!; let txv ← opv c s tx ia[6]!
    answered ``Go.expect [x] [(`x, ia[3]!), (`a, ia[4]!), (`c, ia[5]!), (`e, ia[6]!), (`addr, addr), (`v, v), (`tx, txv), (`ha, refl addr), (`hv, refl v), (`he, refl txv)]
  | (none, .waitLoop _ _ x a _ q [(_, y, _), (_, _, _)] p _ _) =>
    let addr ← opv c s a ia[4]!; let v ← opv c s q ia[6]!
    let nn (a b : Nat) := mkNot (mkApp3 (mkConst ``Eq [.succ .zero]) natT (nat a) (nat b))
    let hd ← mkDecideProof (mkAnd (nn x y) (mkAnd (nn x p) (nn y p)))
    plain ``Go.poll [(`x, ia[3]!), (`y, nat y), (`p, nat p), (`a, ia[4]!), (`c, ia[6]!), (`addr, addr), (`v, v), (`ha, refl addr), (`hv, refl v), (`hx, none'), (`hy, none'), (`hpb, none'), (`hd, hd)]
  | (none, .cpBulk _ _ dst src (.bytes e) (some mb) none false) =>
    let e1 ← opv c s dst ia[3]!; let e2 ← opv c s src ia[4]!
    let sz ← whnf ia[5]!; let mbe ← whnf ia[6]!
    let ee := sz.appArg!; let fe := mbe.appArg!
    let e3 ← opv c s e ee; let e4 ← opv c s mb fe
    plain ``Go.copy [(`a, ia[3]!), (`c, ia[4]!), (`e, ee), (`f, fe), (`dst, e1), (`src, e2), (`m, e3), (`mb, e4), (`ha, refl e1), (`hv, refl e2), (`he, refl e3), (`hf, refl e4)]
  | (none, .fence _) =>
    let f ← whnf ia[1]!
    quiet ``Go.fence (pc + 1) s [(`w, f.appArg!)]
  | (none, .exit) =>
    let (q, T) ← rule ``Go.exit ((`n, nat 0) :: base)
    return (T, 1, q)
  | (none, .bra q) => quiet ``Go.jump q s [(`q, nat q)]
  | (some (r, y), .bra q) =>
    let some w := s.vals[r]? | throwError "guard"
    let pc0 := if y then pc + 1 else q
    let pc1 := if y then q else pc + 1
    let (T0, n0, p0) ← exec c pc0 s false
    let (T1, n1, p1) ← exec c pc1 s false
    let n := max n0 n1
    let up (n' : Nat) (T p : Expr) (pc : Nat) : MetaM Expr := do
      let p ← if n' == n then pure p else pure (← rule ``Go.up [(`k, c.k), (`d, c.d), (`t, c.t), (`l, c.l), (`n, nat n'), (`n', nat n), (`pc, nat pc), (`b, s.b), (`T, T), (`h, p), (`hc, rflT)]).1
      dn p (nat n) pc s.b T
    let p0 ← up n0 T0 p0 pc0
    let p1 ← up n1 T1 p1 pc1
    let (p, T) ← rule (if y then ``Go.bra else ``Go.braNot) ([(`n, nat n), (`r, nat r), (`w, w), (`q, nat q), (`hr, refl w), (`T0, T0), (`T1, T1), (`no, if y then p0 else p1), (`yes, if y then p1 else p0)] ++ base)
    return (T, n + 1, p)
  | _ => throwError "line {pc} has no rule"

/-! ## Declarations -/

def define (n : Lean.Name) (type value : Expr) : MetaM Unit := do
  let type ← instantiateMVars type
  let value ← instantiateMVars value
  addDecl (.defnDecl { name := n, levelParams := [], type, value, hints := .abbrev, safety := .safe })

def prove (n : Lean.Name) (type value : Expr) : MetaM Unit := do
  let t0 ← IO.monoMsNow
  let d : Declaration := .thmDecl { name := n, levelParams := [], type := ← instantiateMVars type, value := ← instantiateMVars value }
  match (← getEnv).addDeclCore 0 100000 d none with
  | .ok env => setEnv env
  | .error e => logInfo m!"{n}: {e.toMessageData {}}"
  let t1 ← IO.monoMsNow
  if t1 - t0 > 5000 then logInfo m!"{n} {t1 - t0} ms"

/-- The static registers, in an order in which each asks only for those before. -/
def statics (i : Info) : MetaM Unit := do
  let kT := mkConst ``KLaunch
  withLocalDeclD `k kT fun k => withLocalDeclD `t (mkApp (mkConst ``Thread) k) fun t => do
    let mut done : Set' := (({} : Set').insert 0).insert 1 |>.insert 2 |>.insert 3
    let c1 := mkAppN (mkConst ``Fin.val) #[mkApp (mkConst ``KLaunch.nctas) k, mkApp3 (mkConst ``Prod.fst [.zero, .zero]) (mkApp (mkConst ``Fin) (mkApp (mkConst ``KLaunch.nctas) k)) (mkApp (mkConst ``Fin) (mkApp (mkConst ``KLaunch.nthreads) k)) t]
    let c2 := mkAppN (mkConst ``Fin.val) #[mkApp (mkConst ``KLaunch.nthreads) k, mkApp3 (mkConst ``Prod.snd [.zero, .zero]) (mkApp (mkConst ``Fin) (mkApp (mkConst ``KLaunch.nctas) k)) (mkApp (mkConst ``Fin) (mkApp (mkConst ``KLaunch.nthreads) k)) t]
    let say (r : Nat) (v : Expr) : MetaM Unit := do define (name "v" r) (← mkForallFVars #[k, t] natT) (← mkLambdaFVars #[k, t] v)
    say 0 (mkApp2 (mkConst ``rk) k c1); say 1 (mkApp2 (mkConst ``rw_) k c1); say 2 c2; say 3 (nat 8)
    let mut todo := i.tab.ops
    while !todo.isEmpty do
      let mut next := #[]
      for (p, x, os) in todo do
        if os.all done.contains then
          let some n := i.tab.stat[(p, x)]? | throwError "static {p}"
          let v ← match srcLine i.src p with
            | (_, .ld _ _ w [_] (.imm A)) => pure (mkApp3 (mkConst ``par) k (nat (A - 262144)) (nat w))
            | _ => value i.src k t (fun _ => throwError "static {p}") (.op p x (os.map .stat))
          say n v
          done := done.insert n
        else next := next.push (p, x, os)
      if next.size == todo.size then throwError "statics: {next.size}"
      todo := next

/-- One cut point. -/
def segment (i : Info) (counts : Std.HashMap Nat Nat) (pc : Nat) : MetaM Nat := do
  let rs := i.live.getD pc #[]
  let encl := i.loops.getD pc []
  let isHead := i.heads.contains pc
  let arity (h : Nat) := (i.args h).size
  withLocalDecl `k .implicit (mkConst ``KLaunch) fun k => withLocalDecl `d .implicit (mkConst ``KDecoded) fun d => withLocalDecl `t .implicit (mkApp (mkConst ``Thread) k) fun t =>
  withLocalDeclD `h (mkApp2 (mkConst ``Setup) k d) fun h => withLocalDeclD `F natT fun F => withLocalDeclD `l natT fun l => withLocalDeclD `hl (mkApp4 (mkConst ``LE.le [.zero]) natT (mkConst ``instLENat) l F) fun hl => do
  let recDecls : Array (Lean.Name × (Array Expr → MetaM Expr)) := encl.toArray.zipIdx.map fun (x, j) => ((`rec).appendIndexAfter j, fun _ => pure (fnT (arity x)))
  withLocalDeclsD recDecls fun recs => do
  let bankOf (x : Nat) (args : Array Expr) : MetaM Expr := do
    (i.live.getD x #[]).foldrM (fun r b => return cons (nat r) (← i.at k t x args r) b) nilE
  let goT (l n : Expr) (x : Nat) (args : Array Expr) (T : Expr) : MetaM Expr := return mkAppN (mkConst ``Go) #[k, d, t, l, n, nat x, ← bankOf x args, T]
  let argDecls (x : Nat) : Array (Lean.Name × (Array Expr → MetaM Expr)) := (i.tab.cuts.getD x default).args.map fun (_, n) => ((`r).appendIndexAfter n, fun _ => pure natT)
  let hrecT (x : Nat) (r : Expr) : MetaM Expr := withLocalDeclsD (argDecls x) fun args => do mkForallFVars args (← goT l (nat 0) x args (mkAppN r args))
  let hrecDecls : Array (Lean.Name × (Array Expr → MetaM Expr)) := (encl.toArray.zip recs).zipIdx.map fun ((x, r), j) => ((`hr).appendIndexAfter j, fun _ => hrecT x r)
  withLocalDeclsD hrecDecls fun hrecs => withLocalDeclsD (argDecls pc) fun args => do
    let mut vals : Std.HashMap Nat Expr := {}
    for r in rs do vals := vals.insert r (← i.at k t pc args r)
    let ctx : Ctx := { info := i, k, d, t, h, F, l, hl, strong := isHead, recs := (encl.zip (recs.toList.zip hrecs.toList)), self := pc, counts }
    let (T, n, p) ← exec ctx pc { vals, b := ← bankOf pc args } true
    let one := if isHead then "B" else "T"
    let oneGo := if isHead then "goB" else "go"
    define (i.name one pc) (← mkForallFVars (#[k, t, F] ++ recs ++ args) treeT) (← mkLambdaFVars (#[k, t, F] ++ recs ++ args) T)
    let Tapp := mkAppN (mkConst (i.name one pc)) (#[k, t, F] ++ recs ++ args)
    let ps := #[k, d, t, h, F, l, hl] ++ recs ++ hrecs
    prove (i.name oneGo pc) (← mkForallFVars (ps ++ args) (← goT (if isHead then succE l else l) (nat n) pc args Tapp)) (← mkLambdaFVars (ps ++ args) p)
    if isHead then
      if n > 4000 then throwError "{n} quiet records"
      -- the rounds
      let outer := recs.pop
      let houter := hrecs.pop
      let Fn := fnT args.size
      let motive := Expr.lam `n natT Fn .default
      let zero ← mkLambdaFVars args (mkConst ``Tree.more)
      withLocalDeclD `n natT fun nn => do
        let succ ← withLocalDeclD `j natT fun j => withLocalDeclD `ih Fn fun ih => do mkLambdaFVars (#[j, ih] ++ args) (mkApp (mkConst ``Tree.tau) (mkAppN (mkConst (i.name "B" pc)) (#[k, t, F] ++ outer ++ #[ih] ++ args)))
        let recE (n : Expr) := mkAppN (mkConst ``Nat.rec [.succ .zero]) #[motive, zero, succ, n]
        define (i.name "T" pc) (← mkForallFVars (#[k, t, F] ++ outer ++ #[nn] ++ args) treeT) (← mkLambdaFVars (#[k, t, F] ++ outer ++ #[nn]) (recE nn))
        let TH (n : Expr) (as : Array Expr) := mkAppN (mkConst (i.name "T" pc)) (#[k, t, F] ++ outer ++ #[n] ++ as)
        let lvE (x : Expr) := mkApp2 (mkConst ``lv) l x
        let stmt (x : Expr) := do mkForallFVars args (← goT (lvE x) (nat 0) pc args (TH x args))
        let base ← mkLambdaFVars args (← rule ``Go.zero [(`k, k), (`d, d), (`t, t), (`n, nat 0), (`pc, nat pc), (`b, ← bankOf pc args), (`T, TH (nat 0) args)]).1
        let step ← withLocalDeclD `j natT fun j => do
          withLocalDeclD `ih (← stmt j) fun ih => do
            let ups ← (encl.toArray.pop.zip (outer.zip houter)).mapM fun (x, r, hr) => withLocalDeclsD (argDecls x) fun as => do
              mkLambdaFVars as (← rule ``Go.low [(`k, k), (`d, d), (`t, t), (`l, l), (`n, nat 0), (`pc, nat x), (`b, ← bankOf x as), (`T, mkAppN r as), (`l', lvE j), (`h, mkAppN hr as), (`hl, mkApp2 (mkConst ``lv_le) l j)]).1
            let next := mkAppN (mkConst (i.name "T" pc)) (#[k, t, F] ++ outer ++ #[j])
            let one := mkAppN (mkConst (i.name "goB" pc)) (#[k, d, t, h, F, lvE j, mkAppN (mkConst ``lv_le') #[l, F, j, hl]] ++ outer ++ #[next] ++ ups ++ #[ih] ++ args)
            let b ← bankOf pc args
            let BT := mkAppN (mkConst (i.name "B" pc)) (#[k, t, F] ++ outer ++ #[next] ++ args)
            let (p, _) ← rule ``Go.low [(`k, k), (`d, d), (`t, t), (`l, succE (lvE j)), (`n, nat n), (`pc, nat pc), (`b, b), (`T, BT), (`l', lvE (succE j)), (`h, one), (`hl, mkApp2 (mkConst ``lv_succ) l j)]
            let (p, _) ← rule ``Go.up [(`k, k), (`d, d), (`t, t), (`l, lvE (succE j)), (`n, nat n), (`n', QbE), (`pc, nat pc), (`b, b), (`T, BT), (`h, p), (`hc, rflT)]
            mkLambdaFVars (#[j, ih] ++ args) (← rule ``Go.tau [(`k, k), (`d, d), (`t, t), (`l, lvE (succE j)), (`n, nat 0), (`pc, nat pc), (`b, b), (`T, BT), (`h, p)]).1
        let mot ← withLocalDeclD `x natT fun x => do mkLambdaFVars #[x] (← stmt x)
        let pf := mkAppN (mkConst ``Nat.rec [.zero]) #[mot, base, step, nn]
        prove (i.name "go" pc) (← mkForallFVars (#[k, d, t, h, F, l, hl] ++ outer ++ houter ++ #[nn] ++ args) (← goT (lvE nn) (nat 0) pc args (TH nn args))) (← mkLambdaFVars (#[k, d, t, h, F, l, hl] ++ outer ++ houter ++ #[nn] ++ args) (mkAppN pf args))
    return n

def info : MetaM Info := do
  let .ok d := decodeKernelText text | throwError "decode"
  return analyse d.body.toArray
/-- Write the static values. -/
elab "#statics" : command => Command.liftTermElabM do statics (← info)
/-- Write the trees of all cuts, in the order of the walk. -/
elab "#walk" : command => Command.liftTermElabM do
  let i ← info
  let mut counts : Std.HashMap Nat Nat := {}
  for pc in i.order do
    let n ← try segment i counts pc catch ex => throwError "at cut {pc}: {ex.toMessageData}"
    counts := counts.insert pc n
end Lachesis.TopK.Gen
