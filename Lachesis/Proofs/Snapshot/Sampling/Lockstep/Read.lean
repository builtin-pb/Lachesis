import Proofs.Snapshot.Sampling.Lockstep.Phase
import Lean

/-!
# Reading a kernel's lines

These elaborators find a line in the table of a sweep `S`, choose its lemma and discharge the static checks. `on : On C a u`
places thread `u` at any line `a ≤ p` from which the code only goes forward to `p`.

* `at% S on p : On C p u`;
* `line% S on p q`: the equation of line `p`, each register read at `C q` where no line up to `q` writes it; `line% S on p q [h, …]`: with each
  `h : V (C m) u x = v` put in, wherever the line reads `x` as `C m` has it;
* `fall% S on p h : On C (p + 1) u` and `jump% S on p h : On C t u`, past a branch `@x bra t`, from `h : V (C m) u x = 0`
  or `≠ 0` at any checkpoint `m` where `x` is the same;
* `skip% S on p q : On C q u ↔ V (C p) u x = 0`: who runs line `q` of the body skipped by the branch at `p`;
* `store% S on p q`: the numbers line `p` stores, in memory after the next barrier, registers read at `C q`;
* `kept% S h q : V (C q) u x = v`, from `h : V (C p) u x = v` where no line between writes `x`;
* `fix% S snd on x p : V (C p) u x = K.val c u x`, of a register `x` that the launch fixes, from `snd : Sound W K (C b)`;
* `least% S on p q`: over a phase starting at `p` that only takes minima into one word, from the word's number before, that it
  holds the least after the next barrier, as signed numbers go.
-/

namespace Lachesis.Lockstep
open Front hiding Line
open Project Flow Warp

variable {ℓ : KLaunch} {d : KDecoded} {T : Table d} {c : Fin ℓ.nctas} {b e p q : Nat} {u : Fin ℓ.nthreads}

namespace Sweep
variable {C : Nat → Cfg ℓ.nthreads} {r : Nat → Fin ℓ.nthreads → StepOut Loc}

/-- A computation under a predicate either gives its result or leaves the old one. -/
theorem alu_if (S : Sweep T c b e C r) (lo : b ≤ p) (hi : p < e) (on : On C p u) {o : AluOp} {x y : Nat} {a : Bool}
    {xs : List (Src Nat)} (line : T.line p = some (some (y, a), .alu o x xs)) :
    (Act (C p) u (some (y, a)) → o.gives (xs.map (arg (C p) u)) (V (C (p + 1)) u x) = true) ∧
      (¬Act (C p) u (some (y, a)) → V (C (p + 1)) u x = V (C p) u x) :=
  ⟨S.alu lo hi on line, fun no => by rw [V, (S.idles lo hi on line no).2]; rfl⟩

theorem fell_pos (S : Sweep T c b e C r) (lo : b ≤ p) (hi : p < e) (on : On C p u) {x t : Nat}
    (line : T.line p = some (some (x, true), .bra t)) (h : V (C p) u x = 0) : On C (p + 1) u :=
  S.fell lo hi on line (by simpa using h)

theorem fell_neg (S : Sweep T c b e C r) (lo : b ≤ p) (hi : p < e) (on : On C p u) {x t : Nat}
    (line : T.line p = some (some (x, false), .bra t)) (h : V (C p) u x ≠ 0) : On C (p + 1) u :=
  S.fell lo hi on line (by simpa using h)

theorem taken_pos (S : Sweep T c b e C r) (lo : b ≤ p) (hi : p < e) (on : On C p u) {x t : Nat}
    (line : T.line p = some (some (x, true), .bra t)) (te : t ≤ e) (h : V (C p) u x ≠ 0) : On C t u :=
  (S.taken lo hi on line (by simpa using h)).1 te

theorem taken_neg (S : Sweep T c b e C r) (lo : b ≤ p) (hi : p < e) (on : On C p u) {x t : Nat}
    (line : T.line p = some (some (x, false), .bra t)) (te : t ≤ e) (h : V (C p) u x = 0) : On C t u :=
  (S.taken lo hi on line (by simpa using h)).1 te

theorem taken_all (S : Sweep T c b e C r) (lo : b ≤ p) (hi : p < e) (on : On C p u) {t : Nat}
    (line : T.line p = some (none, .bra t)) (te : t ≤ e) : On C t u :=
  (S.taken lo hi on line trivial).1 te

theorem skip_pos (S : Sweep T c b e C r) (lo : b ≤ p) (on : On C p u) {x t : Nat}
    (line : T.line p = some (some (x, true), .bra t)) (pq : p < q) (qt : q < t) (hi : q ≤ e)
    (within : T.inner (p + 1) q = true) : On C q u ↔ V (C p) u x = 0 := by
  simpa using S.skip lo on line pq qt hi within

theorem skip_neg (S : Sweep T c b e C r) (lo : b ≤ p) (on : On C p u) {x t : Nat}
    (line : T.line p = some (some (x, false), .bra t)) (pq : p < q) (qt : q < t) (hi : q ≤ e)
    (within : T.inner (p + 1) q = true) : On C q u ↔ V (C p) u x ≠ 0 := by
  simpa using S.skip lo on line pq qt hi within

theorem moves (S : Sweep T c b e C r) {x : Nat} (free : T.free x p q = true) (lo : b ≤ p) (pq : p ≤ q) (hi : q ≤ e) :
    ∀ u, V (C p) u x = V (C q) u x := fun u => (S.kept free lo pq hi u).symm

theorem fresh (S : Sweep T c b e C r) (lo : b ≤ p) (hi : p < e) (on : On C p u)
    (bar : T.line p = some (none, .bar (.imm 0) (.imm 0) .sync)) (k n : Nat) : Calm (C (p + 1)) c T k n :=
  fun v fp kd h => absurd h ((S.bar lo hi on bar).2.2 v fp kd)

variable {W : Written T} {K : Fixed T} in
/-- A register the launch fixes, where a thread stands. -/
theorem fixed {x : Nat} (S : Sweep T c b e C r)
    (snd : Sound (c := c) W K (C b)) (lo : b ≤ p) (hi : p ≤ e) (on : On C p u) {l : Flow.Line} (line : T.line p = some l) (fixed : K.set.testBit x = true)
    (known : (W.known p).testBit x = true) : V (C p) u x = K.val c u x :=
  (S.sound snd lo hi).value on (List.getElem?_eq_some_iff.mp ((T.at_ p).trans line)).1 fixed known

end Sweep

namespace Read

theorem min_eq (a b : Nat) : Nat.min a b = if a ≤ b then a else b := Nat.min_def ..

open Lean Meta Elab
open Lean.Elab.Term (TermElabM elabTerm elabTermEnsuringType synthesizeSyntheticMVarsNoPostponing)

/-- What the elaborators know of the sweep. -/
structure Scene where
  (S on T b e C u : Expr)
  (a : Nat)

def nat? (x : Expr) : MetaM (Option Nat) := do
  let x ← instantiateMVars x
  match ← getNatValue? x with
  | some n => return n
  | none =>
    if x.hasFVar || x.hasMVar then return (← whnfD x).rawNatLit?
    return (← ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) x)).rawNatLit?

def nat! (x : Expr) : MetaM Nat := do
  let some n ← nat? x | throwError "not a line number: {x}"
  return n

def kernel (x : Expr) : MetaM Expr := do ofExceptKernelException (Kernel.whnf (← getEnv) (← getLCtx) x)

/-- A closed term evaluated by the kernel, down to constructors and numerals. -/
partial def evaluated (x : Expr) : MetaM Expr := do
  if (← inferType x).isSort then return x
  let x ← kernel x
  if let some n := x.rawNatLit? then return mkNatLit n
  let .const f _ := x.getAppFn | return x
  let some (.ctorInfo info) := (← getEnv).find? f | return x
  let args := x.getAppArgs
  let mut out := args.extract 0 info.numParams
  for y in args.extract info.numParams args.size do out := out.push (← evaluated y)
  if f == ``Int.ofNat then
    if let some n := ← nat? out[0]! then return toExpr (n : Int)
  return mkAppN x.getAppFn out

/-- `x = true` where the kernel computes so. -/
def checked? (x : Expr) : MetaM (Option Expr) := do
  let x ← instantiateMVars x
  if x.hasFVar then
    return none
  if (← kernel x).isConstOf ``Bool.true then
    return some (mkExpectedPropHint (← mkEqRefl (mkConst ``Bool.true)) (← mkEq x (mkConst ``Bool.true)))
  return none

/-- `x ≤ y`, for numbers by computation, else from the context. -/
def le (x y : Expr) : TermElabM Expr := do
  let goal ← mkAppM ``LE.le #[x, y]
  if let (some a, some b) := (← getNatValue? x, ← getNatValue? y) then
    unless a ≤ b do throwError "line {a} is past line {b}"
    return ← mkAppOptM ``Nat.le_of_ble_eq_true #[x, y, ← mkEqRefl (mkConst ``Bool.true)]
  let g ← elabTermEnsuringType (← `(by omega)) goal
  synthesizeSyntheticMVarsNoPostponing
  instantiateMVars g

def lt (p : Nat) (x : Expr) : TermElabM Expr := do
  return mkExpectedPropHint (← le (toExpr (p + 1)) x) (← mkAppM ``LT.lt #[toExpr p, x])

/-- A term given, its type known. -/
def given (x : TSyntax `term) : TermElabM Expr := do
  let x ← elabTerm x none
  synthesizeSyntheticMVarsNoPostponing
  instantiateMVars x

/-- The scene of a sweep, from the place of a thread in it. -/
def sceneOf (S on : Expr) : TermElabM Scene := do
  let ty ← whnfR (← instantiateMVars (← inferType S))
  unless ty.isAppOf ``Sweep do throwError "not a sweep: {ty}"
  let args := ty.getAppArgs
  let ty' ← instantiateMVars (← inferType on)
  unless ty'.isAppOf ``On do throwError "not a thread's place: {ty'}"
  let args' := ty'.getAppArgs
  return ⟨S, on, args[2]!, args[4]!, args[5]!, args[6]!, args'[3]!, ← nat! args'[2]!⟩

def scene (S on : TSyntax `term) : TermElabM Scene := do sceneOf (← given S) (← given on)

namespace Scene
variable (s : Scene)

/-- The thread's place at line `p`. -/
def place (p : Nat) : TermElabM Expr := do
  if s.a = p then
    return mkExpectedPropHint s.on (← mkAppM ``On #[s.C, toExpr p, s.u])
  let a := toExpr s.a
  let on := mkExpectedPropHint s.on (← mkAppM ``On #[s.C, a, s.u])
  let some within ← checked? (← mkAppM ``Table.inner #[s.T, a, toExpr p])
    | throwError "between lines {s.a} and {p} a branch leaves"
  mkAppM ``Sweep.join #[s.S, ← le s.b a, ← le a (toExpr p), ← le (toExpr p) s.e, within, on]

/-- Line `p`: its guard, its instruction, and the equation saying so. -/
def line (p : Nat) : MetaM (Expr × Expr × Expr) := do
  let x ← mkAppM ``Table.line #[s.T, toExpr p]
  let l ← kernel x
  unless l.isAppOf ``Option.some do throwError "no line {p}"
  let l ← kernel l.appArg!
  let g ← evaluated l.appFn!.appArg!
  let i ← kernel l.appArg!
  let rhs ← mkAppM ``some #[← mkAppM ``Prod.mk #[g, i]]
  return (g, i, mkExpectedPropHint (← mkEqRefl rhs) (← mkEq x rhs))

/-- `∀ v, V (C y) v x = V (C z) v x`, where no line between writes `x`. -/
def moved (x : Expr) (y z : Nat) : TermElabM (Option Expr) := do
  let (lo, hi) := (toExpr (min y z), toExpr (max y z))
  let some free ← checked? (← mkAppM ``Table.free #[s.T, x, lo, hi]) | return none
  return some (← mkAppM (if y < z then ``Sweep.moves else ``Sweep.kept) #[s.S, free, ← le s.b lo, ← le lo hi, ← le hi s.e])

/-- The registers `x` read at a checkpoint `C m`, as `(C m, x)`. -/
partial def reads (C t : Expr) (found : Array (Expr × Expr)) : Array (Expr × Expr) :=
  if t.isAppOfArity ``V 4 && t.getAppArgs[1]!.isApp && t.getAppArgs[1]!.appFn! == C then
    let key := (t.getAppArgs[1]!, t.getAppArgs[3]!)
    reads C t.getAppArgs[2]! (if found.contains key then found else found.push key)
  else match t with
    | .app f a => reads C a (reads C f found)
    | .lam _ t b _ | .forallE _ t b _ => reads C b (reads C t found)
    | .mdata _ a | .proj _ _ a => reads C a found
    | _ => found

/-- For each register `t` reads at a checkpoint and no line writes between there and `q`, that it is the same at `C q`. -/
def movesTo (t : Expr) (q : Nat) : TermElabM (Array Expr) := do
  let mut out := #[]
  for (at_, x) in reads s.C t #[] do
    if x.hasLooseBVars || at_.hasLooseBVars then continue
    let some m ← nat? at_.appArg! | continue
    if m = q then continue
    let some same ← s.moved x m q | continue
    out := out.push same
  return out

end Scene

/-- `h` with its operands' values written out. -/
def operands : List Lean.Name := [``arg_reg, ``arg_imm, ``arg_shared, ``arg_disp, ``act_none, ``act_pos, ``act_neg, ``not_not, ``ne_eq,
  ``List.map_cons, ``List.map_nil, ``List.zipIdx_cons, ``List.zipIdx_nil, ``List.forall_mem_cons, ``List.not_mem_nil,
  ``IsEmpty.forall_iff, ``implies_true, ``true_implies, ``List.exists_mem_cons_iff, ``false_and, ``exists_false, ``or_false, ``and_false, ``true_and, ``and_true, ``zero_add, ``Nat.zero_mul, ``Nat.pow_zero, ``Nat.div_one, ``add_zero,
  ``List.length_cons, ``List.length_nil]

/-- `h` with its operation written out. -/
def operations : List Lean.Name := [``ite_true, ``ite_false, ``Bool.false_eq_true, ``decide_eq_true_eq, ``Int.ofNat_le, ``Int.ofNat_lt,
  ``Int.natCast_inj, ``Int.natCast_eq_zero, ``bne_iff_ne, ``beq_iff_eq, ``Nat.ofNat_lt_cast, ``Nat.cast_lt_ofNat, ``Nat.ofNat_le_cast, ``Nat.cast_le_ofNat, ``ne_eq, ``min_eq, ``Nat.shiftRight_eq_div_pow, ``Nat.shiftLeft_eq]

def simplify (ty : Expr) (eqs defs : List Lean.Name) (more : Array Expr := #[]) : MetaM Simp.Result := do
  let mut thms : SimpTheorems := {}
  for n in eqs do thms ← thms.addConst n
  for h in more do thms ← thms.add (.other `move) #[] h
  for n in defs do thms ← thms.addDeclToUnfold n
  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  return (← simp ty ctx #[← Simp.getSimprocs]).1

/-- `ty` with its operands' values and its operations written out, and each register read at `C q` where it is the same. -/
def Scene.written (s : Scene) (ty : Expr) (q : Nat) : TermElabM Simp.Result := do
  let r ← simplify ty operands []
  let ty := r.expr.replace fun x =>
    if x.isApp && x.appFn! == s.C && x.appArg!.isAppOfArity ``HAdd.hAdd 6 then
      (do pure (mkApp s.C (toExpr ((← x.appArg!.getAppArgs[4]!.nat?) + 1)))) else none
  let r := { r with expr := ty }
  r.mkEqTrans (← simplify ty operations [``AluOp.apply, ``Cmp.on, ``Cmp.test] (← s.movesTo ty q))

def Scene.write (s : Scene) (h : Expr) (q : Nat) : TermElabM Expr := do
  let ty ← instantiateMVars (← inferType h)
  let r ← s.written ty q
  return mkExpectedPropHint (mkApp4 (mkConst ``Eq.mp [.zero]) ty r.expr (← r.getProof) h) r.expr

/-- The number of the array's first address, and that it is so. -/
def Scene.base (s : Scene) : TermElabM (Expr × Expr) := do
  let base ← mkAppM ``Table.base #[s.T]
  let some n := (← kernel base).rawNatLit? | throwError "the array's address is no number"
  return (mkNatLit n, mkExpectedPropHint (← mkEqRefl (mkNatLit n)) (← mkEq base (mkNatLit n)))

/-- `h` with the array's first address as a number. -/
def Scene.based (s : Scene) (h : Expr) : TermElabM Expr := do
  let base ← mkAppM ``Table.base #[s.T]
  let (n, _) ← s.base
  return mkExpectedPropHint h ((← instantiateMVars (← inferType h)).replace fun x => if x == base then some n else none)

/-- A place's equation, by the instruction there. -/
def Scene.equation (s : Scene) (p : Nat) : TermElabM Expr := do
  let on ← s.place p
  let (g, i, line) ← s.line p
  let lo ← le s.b (toExpr p)
  let hi ← lt p s.e
  let base := #[s.S, lo, hi, on, line]
  let always := base.push (mkConst ``trivial)
  if g.isAppOf ``some then
    unless i.isAppOf ``Instr.alu do throwError "a predicate at line {p}"
    return ← mkAppM ``Sweep.alu_if base
  match i.getAppFn.constName! with
  | ``Instr.alu =>
    if (← kernel (← mkAppM ``detOp #[i.getAppArgs[1]!])).isConstOf ``Bool.true then
      return ← mkAppM ``Sweep.alu_eq (always.push (← mkEqRefl (mkConst ``Bool.true)))
    mkAppM ``Sweep.alu always
  | ``Instr.approx => mkAppM ``Sweep.approx always
  | ``Instr.unpack => mkAppM ``Sweep.unpack always
  | ``Instr.shfl => mkAppM ``Sweep.shfl base
  | ``Instr.redux => mkAppM ``Sweep.redux base
  | ``Instr.ld =>
    let w := i.getAppArgs[2]!
    if w.isAppOf ``Win.sp && w.appArg!.isConstOf ``Space.shared then
      return ← s.based (← mkAppM ``Sweep.ld_shared always)
    mkAppM ``Sweep.ld always
  | _ => throwError "line {p} has no equation: {i}"

/-- The branch at line `p`: whether it goes where its predicate holds (`none`: always), and its target. -/
def Scene.branch (s : Scene) (p : Nat) : TermElabM (Option Bool × Expr × Expr) := do
  let (g, i, line) ← s.line p
  unless i.isAppOf ``Instr.bra do throwError "line {p} is no branch"
  let sign := if g.isAppOf ``some then some (g.appArg!.appArg!.isConstOf ``Bool.true) else none
  return (sign, i.appArg!, line)

/-- `h`, about a register at any checkpoint, at `C p`; and whether it says the register is 0. -/
def Scene.known (s : Scene) (h : Expr) (p : Nat) : TermElabM (Bool × Expr) := do
  let ty ← whnfR (← instantiateMVars (← inferType h))
  let (zero, eq) := if ty.isAppOf ``Not then (false, ty.appArg!) else (true, ty)
  let some (_, v, _) := eq.eq? | throwError "not about a register: {ty}"
  unless v.isAppOfArity ``V 4 do throwError "not about a register: {ty}"
  let args := v.getAppArgs
  let m ← nat! args[1]!.appArg!
  if m = p then return (zero, h)
  let some same ← s.moved args[3]! p m | throwError "register {args[3]!} is written between lines {p} and {m}"
  return (zero, ← mkAppM (if zero then ``Eq.trans else ``ne_of_eq_of_ne) #[mkApp same args[2]!, h])

def number (x : TSyntax `term) : TermElabM Nat := do
  let x ← elabTermEnsuringType x (mkConst ``Nat)
  synthesizeSyntheticMVarsNoPostponing
  nat! x

elab "at% " S:term:max on:term:max p:term:max : term => do
  let s ← scene S on
  s.place (← number p)

/-- A fact `h : V (C m) v x = _`, its register and its checkpoint. -/
def fact (h : TSyntax `term) : TermElabM (Expr × Expr × Nat) := do
  let h ← given h
  let ty ← whnf (← instantiateMVars (← inferType h))
  let some (_, l, _) := ty.eq? | throwError "not a register's value: {h}"
  unless l.isAppOfArity ``V 4 do throwError "not a register's value: {h}"
  return (mkExpectedPropHint h ty, l, ← nat! l.getAppArgs[1]!.appArg!)

/-- The fact at `C n`, if no line between writes its register. -/
def Scene.held (s : Scene) (f : Expr × Expr × Nat) (n : Nat) : TermElabM (Option Expr) := do
  let (h, l, m) := f
  if n = m then return some h
  let some same ← s.moved l.getAppArgs[3]! n m | return none
  return some (← mkEqTrans (mkApp same l.getAppArgs[2]!) h)

/-- The facts `hs` at `C q` and wherever `t` reads their registers. -/
def Scene.facts (s : Scene) (hs : Array (TSyntax `term)) (t : Expr) (q : Nat) : TermElabM (Array Expr) := do
  let mut out := #[]
  for h in hs do
    let f ← fact h
    let read ← (reads s.C t #[]).filterMapM fun (at_, x) => if x == f.2.1.getAppArgs[3]! then nat? at_.appArg! else return none
    for n in (read.push q).toList.eraseDups do
      if let some h ← s.held f n then out := out.push h
  return out

syntax known := " [" term,* "]"

elab "line% " S:term:max on:term:max p:term:max q:term:max hs:(known)? : term => do
  let s ← scene S on
  let q ← number q
  let h ← s.write (← s.equation (← number p)) q
  let some hs := hs | return h
  let `(known| [$hs,*]) := hs | Elab.throwUnsupportedSyntax
  let ty ← inferType h
  let r ← simplify ty operations [] (← s.facts hs ty q)
  return mkExpectedPropHint (mkApp4 (mkConst ``Eq.mp [.zero]) ty r.expr (← r.getProof) h) r.expr

elab "fall% " S:term:max on:term:max p:term:max h:term:max : term => do
  let s ← scene S on
  let p ← number p
  let (sign, _, line) ← s.branch p
  let some sign := sign | throwError "line {p} always branches"
  let (zero, h) ← s.known (← given h) p
  unless zero == sign do throwError "the branch at line {p} is taken"
  let h ← mkAppM (if sign then ``Sweep.fell_pos else ``Sweep.fell_neg) #[s.S, ← le s.b (toExpr p), ← lt p s.e, ← s.place p, line, h]
  return mkExpectedPropHint h (← mkAppM ``On #[s.C, toExpr (p + 1), s.u])

elab "jump% " S:term:max on:term:max p:term:max h:(ppSpace colGt term:max)? : term => do
  let s ← scene S on
  let p ← number p
  let (sign, t, line) ← s.branch p
  let base := #[s.S, ← le s.b (toExpr p), ← lt p s.e, ← s.place p, line, ← le t s.e]
  let some sign := sign | return ← mkAppM ``Sweep.taken_all base
  let some h := h | throwError "the branch at line {p} has a predicate"
  let (zero, h) ← s.known (← given h) p
  if zero == sign then throwError "the branch at line {p} is not taken"
  mkAppM (if sign then ``Sweep.taken_pos else ``Sweep.taken_neg) (base.push h)

elab "skip% " S:term:max on:term:max p:term:max q:term:max : term => do
  let s ← scene S on
  let p ← number p
  let q ← number q
  let (sign, t, line) ← s.branch p
  let some sign := sign | throwError "line {p} always branches"
  let some within ← checked? (← mkAppM ``Table.inner #[s.T, toExpr (p + 1), toExpr q])
    | throwError "between lines {p + 1} and {q} a branch leaves"
  let within := mkExpectedPropHint within (← mkEq (← mkAppM ``Table.inner #[s.T, ← mkAppM ``HAdd.hAdd #[toExpr p, toExpr 1], toExpr q])
    (mkConst ``Bool.true))
  mkAppM (if sign then ``Sweep.skip_pos else ``Sweep.skip_neg)
    #[s.S, ← le s.b (toExpr p), ← s.place p, line, ← lt p (toExpr q), ← lt q (toExpr (← nat! t)), ← le (toExpr q) s.e, within]

/-- The entries of a closed list, evaluated. -/
def entries (x : Expr) : MetaM (List Expr) := do
  let x ← evaluated x
  let some (_, xs) := x.listLit? | throwError "not a list: {x}"
  return xs

def numbers (x : Expr) : MetaM (List Nat) := do (← entries x).mapM fun x => nat! x

/-- The next barrier from line `p`. -/
def Scene.barrier (s : Scene) (p : Nat) : TermElabM Nat := do
  let some B := (← numbers (← mkAppM ``Table.bars #[s.T])).find? (p ≤ ·) | throwError "no barrier after line {p}"
  return B

/-- A phase's middle: no barrier line from `p` up to the next one, where the thread arrives. -/
def Scene.phase (s : Scene) (p : Nat) : TermElabM (Nat × Expr × Expr × Expr) := do
  let B ← s.barrier p
  let some none' ← checked? (← mkAppM ``Table.open_ #[s.T, toExpr p, toExpr B]) | throwError "a barrier between {p} and {B}"
  let (_, _, line) ← s.line B
  return (B, none', ← s.place B, line)

elab "store% " S:term:max on:term:max p:term:max q:term:max : term => do
  let s ← scene S on
  let p ← number p
  let q ← number q
  let (B, none', at_, bar) ← s.phase p
  let (g, _, line) ← s.line p
  if g.isAppOf ``some then throwError "a predicate at line {p}"
  let h ← mkAppM ``Sweep.stores #[s.S, ← le s.b (toExpr p), ← s.place p, line, mkConst ``trivial, ← lt p (toExpr B), none', at_, bar,
    ← lt B s.e]
  s.write (← s.based h) q

elab "least% " S:term:max on:term:max p:term:max q:term:max : term => do
  let s ← scene S on
  let p ← number p
  let q ← number q
  let (B, none', at_, bar) ← s.phase p
  let some first := (← numbers (← mkAppM ``Table.between #[s.T, toExpr p, toExpr B])).head? | throwError "nothing is written"
  let (_, i, _) ← s.line first
  unless i.isAppOf ``Instr.atom do throwError "line {first} is no atomic"
  let some a ← nat? (← kernel i.getAppArgs[6]!).appArg! | throwError "the address at line {first} is no number"
  let a := toExpr a
  let M ← kernel (← mkAppM ``Table.leasts #[s.T, toExpr p, toExpr B, a])
  unless M.isAppOf ``Option.some do throwError "a line of the phase writes memory otherwise"
  let M ← evaluated M.appArg!
  let rhs ← mkAppM ``some #[M]
  let list := mkExpectedPropHint (← mkEqRefl rhs) (← mkEq (← mkAppM ``Table.leasts #[s.T, toExpr p, toExpr B, a]) rhs)
  let (n, _) ← s.base
  let (_, _, bar0) ← s.line (p - 1)
  let k := toExpr 4
  let calm ← mkAppM ``Sweep.fresh #[s.S, ← le s.b (toExpr (p - 1)), ← lt (p - 1) s.e, ← s.place (p - 1), bar0, k,
    ← mkAppM ``HSub.hSub #[a, ← mkAppM ``Table.base #[s.T]]]
  let above := mkExpectedPropHint (← le n a) (← mkAppM ``LE.le #[← mkAppM ``Table.base #[s.T], a])
  let out ← mkAppM ``Sweep.leasts #[s.S, ← le s.b (toExpr p), ← le (toExpr p) (toExpr B), ← lt B s.e, above, calm, none', at_, bar, list]
  s.write (← s.based out) q

theorem value_reg {f : Nat → Nat} {x : Nat} : valueOf f (.reg x) = f x := rfl
theorem value_imm {f : Nat → Nat} {n : Nat} : valueOf f (.imm n) = n := rfl
theorem value_shared {f : Nat → Nat} {n : Nat} : valueOf f (.shared n) = n := rfl
theorem value_disp {f : Nat → Nat} {x w : Nat} {k : Int} (h : 0 ≤ k) : valueOf f (.disp x w k) = (f x + k.toNat) % 2 ^ w := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le h
  exact ofInt_natCast w (f x + k)

/-- The equations of register `x` and of those it comes from, down to parameters and special registers. -/
partial def equations (K c t T : Expr) (x : Nat) (seen : List Nat) : TermElabM (List Nat × Array Expr) := do
  if seen.contains x then return (seen, #[])
  let [p] ← numbers (← mkAppM ``Table.defs #[T, toExpr x]) | return (x :: seen, #[])
  let order ← mkAppM ``Fixed.order #[K]
  let any ← mkAppM ``List.any #[order, ← mkAppM ``Nat.beq #[toExpr p]]
  let some listed ← checked? any | return (x :: seen, #[])
  let s : Scene := ⟨K, K, T, K, K, K, K, 0⟩
  let (_, i, line) ← s.line p
  unless i.isAppOf ``Instr.alu do return (x :: seen, #[])
  let mut seen := x :: seen
  let mut out := #[← mkAppM ``Fixed.val_alu #[K, c, t, listed, line]]
  for y in ← registers i.appArg! do
    let (seen', more) ← equations K c t T y seen
    seen := seen'
    out := out ++ more
  return (seen, out)
where
  registers (xs : Expr) : MetaM (List Nat) := do
    (← entries xs).filterMapM fun a => do
      if a.isAppOf ``Src.reg then return some (← nat! a.appArg!)
      if a.isAppOf ``Src.disp then return some (← nat! a.appFn!.appFn!.appArg!)
      return none

/-- `fixed% K c t x`: the number `K.val c t x` of a fixed register, in terms of parameters and special registers. -/
elab "fixed% " K:term:max c:term:max t:term:max x:term:max : term => do
  let K ← elabTerm K none
  let c ← elabTerm c none
  let t ← elabTermEnsuringType t (mkConst ``Nat)
  let x ← number x
  synthesizeSyntheticMVarsNoPostponing
  let K ← instantiateMVars K
  let T := (← whnfR (← instantiateMVars (← inferType K))).getAppArgs[1]!
  let (_, eqs) ← equations K (← instantiateMVars c) (← instantiateMVars t) T x []
  let val ← mkAppM ``Fixed.val #[K, c, t, toExpr x]
  let r ← simplify val ([``value_reg, ``value_imm, ``value_shared, ``value_disp, ``List.map_cons, ``List.map_nil] ++ operations)
    [``AluOp.apply, ``Cmp.on, ``Cmp.test] eqs
  return mkExpectedPropHint (← r.getProof) (← mkEq val r.expr)

/-- `phase% R S snd all p`: the phase at line `p` after the last barrier before it, which everyone passed: `all : ∀ v, On C a v`
places them at a line from which the code goes forward to it. -/
elab "phase% " R:term:max S:term:max snd:term:max all:term:max p:term:max : term => do
  let R ← elabTerm R none
  let snd ← elabTerm snd none
  let p ← number p
  let all ← given all
  let S ← given S
  forallTelescope (← whnfR (← instantiateMVars (← inferType all))) fun us _ => do
    let s ← sceneOf S (mkAppN all us)
    let some B := (← numbers (← mkAppM ``Table.bars #[s.T])).reverse.find? (· < p) | throwError "no barrier before line {p}"
    let (_, _, line) ← s.line B
    let place ← mkLambdaFVars us (← s.place B)
    let ph ← mkAppM ``Phase.start #[R, S, ← le s.b (toExpr B), ← lt B s.e, place, line, toExpr (65536 : Nat)]
    let some none' ← checked? (← mkAppM ``Table.open_ #[s.T, toExpr (B + 1), toExpr p]) | throwError "a barrier between {B} and {p}"
    let h ← mkAppM ``Phase.on #[S, snd, ph, none', ← le s.b (toExpr (B + 1)), ← le (toExpr (B + 1)) (toExpr p), ← le (toExpr p) s.e]
    let ty ← instantiateMVars (← inferType h)
    let xs := ty.getAppArgs
    let n := xs.size
    let D ← evaluated xs[n - 2]!
    let L ← evaluated xs[n - 1]!
    return mkExpectedPropHint h (mkAppN ty.getAppFn ((xs.set! (n - 2) D).set! (n - 1) L))

/-- Evaluates a list of accesses in the goal (`Table.reaches`, `Table.far`). -/
elab "reaches" : tactic => do
  let g ← Tactic.getMainGoal
  let ty ← instantiateMVars (← g.getType)
  let some x := ty.find? fun x => (x.isAppOfArity ``Table.reaches 3 || x.isAppOfArity ``Table.far 3) && !x.hasLooseBVars && !x.hasFVar | throwError "no accesses to evaluate"
  let y ← evaluated x
  Tactic.replaceMainGoal [← g.replaceTargetDefEq (ty.replace fun z => if z == x then some y else none)]

elab "kept% " S:term:max h:term:max q:term:max : term => do
  let S ← given S
  let f ← fact h
  let args := (← whnfR (← instantiateMVars (← inferType S))).getAppArgs
  let q ← number q
  let some h ← Scene.held ⟨S, S, args[2]!, args[4]!, args[5]!, args[6]!, f.2.1.getAppArgs[2]!, f.2.2⟩ f q
    | throwError "a line between {f.2.2} and {q} writes register {f.2.1.getAppArgs[3]!}"
  return h

elab "fix% " S:term:max snd:term:max on:term:max x:term:max p:term:max : term => do
  let s ← scene S on
  let snd ← given snd
  let x ← number x
  let p ← number p
  let args := (← whnfR (← instantiateMVars (← inferType snd))).getAppArgs
  let (W, K) := (args[4]!, args[5]!)
  let (_, _, line) ← s.line p
  let some fixed ← checked? (← mkAppM ``Nat.testBit #[← mkAppM ``Fixed.set #[K], toExpr x]) | throwError "the launch does not fix register {x}"
  let some known ← checked? (← mkAppM ``Nat.testBit #[← mkAppM ``Written.known #[W, toExpr p], toExpr x])
    | throwError "register {x} may not be written before line {p}"
  mkAppM ``Sweep.fixed #[s.S, snd, ← le s.b (toExpr p), ← le (toExpr p) s.e, ← s.place p, line, fixed, known]

end Read
end Lachesis.Lockstep
