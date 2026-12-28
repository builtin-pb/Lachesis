import Proofs.Kit.Flow.Arith
import Proofs.Kit.Flow.Silent
import Proofs.Kit.Sym
import Proofs.Kit.Ordinary
import Proofs.Kit.Warp.Uniform

/-!
# The text run symbolically, from one place to the next

`walk` runs the lines from a place on, on registers that are terms over numbered numbers, until it comes to a place where it is told to stop. It goes round loops whose count is a number, takes a branch it cannot reckon as it is told to (`dir`), and reads what it is told to (`say`); both are written down (`Log.owes`) for whoever uses the path. All that a line leaves unknown gets a number of its own, named by its step (`told`). The path has every step, so a run that is at the path's first step at `i` is at its `o`-th step at `i + o`.
-/

namespace Lachesis.MegaMhc
open Front Flow

/-! ## Registers -/

/-- The registers, as a tree by their numbers. -/
inductive Bank
  | nil
  | node (v : Option Term) (l r : Bank)
  deriving Repr, Inhabited, DecidableEq

namespace Bank
def get : Bank → Nat → Option Term
  | nil, _ => none
  | node v l r, n => match n with
    | 0 => v
    | m + 1 => bif Nat.beq (m % 2) 0 then l.get (m / 2) else r.get (m / 2)

def set : Nat → Bank → Nat → Term → Bank
  | 0, b, _, _ => b
  | f + 1, b, n, t => match b, n with
    | nil, 0 => node (some t) nil nil
    | node _ l r, 0 => node (some t) l r
    | nil, m + 1 => bif Nat.beq (m % 2) 0 then node none (set f nil (m / 2) t) nil else node none nil (set f nil (m / 2) t)
    | node v l r, m + 1 => bif Nat.beq (m % 2) 0 then node v (set f l (m / 2) t) r else node v l (set f r (m / 2) t)

/-- A bank with the register. -/
def put (b : Bank) (n : Nat) (t : Term) : Bank := set 13 b n t
def ofList (l : List (Nat × Term)) : Bank := l.foldl (fun b (n, t) => b.put n t) nil
end Bank

/-- The number of the `k`-th register that a path's `o`-th step writes. -/
def told (o k : Nat) : Nat := 1000 + 8 * o + k

def rd (b : Bank) : Src Nat → Option Term
  | .reg r => b.get r
  | .imm n => some (.lit n)
  | .shared n => some (.lit n)
  | .disp r w k => (b.get r).map fun
    | .lit n => .lit (ofInt w (n + k))
    | t => .disp t w k

/-- A term of at most `n` parts. -/
def _root_.Lachesis.Flow.Term.fuel : Term → Nat → Option Nat
  | .lit _, n | .var _, n => bif Nat.beq n 0 then none else some (n - 1)
  | .unary _ x, n | .part x _ _, n | .disp x _ _, n => bif Nat.beq n 0 then none else fuel x (n - 1)
  | .binary _ x y, n => bif Nat.beq n 0 then none else (fuel x (n - 1)).bind (fuel y)
  | .ternary _ x y z, n => bif Nat.beq n 0 then none else ((fuel x (n - 1)).bind (fuel y)).bind (fuel z)

/-- `k` of a number that is reckoned first. -/
def force {α : Type} (n : Nat) (k : Nat → α) : α := match n with | 0 => k 0 | m + 1 => k (m + 1)

/-- An operation of a sure result on terms, folded where all are numbers. A copy is what it copies, and a conjunction with 0 is 0. -/
def fold (op : AluOp) : List Term → Option Term
  | [.lit a] => force (op.apply [a]) fun n => some (.lit n)
  | [x] => match op with | .mov => some x | _ => some (.unary op x)
  | [.lit a, .lit b] => force (op.apply [a, b]) fun n => some (.lit n)
  | [.lit 0, y] => match op with | .and _ => some (.lit 0) | _ => some (.binary op (.lit 0) y)
  | [x, y] => some (.binary op x y)
  | [.lit a, .lit b, .lit c] => force (op.apply [a, b, c]) fun n => some (.lit n)
  | [x, y, z] => some (.ternary op x y z)
  | _ => none

/-- The term that a line of arithmetic leaves, or the number of its step. -/
def comp (o : Nat) (op : AluOp) (ts : List Term) : Term × Bool :=
  bif detOp op then match fold op ts with
    | some (.lit n) => (.lit n, true)
    | some t => match t.fuel 60 with | some _ => (t, true) | none => (.var (told o 0), false)
    | none => (.var (told o 0), false)
  else (.var (told o 0), false)

def rds (b : Bank) : List (Src Nat) → Option (List Term)
  | [] => some []
  | a :: as => match rd b a with
    | none => none
    | some t => match rds b as with | none => none | some ts => some (t :: ts)

/-- What a path needs of the numbers: that a term is 0 or not, or that two terms are one number. -/
inductive Owe
  | way (t : Term) (on : Bool)
  | same (t u : Term)
  deriving Repr, DecidableEq

/-- A step that does something: which it is, its line, its guard where that is not known, and its operands. -/
structure Item where
  o : Nat
  pc : Nat
  on : Option (Term × Bool)
  args : List Term
  deriving Repr, DecidableEq

structure Log where
  items : List Item
  owes : List (Nat × Owe)
  len : Nat
  pc : Nat
  bank : Bank
  deriving Repr, Inhabited

structure Cfg where
  /-- Which way a branch goes whose guard is no number. -/
  dir : Nat → Term → Option Bool := fun _ _ => none
  /-- What the `k`-th register that a line writes is taken to hold. -/
  say : Nat → Nat → List Term → Option Term := fun _ _ _ => none
  stop : Nat → Bool

abbrev Line := Guard Nat × Instr Nat



def putAll (b : Bank) (ds : List Nat) (f : Nat → Term) : Bank := (ds.zipIdx.foldl (fun b (d, k) => b.put d (f k)) b)

/-- What the next step does: the place, the registers, the item and what it owes. -/
def move (cfg : Cfg) (o pc : Nat) (b : Bank) : Line → Option (Nat × Bank × List Item × List (Nat × Owe))
  | (g, i) =>
  let gd : Option (Option Bool × Term × Bool) := match g with
    | none => some (some true, .lit 1, true)
    | some (d, pos) => (b.get d).map fun
      | .lit n => (some ((n != 0) == pos), .lit n, pos)
      | t => (none, t, pos)
  gd.bind fun (known, t, pos) =>
  match known, i with
  | some false, _ => some (pc + 1, b, [], [])
  | some true, .bra q => some (q, b, [], [])
  | none, .bra q => (cfg.dir pc t).map fun a => (bif a == pos then q else pc + 1, b, [], [(o, .way t a)])
  | some true, .alu op d xs => (rds b xs).map fun ts =>
      let (t, ok) := comp o op ts
      let is := bif ok then [] else [⟨o, pc, none, ts⟩]
      match cfg.say pc 0 ts with
      | some u => (pc + 1, b.put d u, is, [(o, .same t u)])
      | none => (pc + 1, b.put d t, is, [])
  | none, .alu op d xs => (rds b xs).bind fun ts => (b.get d).map fun old =>
      let (u, ok) := comp o op ts
      bif ok then (pc + 1, b.put d (bif pos then .ternary .selp u old t else .ternary .selp old u t), [], [])
      else (pc + 1, b.put d (.var (told o 0)), [⟨o, pc, some (t, pos), ts⟩], [])
  | some true, .unpack w ds a => (rd b a).map fun t => (pc + 1, putAll b ds fun k => (Flow.part id (some t) (k * w) w).getD t, [], [])
  | _, _ => (rds b i.srcs).bind fun ts =>
      let ds := i.dsts
      let item : Item := ⟨o, pc, known.elim (some (t, pos)) fun _ => none, ts⟩
      match known with
      | some _ => some (pc + 1, putAll b ds fun k => (cfg.say pc k ts).getD (.var (told o k)), [item], (ds.zipIdx.filterMap fun (_, k) => (cfg.say pc k ts).map fun t => (o, Owe.same (.var (told o k)) t)))
      | none => (ds.mapM b.get).map fun _ => (pc + 1, putAll b ds fun k => .var (told o k), [item], [])

def walk (cfg : Cfg) (code : Nat → Line) : Nat → Nat → Nat → Bank → Option Log
  | 0, _, _, _ => none
  | f + 1, o, pc, b => (move cfg o pc b (code pc)).bind fun (q, b', is, ws) =>
    bif cfg.stop q then some ⟨is, ws, o + 1, q, b'⟩
    else (walk cfg code f (o + 1) q b').map fun r => { r with items := is ++ r.items, owes := ws ++ r.owes }

end Lachesis.MegaMhc
