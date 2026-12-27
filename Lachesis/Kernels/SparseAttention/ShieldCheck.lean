import Kernels.SparseAttention.ShieldData

/-! # Checking the address calculations

Check each live row at its definition. Numerical rows range over the role's
threads and one independent stage. The other rows are symbolic statements
about an arbitrary word and the arithmetic taking its residue modulo three.
-/

namespace Lachesis.SparseAttention.Shield
open Front Flow

structure Zone where
  lo : Nat
  hi : Nat
  hole : Nat := 0
  deriving DecidableEq

def zone (p : Nat) : Zone :=
  bif Nat.blt p 128 then ⟨0,384,0⟩ else
  bif Nat.blt p 130 then ⟨0,384,1⟩ else
  bif Nat.blt p 2152 then ⟨0,128,0⟩ else
  bif Nat.blt p 2423 then ⟨128,256,0⟩ else
  bif Nat.blt p 2425 then ⟨256,384,0⟩ else
  bif Nat.blt p 2427 then ⟨256,384,2⟩ else
  bif Nat.blt p 2827 then ⟨256,288,0⟩ else
  bif Nat.blt p 2829 then ⟨288,320,0⟩ else
  bif Nat.blt p 2964 then ⟨288,296,0⟩ else
  bif Nat.blt p 2966 then ⟨296,320,0⟩ else
  bif Nat.blt p 2998 then ⟨296,297,0⟩ else
  bif Nat.blt p 3001 then ⟨256,384,0⟩ else
  bif Nat.blt p 3210 then ⟨320,384,0⟩ else ⟨0,384,0⟩

def Zone.has (a : Zone) (x : Nat) : Bool :=
  Nat.ble a.lo x && Nat.blt x a.hi && match a.hole with
    | 1 => !(Nat.beq (x/128) 1)
    | 2 => !(Nat.beq (x/32) 9)
    | _ => true

inductive Tag
  | num
  | counter
  | scale (base part : Nat)
  | stage
  deriving DecidableEq

def Row.tag (e : Row) : Tag := match e.v with
  | .counter => .counter
  | .scale r j => .scale r j
  | .stage => .stage
  | _ => .num

def hasTag (p r : Nat) (tag : Tag) : Bool :=
  (find p r).any fun e => decide (e.tag = tag)

def valAt (p key : Nat) (lane : Bool) (x v r : Nat) : Option Nat :=
  (find p r).bind fun e =>
    if (Nat.beq e.base 0 || Nat.beq e.base key) && (!e.byLane || lane)
    then e.eval x (bif Nat.beq e.base 0 then 0 else v)
    else none

def rowS (p key : Nat) (lane : Bool) (x v : Nat) : Src Nat → Option Nat
  | .reg r => valAt p key lane x v r
  | .imm n | .shared n => some n
  | .disp r w j => (valAt p key lane x v r).map fun y => ofInt w ((y : Int) + j)

def rowL (p key : Nat) (lane : Bool) (x v : Nat) : List (Src Nat) → Option (List Nat)
  | [] => some []
  | a :: as => match rowS p key lane x v a, rowL p key lane x v as with
    | some y, some ys => some (y :: ys)
    | _, _ => none

def allAt (p key : Nat) (lane : Bool) (f : Nat → Nat → Bool) : Bool :=
  let each := fun x => bif Nat.beq key 0 then f x 0 else (List.range 3).all (f x)
  bif lane then (List.range ((zone p).hi - (zone p).lo)).all fun i => each ((zone p).lo + i)
  else each 0

def counterSet (p r : Nat) : Flow.Line → Bool
  | (none, .alu .mov a [.imm 0]) => Nat.beq r a
  | (none, .alu .mov a [.reg b]) | (none, .alu (.add 32) a [.reg b, .imm _]) =>
    Nat.beq r a && hasTag p b .counter
  | _ => false

def scaleSet (p r b j : Nat) : Flow.Line → Bool
  | (none, .alu (.mulHi 32 false) a [.reg c, .imm n]) =>
      Nat.beq r a && Nat.beq j 0 && Nat.beq b c && Nat.beq n 2863311531 && hasTag p b .counter
  | (none, .alu (.shr 32 false) a [.reg c, .imm 1]) =>
      Nat.beq r a && Nat.beq j 1 && hasTag p c (.scale b 0)
  | (none, .alu (.mulLo 32) a [.reg c, .imm 3]) =>
      Nat.beq r a && Nat.beq j 2 && hasTag p c (.scale b 1)
  | _ => false

def stageSet (p r : Nat) : Flow.Line → Bool
  | (none, .alu (.sub 32) a [.reg b, .reg c]) =>
      Nat.beq r a && hasTag p c (.scale b 2)
  | _ => false

def numSet (p : Nat) (e : Row) : Flow.Line → Bool
  | (none, .alu o r as) =>
    Nat.beq r e.r && Nat.beq as.length o.arity &&
    allAt p e.base e.byLane fun x v =>
      (rowL p e.base e.byLane x v as).any fun ns =>
        (o.unspec ns).isNone && e.eval x v == some (o.apply ns)
  | (none, .mapa r a u) =>
    Nat.beq r e.r && allAt p e.base e.byLane fun x v =>
      rowS p e.base e.byLane x v u == some 0 &&
      (rowS p e.base e.byLane x v a).any fun y =>
        Nat.blt y (2^24) && e.eval x v == some y
  | _ => Nat.beq p 2152 && Nat.beq e.r 2494 && Nat.beq e.base 0 &&
    e.byLane && allAt p 0 true fun x _ => e.eval x 0 == some (x/32)

def givenAt (p : Nat) (e : Row) (l : Flow.Line) : Bool :=
  match e.tag with
  | .num => !Nat.beq e.base e.r && numSet p e l
  | .counter => counterSet p e.r l
  | .scale b j => !Nat.beq b e.r && scaleSet p e.r b j l
  | .stage => !Nat.beq e.r 0 && stageSet p e.r l

noncomputable def rowGiven (e : Row) : Bool :=
  Nat.beq e.a 126 || givenAt (e.a - 1) e (line (e.a - 1))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem rows_given : rows.all rowGiven = true := by decide +kernel

end Lachesis.SparseAttention.Shield
