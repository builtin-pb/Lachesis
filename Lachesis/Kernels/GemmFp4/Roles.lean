import Kernels.GemmFp4.Contract
import Kernels.GemmFp4.Tape

/-! # The threads of a CTA, by what they do

A thread's path depends on its CTA's place in the pair, on its warp and on whether its lane is the one the warp's elections
pick. Epilogue warps 1 to 3 take one path, so their number stays a variable (`Role.w = 1`). The kernel's registers are named
by the numbers they hold: the launch's (`V.K`, …), the tile's and step's, and the rings' places. -/
namespace Lachesis.GemmFp4
open Front Static
open Flow (Term Value)

/-! The variables of the symbolic runs. -/
namespace V
@[match_pattern] abbrev tid := 0       -- the thread's index in its CTA
@[match_pattern] abbrev w := 1         -- its warp, one of the epilogue's 1 to 3
@[match_pattern] abbrev z := 2         -- the cluster
@[match_pattern] abbrev C := 3         -- how many clusters there are
@[match_pattern] abbrev K := 4         -- terms of a sum
@[match_pattern] abbrev tm := 5        -- `out`'s CTAs along the rows
@[match_pattern] abbrev tn := 6        -- its tiles along the columns
@[match_pattern] abbrev m1 := 7        -- the divider by the tiles along the rows: multiplier, divisor, shifts
@[match_pattern] abbrev d1 := 8
@[match_pattern] abbrev a1 := 9
@[match_pattern] abbrev b1 := 10
@[match_pattern] abbrev m2 := 11       -- the divider by the tiles along the columns
@[match_pattern] abbrev d2 := 12
@[match_pattern] abbrev a2 := 13
@[match_pattern] abbrev b2 := 14
@[match_pattern] abbrev alpha := 15    -- the scale's address
@[match_pattern] abbrev steps := 16    -- steps of 256 terms a tile
@[match_pattern] abbrev all := 17      -- tiles in the grid
@[match_pattern] abbrev at_ := 18      -- this turn's tile
@[match_pattern] abbrev next := 19     -- the next turn's
@[match_pattern] abbrev row := 20      -- this turn's half tile of rows
@[match_pattern] abbrev col := 21      -- and its tile of columns
@[match_pattern] abbrev row' := 22     -- the next turn's
@[match_pattern] abbrev col' := 23
@[match_pattern] abbrev k := 24        -- the step
@[match_pattern] abbrev s := 25        -- its place in the input ring, or the strip's in the staging ring
@[match_pattern] abbrev p := 26        -- the parity the MMA warp waits for there
@[match_pattern] abbrev p' := 27       -- the parity the loaders wait for there
@[match_pattern] abbrev u := 28        -- the accumulator of the turn, 0 or 1
@[match_pattern] abbrev v := 29        -- the other one
@[match_pattern] abbrev acc := 30      -- whether the first multiply adds
@[match_pattern] abbrev left := 31     -- strips left after this one
@[match_pattern] abbrev past := 32     -- this strip less 8, in 32 bits
@[match_pattern] abbrev t := 33        -- the accumulator of the epilogue's next turn, once it has moved on
end V

/-- What sets a thread's path. -/
structure Role where
  rank : Nat
  w : Nat
  win : Bool
  deriving DecidableEq, Repr

namespace Role
variable (r : Role)

def warp : Term := if r.w = 1 then .var V.w else .lit r.w

/-- What the launch gives the eight special registers the code reads. -/
def start : Fields := [(0,some (.var V.tid)),(1,some (.lit r.rank)),(2,some (.lit r.rank)),(3,some (.var V.z)),
  (4,some (.lit 2)),(5,some (.lit 1)),(6,some (.lit 2)),(7,some (.var V.C))]

/-- What a load of the parameters returns, by its line. -/
def param' : Nat → List Value
  | 0 | 6 | 7 => [some (.lit 0)]
  | 3 => [some (.lit 0),some (.lit 0)]
  | 9 => [some (.var V.K)]
  | 14 => [some (.var V.tm)]
  | 15 => [some (.var V.tn)]
  | 16 => [some (.var V.a1),some (.var V.b1)]
  | 17 => [some (.var V.m1)]
  | 18 => [some (.var V.d1)]
  | 19 => [some (.var V.a2),some (.var V.b2)]
  | 20 => [some (.var V.m2)]
  | 21 => [some (.var V.d2)]
  | 22 => [some (.var V.alpha)]
  | 367 | 650 => [some (.lit 0)]
  | _ => []

/-- What a call leaves in its registers: a shuffle the value all lanes offer, an election whether this lane is the one. -/
def reply (pc : Nat) : Instr Term → List Value
  | .shfl _ _ _ (.reg t) .. => [some t,some (.lit 1)]
  | .elect .. => [none,some (.lit r.win.toNat)]
  | .mapa _ (.reg a) (.reg (.lit b)) => [Flow.disp id (some a) 32 (((b : Int) - r.rank) * PTX.ctaSharedWindow)]
  | .ld .. => param' pc
  | _ => []

/-- Which way the branches go that the terms leave open: `more` steps after this one, the epilogue's `early` strip, and the
tests of the warp where it is one of 1 to 3. -/
def choose (more early : Bool) : Nat → Option Bool
  | 296 | 624 | 844 => some more
  | 756 => some !early
  | 39 | 70 | 80 | 95 | 102 | 113 | 148 | 365 | 644 | 648 | 824 | 874 | 877 => some true
  | 214 | 450 | 642 => some false
  | _ => none

/-- The names of computed values. `last`: this is the last turn. -/
def cut (last : Bool) : Nat → Option Term
  | 35 => some r.warp
  | 34 => some (.var V.tid)
  | 151 | 368 | 659 => some (.var V.at_)
  | 154 | 662 => some (.var V.a1)
  | 155 | 663 => some (.var V.b1)
  | 163 | 671 => some (.var V.a2)
  | 164 | 672 => some (.var V.b2)
  | 198 | 440 | 712 => some (.var V.C)
  | 131 => some (.var V.steps)
  | 152 | 369 | 660 => some (.var V.all)
  | 177 | 371 | 685 => some (.lit 1)
  | 171 | 679 => some (.var V.col)
  | 173 | 681 => some (.var V.row)
  | 297 | 632 | 845 => some (.var V.next)
  | 312 | 860 => some (.var V.col')
  | 314 | 862 => some (.var V.row')
  | 318 | 634 | 866 => some (.lit (!last).toNat)
  | _ => none

def config (last more early : Bool) : Static.Config where
  size := 892
  window := r.rank * PTX.ctaSharedWindow
  cut := r.cut last
  reply := r.reply
  choose := choose more early

/-- The registers the loops carry, at the top of a turn, at the top of a step and after the last step. -/
def top : Nat → Option Term
  | 133 | 333 | 604 => some (.var V.at_)
  | 156 | 627 => some (.var V.row)
  | 158 | 629 => some (.var V.col)
  | 168 | 410 => some (.var V.s)
  | 131 => some (.var V.p')
  | 409 => some (.var V.p)
  | 340 => some (.var V.v)
  | 661 | 662 => some (.var V.u)
  | _ => none

def inner : Nat → Option Term
  | 204 | 417 => some (.var V.k)
  | 168 | 410 | 677 => some (.var V.s)
  | 131 => some (.var V.p')
  | 409 => some (.var V.p)
  | 416 => some (.var V.acc)
  | 678 => some (.var V.left)
  | 679 => some (.var V.past)
  | 662 => some (.var V.t)
  | _ => none

end Role

/-- The last line of a role's head, of its part before the inner loop, of the loop's body, of the part after it and of its
tail. -/
structure Lasts where
  (head before body after tail : Nat)

def lasts (w : Nat) : Lasts :=
  if w = 5 then ⟨202,222,296,321,890⟩ else if w = 4 then ⟨442,452,624,637,890⟩ else ⟨714,732,844,870,890⟩

/-- The registers kept at the tops of the loops, after the inner one and after the last turn. -/
structure Outs where
  (top inner mid bottom : List Nat)

/-- What the symbolic runs of a role give: its legs, and the cuts between them. A body has another step after it (`more`),
is the last, or is the epilogue's early strip. -/
structure Legs where
  (head before more final early after last tail : Leg)
  (top inner mid bottom : Cut)

def rebind (over : Nat → Option Term) (xs : Fields) : Fields := xs.map fun (d,v) => (d,(over d).map some |>.getD v)

def derive (code : Nat → Option Flow.Line) (r : Role) (o : Outs) : Option Legs := do
  let l := lasts r.w
  let run (last more early : Bool) (stop : Nat) (out : List Nat) (c : Cut) :=
    walk (r.config last more early) code stop out 800 c.pc (initial c.regs)
  let head ← run false true false l.head o.top ⟨0,Role.start r⟩
  let top := ⟨head.next,rebind Role.top head.regs⟩
  let before ← run false true false l.before o.inner top
  let inner := ⟨before.next,rebind Role.inner before.regs⟩
  let more ← run false true false l.body o.inner inner
  let final ← run false false false l.body o.mid inner
  let early ← run false true true l.body o.inner inner
  let mid := ⟨final.next,rebind Role.inner final.regs⟩
  let after ← run false true false l.after o.top mid
  let last ← run true true false l.after o.bottom mid
  let bottom := ⟨last.next,rebind Role.top last.regs⟩
  let tail ← run true true false l.tail [] bottom
  return ⟨head,before,more,final,early,after,last,tail,top,inner,mid,bottom⟩

end Lachesis.GemmFp4
