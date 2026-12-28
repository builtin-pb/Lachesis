import Kernels.MegaMhc.Walk
import Kernels.MegaMhc.Text

/-! # The paths of the text's roles -/

namespace Lachesis.MegaMhc
open Front Flow

/-- The lines that a call runs: the text's, and past them the wait for the calls before and the jump to the first. -/
noncomputable def lines (i : Nat) : Line := bif Nat.beq i 4186 then (none, .asyncWait .start) else bif Nat.beq i 4187 then (none, .bra 0) else text.line i

/-! The numbers below 1000 that the registers are terms of:

| 0 | the thread in its block | 9 | the split that a producer is at |
| 1 | its lane | 10 | the task of Norm |
| 2 | the block | 11 | that task's pair of rows |
| 3 | the warp | 13, 14 | the tile and the place in it of split 9 |
| 4 | the first column of the block's Tensor Memory | 15 | the ticket |
| 5 | the thread's number in the preparing loops | 16 | the token that Mix is at |
| 6, 7, 8 | the tiles, the groups of Mix, the groups of Norm | 200 … | the words of the host's parameters | -/

/-- The number of the parameter word at `a`. -/
def par (a : Nat) : Nat := 200 + 64 * (a / 262144 - 9) + a % 262144 / 4

/-- What a path takes a line to leave: the host's parameters and the numbers above by their numbers, whether the lane is elected, and what `more` says. -/
def tells (code : Nat → Line) (el : Bool) (more : Nat → Option Term) (pc k : Nat) (ts : List Term) : Option Term :=
  match (code pc).2, ts with
  | .elect .., _ => bif Nat.beq k 1 then some (.lit (bif el then 1 else 0)) else none
  | .ld _ (.sp .param) w .., [.lit a] => some (.var (par (a + w * k)))
  | _, _ => bif Nat.beq k 0 then more pc else none

/-- Where the numbers above are first had. -/
def named : List (Nat × Term) := [(12, .var 3), (466, .var 4), (191, .var 5), (16, .var 6), (188, .var 7), (332, .var 8), (3700, .var 16), (3911, .var 15), (3915, .var 10), (3920, .var 11),
  (3934, .binary (.shl 32) (.var 11) (.lit 1)), (3935, .binary (.shr 32 false) (.var 11) (.lit 5)),
  (1294, .var 13), (1296, .var 14), (1354, .var 13), (1356, .var 14), (1471, .var 13), (1473, .var 14), (3579, .var 13)]

def word (more : List (Nat × Term)) (pc : Nat) : Option Term := (more ++ named).findSome? fun (p, t) => bif Nat.beq p pc then some t else none

def isAt (l : List Nat) (pc : Nat) : Bool := l.any (Nat.beq pc)

/-- A term of the warp's number alone. -/
def _root_.Lachesis.Flow.Term.ofWarp : Term → Bool
  | .lit _ => true
  | .var i => Nat.beq i 3
  | .unary _ x | .part x _ _ | .disp x _ _ => ofWarp x
  | .binary _ x y => ofWarp x && ofWarp y
  | .ternary _ x y z => ofWarp x && ofWarp y && ofWarp z

/-- The ways of warp `w`: what its number says of them, and of the others `l`. -/
def dirs (w : Nat) (l : List (Nat × Bool)) (pc : Nat) (t : Term) : Option Bool :=
  bif t.ofWarp then some (t.eval (fun _ => w) != 0) else l.findSome? fun (p, b) => bif Nat.beq p pc then some b else none

/-- The path from `pc` to one of `til`, of warp `w`. -/
def path (w : Nat) (el : Bool) (more : List (Nat × Term)) (ways : List (Nat × Bool)) (pc : Nat) (head : List (Nat × Term)) (til : List Nat) (code : Nat → Line) : Option Log :=
  walk { say := tells code el (word more), dir := dirs w ways, stop := isAt til } code 40000 0 pc (.ofList head)

end Lachesis.MegaMhc
