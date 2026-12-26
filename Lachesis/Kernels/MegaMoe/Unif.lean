import Kernels.MegaMoe.Follow
import Proofs.Kit.Warp.Uniform

/-!
# Which numbers the lanes of a warp share

`uv v`: the lanes of a warp have the same number `v` whenever they are together. `cv p`: at line `p` they are together. From a line where they part until they are together again at line `jn p`, no line meets and no shared number changes. The tables are found by `inferU` (untrusted) and checked by `scanU`. -/

namespace Lachesis.MegaMoe
open Front Flow

/-- The loads of a task's words, which its warps read lane by lane. That the lanes read alike is a premise here, and that they leave the scheduler's last loop alike. -/
def infoLoad (p : Nat) : Bool := [1379, 1380, 1383, 1688, 1689, 2068, 2075, 2076, 2446, 2453, 2920, 2921, 2928, 2929].contains p

structure Un where
  uv : Nat → Bool
  cv : Nat → Bool
  jn : Nat → Nat

namespace Un
variable (U : Un)

def tm : Term → Bool
  | .lit _ => true
  | .var v => U.uv v
  | .unary _ x | .part x _ _ | .disp x _ _ => tm x
  | .binary _ x y => tm x && tm y
  | .ternary _ x y z => tm x && tm y && tm z

def src (b : Bk) (a : Src Nat) : Bool := match rd b a with | some t => U.tm t | none => false

/-- Whether the `k`-th number that line `p` gives is the same for all lanes. -/
def gives (p : Nat) (b : Bk) (k : Nat) : Bool := match line p with
  | (none, .shfl .idx d q _ x (.imm 31) _) => Nat.beq k 0 && !Nat.beq d q && U.src b x
  | (none, .redux ..) | (none, .vote ..) => Nat.beq k 0
  | (none, .elect d q _) => Nat.beq k 0 && !Nat.beq d q
  | (none, .ld .weak (.sp .param) _ _ (.disp r _ _)) => U.src b (.reg r)
  | (none, .ld .weak (.sp .param) _ _ (.imm _)) => true
  | (none, .ld .weak (.sp .shared) ..) => infoLoad p
  | (none, .spin ..) => Nat.beq p 2677 && Nat.blt 1 k
  | (none, .alu o _ xs) => detOp o && xs.all (U.src b)
  | _ => false

def phiOk (b : Bk) (q : Nat) : Bool := match cutOf q with
  | none => true
  | some B => B.bank.all fun (x, t) => match t with
    | .var v => !(own B v && U.uv v) || (match look b x with | some u => U.tm u | none => false)
    | _ => true
def noPhi (q : Nat) : Bool := match cutOf q with
  | none => true
  | some B => (List.range (B.hi - B.lo)).all fun j => !U.uv (B.lo + j)
def into (j q : Nat) : Bool := (Nat.beq q j && U.cv j) || (!U.cv q && Nat.beq (U.jn q) j) || Nat.ble len q

/-- What all lanes offer alike. -/
def alike (b : Bk) : Instr Nat → Bool
  | .bar x _ _ => U.src b x
  | .alloc a n | .dealloc a n => U.src b a && U.src b n
  | .tcLd _ _ _ a _ _ => U.src b a
  | _ => true

def lineU (p : Nat) (b : Bk) : Bool :=
  let (g, i) := line p
  let ss := Warp.succs p g i
  ((List.range (Instr.dsts i).length).all fun k => !U.uv (ans p k) || (U.cv p && U.gives p b k)) &&
  if U.cv p then
    (i.mask.isNone || (g.isNone && U.alike b i)) &&
    (if isJump i && !(match g with | none => true | some (c, _) => U.src b (.reg c)) then ss.all fun q => U.into (U.jn p) q && U.noPhi q
     else ss.all fun q => U.phiOk (evolve p b) q)
  else i.mask.isNone && ss.all fun q => U.into (U.jn p) q && U.noPhi q

def scanU : Nat → Nat → Bk → Nat → Bool
  | 0, _, _, _ => false
  | f + 1, p, b, stop => U.lineU p b && (Nat.ble stop p || scanU f (p + 1) (evolve p b) stop)
end Un

end Lachesis.MegaMoe
