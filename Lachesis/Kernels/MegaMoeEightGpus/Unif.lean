import Kernels.MegaMoeEightGpus.Scan
import Proofs.Kit.Warp.Uniform

/-!
# Which numbers the lanes of a warp share

`uv v`: the lanes of a warp have the same number `v` whenever they are together. `cv p`: at line `p` they are together. From a line where they part until they are together again at line `jn p`, no line meets and no shared number changes. The tables are found by `inferU` (untrusted) and checked by `scanU`. -/

namespace Lachesis.MegaMoeEightGpus
open Front Flow

/-- The loads of a task's words, which its warps read lane by lane. That the lanes read alike is a premise here, and that they leave the scheduler's last loop alike. -/
def infoLoad (p : Nat) : Bool := [1223, 1224, 1288, 1638, 1639, 2101, 2108, 2109, 2492, 2499, 3438, 3439, 3446, 3447].contains p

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
  | (none, .elect d q m) => Nat.beq k 0 && !Nat.beq d q && U.src b m
  | (none, .ld .weak (.sp .param) _ _ (.disp r _ _)) => U.src b (.reg r)
  | (none, .ld .weak (.sp .param) _ _ (.imm _)) => true
  | (none, .ld .weak (.sp .shared) ..) => infoLoad p
  | (none, .spin ..) => (Nat.beq p 3092) && Nat.blt 1 k
  | (none, .alu o _ xs) => detOp o && xs.all (U.src b)
  | _ => false

/-- Block `q`'s own numbers that are shared come from shared numbers, by a way that brings the bank `b` and, unset maybe, `m`. -/
def phiOk (b : Bk) (m : May) (q : Nat) : Bool := match cutOf q with
  | none => true
  | some B => B.all.all fun (x, t) => match t with
    | .var v => !(owns B v && U.uv v) || (match look b x with | some u => U.tm u | none => match find m x with | some (u, _) => U.tm u | none => false)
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

/-- The mask of a meeting names all lanes. -/
def whole (b : Bk) (i : Instr Nat) : Bool := match i.mask with
  | none => true
  | some a => match rd b a with
    | some (.lit n) | some (.unary .mov (.lit n)) => Nat.beq (n % 2 ^ 32) full
    | _ => false

def lineU (p : Nat) (b : Bk) (m : May) : Bool :=
  let (g, i) := line p
  let ss := Warp.succs p g i
  ((List.range (Instr.dsts i).length).all fun k => !U.uv (ans p k) || (U.cv p && U.gives p b k)) &&
  if U.cv p then
    (i.mask.isNone || (g.isNone && U.alike b i && whole b i)) &&
    (if isJump i && !(match g with | none => true | some (c, _) => U.src b (.reg c)) then ss.all fun q => U.into (U.jn p) q && U.noPhi q
     else ss.all fun q => U.phiOk (evolve p b) m q)
  else i.mask.isNone && ss.all fun q => U.into (U.jn p) q && U.noPhi q

def scanU (m : May) : Nat → Nat → Bk → Nat → Bool
  | 0, _, _, _ => false
  | f + 1, p, b, stop => U.lineU p b m && (Nat.ble stop p || scanU m f (p + 1) (evolve p b) stop)
end Un

end Lachesis.MegaMoeEightGpus
