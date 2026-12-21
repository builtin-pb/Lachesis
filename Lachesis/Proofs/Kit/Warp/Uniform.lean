import Proofs.Kit.Deterministic
import Front.Kernel
import Front.Prog
import Tools.Search

/-!
# A warp-uniformity check for a decoded kernel's meeting points

The check compares offers made by `Valid` steps. It proves equality of the
membermask across the warp. A uniform immediate other than `full` also
passes the uniformity test. In that case `meetStep` has no result.
Step existence requires a separate proof that the membermask is `full`
and that the operands and addresses meet the instruction's preconditions.

A step which emits a meeting may set `s.fault` if its checks fail, including
`MeetOk`, `ArgOk` or a missing shuffle source. Under `Prog.Met`, the
offers at `Env.meet n` are precisely those made by the lanes at their
`n`-th meeting. The proof of `no_fault` uses the certificate for agreement
of these offers and the returned rendezvous waits for completeness.

**The check** (`Cert.ok`) is a certificate over the decoded code, found by an untrusted search (`infer`) and checked
locally line by line:
* `mask r`: the bits in which register `r` may differ across a warp's lanes at every line where they are together
  (`some 0`: one value, or all none; `none`: any bit);
* `conv p`: line `p` is convergent: the lanes of a warp reach it together, at the same convergent visit;
* `join q`: for a line `q` that is not convergent (inside a region opened by a branch whose predicate is not uniform),
  the convergent line every lane leaving the region reaches.

The local conditions: a convergent meeting has a uniform guard, membermask and checked operand; a line inside a region
meets nothing, writes no register with a bound, and leaves only to its region's join or further inside the region; a
non-uniform branch at a convergent line opens a region whose every successor is its join or inside it; a register
with a bound is written only at convergent lines, under a uniform guard, by an instruction whose result varies only in
the bound's bits, given its operands' bounds and the warp's common instance (`outM`). The soundness theorem (`meet_sites`) says the
lanes' `n`-th meetings then agree on their line and checked operand, given agreement on deallocation addresses.
-/

namespace Lachesis.Warp

open Lachesis Lachesis.Front

set_option linter.unusedVariables false

variable {R : Type}

/-! ## What an instruction writes, and where control goes -/

/-- The registers an instruction's step may change (`Instr.step`): its destinations. -/
def writesOf : Instr R → List R
  | .ld _ _ _ ds _ | .ldNc _ ds _ | .unpack _ ds _ | .tcLd _ _ ds .. | .ldmatrix _ ds _ | .mmaSync _ _ _ _ _ _ ds .. => ds
  | .alu _ d _ | .havoc _ d _ | .approx _ _ d _ | .clcQuery d .. | .atom _ _ _ _ d .. | .arrive _ _ d .. | .test _ d ..
  | .vote _ d .. | .redux _ _ d .. | .activemask d | .mapa d .. | .createPolicy d _ | .bar _ _ (.red _ d _ _) => [d]
  | .waitLoop _ _ d _ _ _ body _ _ _ => d :: body.map (·.2.1)
  | .spin _ _ _ d _ _ _ _ p _ | .casSpin _ _ _ d _ _ _ _ _ p _ => [d, p]
  | .shfl _ d p .. | .elect d p _ => [d, p]
  | _ => []

/-- The lines a step from line `p` may go to: a branch's targets and, guarded, the next line; an exit or `trap` none
unguarded; every other line the next. -/
def succs (p : Nat) (g : Guard R) : Instr R → List Nat
  | .bra t => if g.isNone then [t] else [t, p + 1]
  | .brx _ ts => if g.isNone then ts else ts ++ [p + 1]
  | .exit | .trap => if g.isNone then [] else [p + 1]
  | _ => [p + 1]

/-- A branch: `bra` or `brx`, whose successor the thread chooses. -/
def isBranch : Instr R → Bool
  | .bra _ | .brx .. => true
  | _ => false

/-- The register a branch's choice of successor reads, besides its guard: `brx`'s index. -/
def choiceOf : Instr R → Option R
  | .brx idx _ => some idx
  | _ => none

/-- A special register's bits that may differ across a warp's lanes (`Front.sregOf`): none for the launch's shape, its
grid's identifier and the CTA's place; the low five for `%laneid` and, where the CTA's `x` extent is a multiple of 32 or its only one
(`blk`, a premise of the launch), `%tid.x`, a warp being 32 consecutive threads (S:1656–1658); else any. -/
def sregMask (blk : Bool) : PTX.SReg → Option Nat
  | .ntid _ | .ctaid _ | .nctaid _ | .clusterid _ | .nclusterid _ | .clusterCtaid _ | .clusterNctaid _ | .clusterCtarank
  | .clusterNctarank | .gridid => some 0
  | .laneid => some 31
  | .tid .x => if blk then some 31 else none
  | .tid _ | .lanemask _ => none

/-- The bits from the lowest set bit of `m` up to `w`: where a carry from `m`'s bits may reach. -/
def up (w m : Nat) : Nat := if m % 2 ^ w = 0 then 0 else 2 ^ w - 2 ^ Nat.log2 (m ^^^ (m - 1))

/-- `a` varies in no bit outside `b` (`none`: any bit). -/
def maskLE : Option Nat → Option Nat → Bool
  | _, none => true
  | some a, some b => a &&& b == a
  | none, some _ => false

/-! ## The certificate and its local check -/

/-- The certificate (module doc), indexed by register and line: `mask r`, the bits of `r` that may differ across a
warp's lanes at a line where they are together (`some 0`: uniform; `none`: any); out of range: any, not convergent. -/
structure Cert where
  mask : Array (Option Nat)
  conv : Array Bool
  join : Array Nat
  deriving Repr, Inhabited

namespace Cert

variable (C : Cert)

def M (r : Reg) : Option Nat := C.mask.getD r none
def U (r : Reg) : Bool := C.M r == some 0
def cv (p : Nat) : Bool := C.conv.getD p false
def J (p : Nat) : Nat := C.join.getD p 0

/-- An operand's varying bits: a register's, an address `[r+k]` at width `w` the carries of `r`'s. -/
def srcM : Src Reg → Option Nat
  | .reg r => C.M r
  | .disp r w _ => (C.M r).map (up w)
  | .imm _ | .shared _ => some 0

def srcU (a : Src Reg) : Bool := C.srcM a == some 0

def guardU (g : Guard Reg) : Bool := g.all fun (p, _) => C.U p

/-- Any deterministic computation: uniform on uniform operands. -/
def opDefault (srcs : List (Src Reg)) : Option Nat := if srcs.all C.srcU then some 0 else none

/-- A value varying only in bits below `b` (`m < 2^b`, `b < w`) compared with a constant that is a multiple of `2^b`:
`x < k` and `x ≥ k` (signed or not) have one answer across the warp, the varying low bits never crossing `k`. -/
def lowOnly (mo : Option Nat) (w k : Nat) : Bool := match mo with
  | some m => m == 0 || (Nat.log2 m + 1 < w && k % 2 ^ w % 2 ^ (Nat.log2 m + 1) == 0)
  | none => false

/-- A deterministic computation's varying bits (`AluOp.apply`): bitwise operations bit by bit, an immediate `and`
clearing bits, shifts by an immediate moving them, additions and multiplications carrying upward, a `<` or `≥` against
a constant above the varying bits uniform (`lowOnly`); any other one uniform on uniform operands. -/
def opM : AluOp → List (Src Reg) → Option Nat
  | .mov, [a] => C.srcM a
  | .and w, [a, .imm c] | .and w, [.imm c, a] => (C.srcM a).map fun m => m &&& c % 2 ^ w
  | .and w, [a, b] | .or w, [a, b] | .xor w, [a, b] => do pure (((← C.srcM a) ||| (← C.srcM b)) % 2 ^ w)
  | .not w, [a] => (C.srcM a).map (· % 2 ^ w)
  | .shl w, [a, .imm k] => (C.srcM a).map fun m => (m <<< Nat.min (k % 2 ^ 32) w) % 2 ^ w
  | .shr w false, [a, .imm k] => (C.srcM a).map fun m => (m % 2 ^ w) >>> Nat.min (k % 2 ^ 32) w
  | .add w, [a, b] | .sub w, [a, b] | .mulLo w, [a, b] => do pure (up w ((← C.srcM a) ||| (← C.srcM b)))
  | .madLo w, [a, b, c] => do pure (up w ((← C.srcM a) ||| (← C.srcM b) ||| (← C.srcM c)))
  | .setp c w _, [a, .imm k] => if (c == .lt || c == .ge) && lowOnly (C.srcM a) w k then some 0 else C.opDefault [a]
  | .setp c w _, [.imm k, a] => if (c == .gt || c == .le) && lowOnly (C.srcM a) w k then some 0 else C.opDefault [a]
  | _, srcs => C.opDefault srcs

/-- A waiting loop's body computes uniform registers: each line's operands are uniform, the polled register (set to 1,
`Instr.step`'s `waitLoop`), or an earlier line's destination. -/
def bodyU (d : Reg) : List Reg → LoopBody Reg → Bool
  | _, [] => true
  | done, (_, e, xs) :: b => xs.all (fun x => C.srcU x || x.reg?.any (fun r => r == d || done.contains r)) &&
      bodyU d (e :: done) b

/-- **A result's varying bits**: register `x` written by `i` at a convergent line, under a uniform guard: a
deterministic computation's (`opM`), a waiting loop's registers over uniform operands, a `shfl.idx` from one uniform
source lane in range for every lane, and what the warp's one instance gives (`vote`, `redux`, `elect`'s leader, where
its predicate is another register: the predicate, set last, differs across the lanes). With
`paramU`, a `.param` load at a uniform address (parameters are read-only, S:2921–2924: every read reads the launch's argument; a premise
here, `param_reads`). Any other result: any bit. -/
def outM (paramU : Bool) (i : Instr Reg) (x : Reg) : Option Nat := match i with
  | .alu o _ srcs => if detOp o then C.opM o srcs else none
  | .unpack _ _ a => if C.srcU a then some 0 else none
  | .clcQuery _ h _ _ => if C.srcU h then some 0 else none
  | .waitLoop _ _ d _ _ _ body _ _ _ => if C.bodyU d [] body then some 0 else none
  | .shfl md d _ _ b c _ => if x == d && md == .idx && C.srcU b &&
      (match c with | .imm n => n % 32 == 31 && n / 256 % 32 == 0 | _ => false) then some 0 else none
  | .vote .. | .redux .. => some 0
  | .elect d p _ => if x == d && x != p then some 0 else none
  | .ld _ (.sp .param) k _ a => if paramU && k != 0 && C.srcU a then some 0 else none
  | _ => none

/-- The operands whose agreement we check include a CTA barrier's name, an allocator
instruction's column count (the address in a deallocation is a run premise), shuffle data, a `tcgen05.ld`/`st` address register, a `tensormap.cp_fenceproxy`'s two addresses; none where only `MeetOk` is checked. `ldmatrix` and
`stmatrix` (`Env.matrixOk`) are not covered: the check fails there. -/
def argU : Instr Reg → Bool
  | .bar b _ _ => C.srcU b
  | .shfl _ _ _ a .. => C.srcU a
  | .alloc _ n | .dealloc _ n => C.srcU n
  | .tcLd _ _ _ t _ _ | .tcSt _ _ t _ _ _ => C.srcU t
  | .cpFenceProxy d a => C.srcU d && C.srcU a
  | .ldmatrix .. | .stmatrix .. => false
  | _ => true

/-- A successor `q` of a line inside the region joining at `j`, or of a non-uniform branch opening it: `j` itself
(convergent), past the code, or inside the same region. -/
def inRegion (n j q : Nat) : Bool := (q == j && C.cv j) || n ≤ q || (!C.cv q && C.J q == j)

/-- **The local check at line `p`** of a code of `n` lines. -/
def line (paramU : Bool) (n p : Nat) (g : Guard Reg) (i : Instr Reg) : Bool :=
  let ss := succs p g i
  if C.cv p then
    -- a meeting: uniform guard, membermask and checked operand
    (i.mask.all fun m => C.guardU g && C.srcU m && C.argU i) &&
    -- a register written here varies only in its certified bits
    ((writesOf i).all fun x => C.M x == none || (C.guardU g && maskLE (C.outM paramU i x) (C.M x))) &&
    -- a branch on a non-uniform predicate or index opens a region joining at `J p`
    (if !isBranch i || (C.guardU g && (choiceOf i).all C.U) then true
      else ss.all (C.inRegion n (C.J p)))
  else
    i.mask.isNone && ((writesOf i).all fun x => C.M x == none) && ss.all (C.inRegion n (C.J p))

/-- **The certificate holds for a code** with special registers `sregs` (`KDecoded.sregs`, register `r` the `r`-th):
every line's local check, the entry convergent, and each special register varying at most in its bits
(`sregMask`). -/
def ok (paramU blk : Bool) (code : List (Guard Reg × Instr Reg)) (sregs : List PTX.SReg) : Bool :=
  C.cv 0 && (sregs.zipIdx.all fun (sr, r) => maskLE (sregMask blk sr) (C.M r)) &&
    (code.zipIdx.all fun ((g, i), p) => C.line paramU code.length p g i)

end Cert

/-! ## The untrusted search for a certificate -/

/-- The lines reachable from `starts` without passing `j` or leaving the code (each line expanded once, so the fuel,
every line's successors and the starts, is never short). -/
def reachAvoid (code : Array (Guard Reg × Instr Reg)) (j : Nat) (starts : List Nat) : Array Bool :=
  let n := code.size
  let rec loop : Nat → Array Bool → List Nat → Array Bool
    | 0, seen, _ => seen
    | _, seen, [] => seen
    | fuel + 1, seen, q :: rest =>
      if q < n && q != j && !seen.getD q true then
        let (g, i) := code.getD q (none, .exit)
        loop fuel (seen.set! q true) (succs q g i ++ rest)
      else loop fuel seen rest
  loop (code.foldl (fun a (g, i) => a + (succs 0 g i).length) 0 + starts.length + 1) (Array.replicate n false) starts

/-- A line's branch reads a register not uniform under `mask`. -/
def varyingBranch (mask : Array (Option Nat)) (g : Guard Reg) (i : Instr Reg) : Bool :=
  let U := fun r => mask.getD r none == some 0
  isBranch i && !((g.all fun (p, _) => U p) && (choiceOf i).all U)

/-- The join tried for a non-uniform branch at `p`: a forward branch's target, else the line after. -/
def joinGuess (p : Nat) : Instr Reg → Nat
  | .bra t => if p < t then t else p + 1
  | .brx _ ts => ts.foldl max (p + 1)
  | _ => p + 1

/-- One round of the search: open a region at each branch not uniform under `mask` (`joinGuess`), the larger region's
join for a line in two; the certificate so far, and the masks its writes leave. -/
def round (paramU : Bool) (code : Array (Guard Reg × Instr Reg)) (mask : Array (Option Nat)) :
    Cert × Array (Option Nat) := Id.run do
  let n := code.size
  let mut regions : Array (Nat × Nat × Array Bool × Nat) := #[]
  for p in [0:n] do
    let (g, i) := code.getD p (none, .exit)
    if varyingBranch mask g i then
      let j := joinGuess p i
      let r := reachAvoid code j (succs p g i)
      regions := regions.push (p, j, r, (r.toList.filter id).length)
  let sorted := regions.toList.mergeSort (fun a b => a.2.2.2 ≥ b.2.2.2)
  let mut conv : Array Bool := Array.replicate n true
  let mut join : Array Nat := Array.replicate n 0
  let mut done : Array Bool := Array.replicate n false
  for (p, j, r, _) in sorted do
    if !done.getD p true then join := join.set! p j
    for q in [0:n] do
      if r.getD q false && !done.getD q true then
        conv := conv.set! q false
        join := join.set! q j
        done := done.set! q true
  let C : Cert := { mask, conv, join }
  let mut mask' := mask
  for p in [0:n] do
    let (g, i) := code.getD p (none, .exit)
    for x in writesOf i do
      let new := if !conv.getD p false || !C.guardU g then none else C.outM paramU i x
      mask' := mask'.set! x (match mask'.getD x none, new with | some a, some b => some (a ||| b) | _, _ => none)
  return (C, mask')

/-- **The search** (untrusted: only `Cert.ok` is trusted): start with every register uniform but the varying special
registers' bits; repeat `round` until no mask grows. -/
def infer (paramU blk : Bool) (code0 : List (Guard Reg × Instr Reg)) (sregs : List PTX.SReg) (nregs : Nat) : Cert :=
  let code := code0.toArray
  let rec go : Nat → Array (Option Nat) → Cert
    | 0, mask => (round paramU code mask).1
    | fuel + 1, mask => let (C, mask') := round paramU code mask; if mask' == mask then C else go fuel mask'
  go 200 ((List.range nregs).toArray.map fun r => match sregs[r]? with | some sr => sregMask blk sr | none => some 0)

/-- One more than the highest register a code names. -/
def nregsOf (code : List (Guard Reg × Instr Reg)) : Nat :=
  code.foldl (fun m (g, i) =>
    (writesOf i ++ (g.map (·.1)).toList ++ (Instr.srcs i).filterMap Src.reg?).foldl (fun m r => max m (r + 1)) m) 0

/-- An instruction whose write can go through the `.param` window (`Instr.step`'s writing arms taking a window: `st`,
`atom`, `red`, `mbarrier.arrive`, `mbarrier.expect_tx`/`complete_tx`, a `cas` retry loop, a bulk copy's destination).
The front end decodes none (`st.param` is refused, D-PWIN); `param_reads` needs it of a hand-built body. -/
def writesParam : Instr Reg → Bool
  | .st _ w .. | .atom _ w .. | .red _ w .. | .arrive _ w .. | .mbTx _ _ w .. | .casSpin _ w .. | .cpBulk w ..
  | .tmapReplace w .. =>
    w == .sp .param
  | _ => false

/-- **The check of a decoded kernel**: its variables' names are distinct and no line writes through the `.param`
window (`param_reads` needs both), and the certificate the search finds holds. -/
def passes (paramU blk : Bool) (d : KDecoded) : Bool :=
  decide (d.V.vars.map (·.name)).Nodup && d.body.all (fun gi => !writesParam gi.2) &&
    (infer paramU blk d.body d.sregs (nregsOf d.body)).ok paramU blk d.body d.sregs

end Lachesis.Warp
