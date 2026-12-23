import Proofs.Kit.Phased
import Proofs.Kit.Warp.Sites

/-!
# `kernels/t04-bar-tree-reduce.ptx`, proved through the barrier's rounds

The kernel: each thread of a CTA of `B` threads stores its input element (`ld.global.nc`, 0 past the count) to its
slot of the shared array `s`; the CTA meets at `bar.sync 0`; then, for strides `B/2, B/4, …, 1` (`%ntid.x` halved
until 0), each thread below the stride adds the slot a stride above to its own (`add.rn.f32`) and the CTA meets again;
thread 0 stores slot 0 to the output's element `%ctaid.x`.

The text names `.target sm_90a`, so it builds for `sm_90` alone: an "a" target's code "cannot be run on later
generation devices" (S:47985–47988), so not on the B300 (arch 103). (A launch's `arch` defaults to 103 all the same;
only `mma` steps read it.)

The thread level is the kernel's own (`ann`: one invariant per line, the loop's lines carrying its iterations); the
barrier's facts are `Proofs/Kit/Round.lean`'s, reached through `Proofs/Kit/Phased.lean`.
-/

namespace Lachesis.T04

open Lachesis Lachesis.Front Lachesis.Exec

set_option linter.unusedSectionVars false

/-- The file's text. -/
def text : String := include_str "../../../../kernels/t04-bar-tree-reduce.ptx"

/-- The body. The launch initializes `%ntid.x` in register 0, `%ctaid.x` in 1 and `%tid.x` in 2. The body
uses registers 3–5 for `%rd1`, `%rd2`, `%r9`, and 6–8 for `%r1`–`%r3`. -/
def body : List (Guard Reg × Instr Reg) :=
  [(none, .ld .weak (.sp .param) 8 [3] (.imm (2 ^ 18))),
   (none, .ld .weak (.sp .param) 8 [4] (.imm (2 * 2 ^ 18))),
   (none, .ld .weak (.sp .param) 4 [5] (.imm (3 * 2 ^ 18))),
   (none, .alu .mov 6 [.reg 0]), (none, .alu .mov 7 [.reg 1]), (none, .alu .mov 8 [.reg 2]),
   (none, .alu (.madLo 32) 9 [.reg 7, .reg 6, .reg 8]),
   (none, .alu (.setp .ge 32 true) 10 [.reg 9, .reg 5]),
   (none, .alu .mov 11 [.imm 0]),
   (some (10, true), .bra 14),
   (none, .alu .mov 12 [.reg 3]),
   (none, .alu (.mulWide 32 true) 13 [.reg 9, .imm 4]),
   (none, .alu (.add 64) 14 [.reg 12, .reg 13]),
   (none, .ldNc 4 [11] (.disp 14 64 0)),
   (none, .alu (.shl 32) 15 [.reg 8, .imm 2]),
   (none, .alu .mov 16 [.shared 1024]),
   (none, .alu (.add 32) 17 [.reg 16, .reg 15]),
   (none, .st .weak (.sp .shared) 4 (.disp 17 32 0) [.reg 11]),
   (none, .bar (.imm 0) (.imm 0) .sync),
   (none, .alu (.shr 32 false) 18 [.reg 6, .imm 1]),
   (none, .alu (.setp .eq 32 true) 19 [.reg 18, .imm 0]),
   (some (19, true), .bra 34),
   (none, .alu (.setp .ge 32 true) 20 [.reg 8, .reg 18]),
   (some (20, true), .bra 30),
   (none, .alu (.shl 32) 21 [.reg 18, .imm 2]),
   (none, .alu (.add 32) 22 [.reg 17, .reg 21]),
   (none, .ld .weak (.sp .shared) 4 [23] (.disp 17 32 0)),
   (none, .ld .weak (.sp .shared) 4 [24] (.disp 22 32 0)),
   (none, .alu (.flt .add Float.f32 1 .rn false false) 25 [.reg 24, .reg 23]),
   (none, .st .weak (.sp .shared) 4 (.disp 17 32 0) [.reg 25]),
   (none, .bar (.imm 0) (.imm 0) .sync),
   (none, .alu (.shr 32 false) 18 [.reg 18, .imm 1]),
   (none, .alu (.setp .ne 32 true) 26 [.reg 18, .imm 0]),
   (some (26, true), .bra 22),
   (none, .alu (.setp .ne 32 true) 27 [.reg 8, .imm 0]),
   (some (27, true), .bra 41),
   (none, .ld .weak (.sp .shared) 4 [28] (.shared 1024)),
   (none, .alu .mov 29 [.reg 4]),
   (none, .alu (.mulWide 32 false) 30 [.reg 7, .imm 4]),
   (none, .alu (.add 64) 31 [.reg 29, .reg 30]),
   (none, .st .weak (.sp .global) 4 (.disp 31 64 0) [.reg 28]),
   (none, .exit), (none, .exit)]

/-- The parameters as the decode places them. -/
def params : List Var :=
  [{ name := "block_reduce_tree_param_0", space := .param, base := 2 ^ 18, size := 8, align := 8 },
   { name := "block_reduce_tree_param_1", space := .param, base := 2 * 2 ^ 18, size := 8, align := 8 },
   { name := "block_reduce_tree_param_2", space := .param, base := 3 * 2 ^ 18, size := 4, align := 4 }]

def p0 : List Loc := (List.range 8).map (.byte "block_reduce_tree_param_0" none)
def p1 : List Loc := (List.range 8).map (.byte "block_reduce_tree_param_1" none)
def p2 : List Loc := (List.range 4).map (.byte "block_reduce_tree_param_2" none)

/-- **The decode, from the file's text**: the body, the initial `%ntid.x`, `%ctaid.x` and `%tid.x`, the
parameters (`checkText`). -/
theorem decoded : checkText text body [.ntid .x, .ctaid .x, .tid .x] params = true := by native_decide

/-- The shared array `s`, the decode's one shared variable: the kernel's `.extern .shared` array (`KDecoded.ext`),
aligned to 16 at shared address 1024, its bytes the launch's (`KDecoded.vars`). -/
theorem decoded_s : (decodeKernelText text).toOption.map (fun d =>
    (d.ext, (d.V.vars.filter (·.space == .shared)).map fun v => (v.name, v.size, v.align, v.base))) =
    some (some "s", [("s", 0, 16, 1024)]) := by native_decide

/-- The decode's variables have distinct names (`Warp.param_reads`' premise). -/
theorem names : (decodeKernelText text).toOption.map (fun d => decide (d.V.vars.map (·.name)).Nodup) = some true := by
  native_decide

/-! ## The records -/

def e : StepOut Loc := ⟨[], []⟩
def ex : StepOut Loc := ⟨[[.exit]], []⟩
/-- A load of bytes `ls` returning `v`. -/
def ld (ls : List Loc) (v : Val) : StepOut Loc := ⟨[[.acc ⟨ls, .read .weak .ret v⟩]], []⟩
/-- A 4-byte store of `n`. -/
def st (ls : List Loc) (n : Nat) : StepOut Loc := ⟨[[.acc ⟨ls, .write .weak (n % 2 ^ 32)⟩]], []⟩
/-- An `ld.global.nc` of bytes `ls` returning `v`. -/
def nc (ls : List Loc) (v : Val) : StepOut Loc := ⟨[[.acc ⟨ls, .nc v⟩]], []⟩
/-- Slot `u` of CTA `c`'s array `s`: its bytes `4u` to `4u + 3`. -/
def slot (c u : Nat) : List Loc := (List.range 4).map fun j => .byte "s" (some (c, none)) (4 * u + j)

/-- The thread's global index `%r4` (`mad.lo.s32` of `%ctaid.x`, `%ntid.x`, `%tid.x`). -/
def gid (c B t : Nat) : Nat := AluOp.apply (.madLo 32) [c, B, t]
/-- `%p1`: the index at or past the count (`setp.ge.s32`); 0 where the thread loads its element. -/
def past (c B t n : Nat) : Nat := AluOp.apply (.setp .ge 32 true) [gid c B t, n]
/-- The input element's address, from the input pointer. -/
def iaddr (q g : Nat) : Nat := AluOp.apply (.add 64) [q, AluOp.apply (.mulWide 32 true) [g, 4]]
/-- The output element's address, from the output pointer. -/
def oaddr (q c : Nat) : Nat := AluOp.apply (.add 64) [q, AluOp.apply (.mulWide 32 false) [c, 4]]

/-- The element addresses as `[%rd+0]` takes them (`Src.disp`, the sum at 64 bits; `2 ^ 64` as `simp` writes it): the
`add.u64`'s sums themselves. -/
@[simp] theorem iaddr_mod (q g : Nat) : iaddr q g % 18446744073709551616 = iaddr q g := by
  simp only [iaddr, AluOp.apply, Nat.reducePow, Nat.mod_mod]
@[simp] theorem oaddr_mod (q c : Nat) : oaddr q c % 18446744073709551616 = oaddr q c := by
  simp only [oaddr, AluOp.apply, Nat.reducePow, Nat.mod_mod]
/-- Iteration `j`'s stride, `%r14`: `%ntid.x` halved `j + 1` times. -/
def σ (B j : Nat) : Nat := B >>> (j + 1)

/-- Lines 0–9: the parameters' loads, the index, the test, `%f8`'s 0 and the branch. -/
def pre (w0 w1 w2 : Val) : List (StepOut Loc) := [ld p0 w0, ld p1 w1, ld p2 w2, e, e, e, e, e, e, e]

/-- The thread's first value: its input element where in range (lines 10–13, the address and the `ld.global.nc`,
records `I`), else 0. -/
def First (env : Env Reg Loc) (c B t q n : Nat) (I : List (StepOut Loc)) (v : Nat) : Prop :=
  (past c B t n ≠ 0 ∧ I = [] ∧ v = 0) ∨
  (past c B t n = 0 ∧ ∃ ls x, env.bytes (.sp .global) 4 4 (iaddr q (gid c B t)) = some ls ∧ Loaded 4 x v ∧
    I = [e, e, e, nc ls x])

/-- The records up to the first barrier: the parameters' loads (the output pointer `q1`), the first value, its store
to the thread's slot. -/
def Round0 (env : Env Reg Loc) (c t B q1 : Nat) (R : List (StepOut Loc)) : Prop :=
  ∃ w0 w1 w2 q0 n I v, Loaded 8 w0 q0 ∧ Loaded 8 w1 q1 ∧ Loaded 4 w2 n ∧ First env c B t q0 n I v ∧
    R = pre w0 w1 w2 ++ I ++ [e, e, e, st (slot c t) v]

/-- The records through the first barrier and lines 19–21. -/
def Start (env : Env Reg Loc) (c t B q1 : Nat) (W : List (StepOut Loc)) : Prop :=
  ∃ R ins u0 w0 u w, Round0 env c t B q1 R ∧ W = R ++ [barRec env 0 18 ins u0 w0 u w, e, e, e]

/-- An iteration: the values its loads read and the sum it stores, and its barrier's. -/
structure It where
  a : Val
  b : Val
  f : Nat
  ins : Offers
  u0 : Val
  w0 : Val
  u : Val
  w : Val

/-- Iteration `j` before its barrier: the test and the branch; below the stride, the second slot's address, the loads
of the thread's slot (`a`) and the slot a stride above (`b`), the sum, its store (`f`). -/
def part (c t B j : Nat) (a b : Val) (f : Nat) : List (StepOut Loc) :=
  [e, e] ++ if t < σ B j then [e, e, ld (slot c t) a, ld (slot c (t + σ B j)) b, e, st (slot c t) f] else []

/-- Iteration `j`'s records: its part, its barrier (the `j + 2`-th, at line 30), the halving, the test, the branch. -/
def It.recs (env : Env Reg Loc) (c t B j : Nat) (it : It) : List (StepOut Loc) :=
  part c t B j it.a it.b it.f ++ [barRec env (j + 1) 30 it.ins it.u0 it.w0 it.u it.w, e, e, e]

/-- The iterations' records, the first `j`. -/
def loopR (env : Env Reg Loc) (c t B : Nat) : Nat → List It → List (StepOut Loc)
  | _, [] => []
  | j, it :: xs => it.recs env c t B j ++ loopR env c t B (j + 1) xs

/-- The sum an iteration below its stride stores: `add.rn.f32` of the loaded numbers, the upper slot's first. -/
def Sum (t B j : Nat) (a b : Val) (f : Nat) : Prop :=
  t < σ B j → ∃ na nb, Loaded 4 a na ∧ Loaded 4 b nb ∧ (AluOp.flt .add Float.f32 1 .rn false false).gives [nb, na] f

/-- The iterations done: each at a stride not 0, each sum PTX's. -/
def Its (t B : Nat) (xs : List It) : Prop := ∀ j it, xs[j]? = some it → σ B j ≠ 0 ∧ Sum t B j it.a it.b it.f

/-- The end: thread 0 loads slot 0 (`v`) and stores it to the output's element `%ctaid.x`; every thread exits. -/
def Fin0 (env : Env Reg Loc) (c t q1 : Nat) (P : List (StepOut Loc)) : Prop :=
  (t ≠ 0 ∧ P = [e, e]) ∨
  (t = 0 ∧ ∃ v nv ls, Loaded 4 v nv ∧ env.bytes (.sp .global) 4 4 (oaddr q1 c) = some ls ∧
    P = [e, e, ld (slot c 0) v, e, e, e, st ls nv])

/-- The registers lines 6 on read: the output pointer, `%ntid.x`, `%ctaid.x`, `%tid.x`. -/
def K (s : TState Reg) (c t B q1 : Nat) : Prop :=
  s.regs 4 = some q1 ∧ s.regs 6 = some B ∧ s.regs 7 = some c ∧ s.regs 8 = some t

/-- The barrier family's count of meetings. -/
abbrev mt (s : TState Reg) : Nat := s.meets

/-- **The code's annotation**, line by line, for the thread of CTA `c` whose `%tid.x` is `t` in a CTA of `B` threads:
the records so far and the registers later lines read. At a barrier's line the thread is before its meeting or after
a meeting whose checks failed (an offer at another line, `MeetOk`), where it stays. Lines 22–33 are the loop, after
the iterations `xs`; line 43 is the exited state. -/
def ann (env : Env Reg Loc) (c t B : Nat) : Nat → TState Reg → List (StepOut Loc) → Prop
  | 0, s, rs => s.fault = false ∧ mt s = 0 ∧ rs = [] ∧ s.regs 0 = some B ∧ s.regs 1 = some c ∧
      s.regs 2 = some t
  | 1, s, rs => s.fault = false ∧ mt s = 0 ∧ s.regs 0 = some B ∧ s.regs 1 = some c ∧ s.regs 2 = some t ∧
      ∃ w0 q0, Loaded 8 w0 q0 ∧ s.regs 3 = some q0 ∧ rs = [ld p0 w0]
  | 2, s, rs => s.fault = false ∧ mt s = 0 ∧ s.regs 0 = some B ∧ s.regs 1 = some c ∧ s.regs 2 = some t ∧
      ∃ w0 w1 q0 q1, Loaded 8 w0 q0 ∧ Loaded 8 w1 q1 ∧ s.regs 3 = some q0 ∧ s.regs 4 = some q1 ∧
        rs = [ld p0 w0, ld p1 w1]
  | 3, s, rs => s.fault = false ∧ mt s = 0 ∧ s.regs 0 = some B ∧ s.regs 1 = some c ∧ s.regs 2 = some t ∧
      ∃ w0 w1 w2 q0 q1 n, Loaded 8 w0 q0 ∧ Loaded 8 w1 q1 ∧ Loaded 4 w2 n ∧ s.regs 3 = some q0 ∧
        s.regs 4 = some q1 ∧ s.regs 5 = some n ∧ rs = (pre w0 w1 w2).take 3
  | 4, s, rs => s.fault = false ∧ mt s = 0 ∧ s.regs 6 = some B ∧ s.regs 1 = some c ∧ s.regs 2 = some t ∧
      ∃ w0 w1 w2 q0 q1 n, Loaded 8 w0 q0 ∧ Loaded 8 w1 q1 ∧ Loaded 4 w2 n ∧ s.regs 3 = some q0 ∧
        s.regs 4 = some q1 ∧ s.regs 5 = some n ∧ rs = (pre w0 w1 w2).take 4
  | 5, s, rs => s.fault = false ∧ mt s = 0 ∧ s.regs 6 = some B ∧ s.regs 7 = some c ∧ s.regs 2 = some t ∧
      ∃ w0 w1 w2 q0 q1 n, Loaded 8 w0 q0 ∧ Loaded 8 w1 q1 ∧ Loaded 4 w2 n ∧ s.regs 3 = some q0 ∧
        s.regs 4 = some q1 ∧ s.regs 5 = some n ∧ rs = (pre w0 w1 w2).take 5
  | 6, s, rs => s.fault = false ∧ mt s = 0 ∧
      ∃ w0 w1 w2 q0 q1 n, Loaded 8 w0 q0 ∧ Loaded 8 w1 q1 ∧ Loaded 4 w2 n ∧ K s c t B q1 ∧ s.regs 3 = some q0 ∧
        s.regs 5 = some n ∧ rs = (pre w0 w1 w2).take 6
  | 7, s, rs => s.fault = false ∧ mt s = 0 ∧
      ∃ w0 w1 w2 q0 q1 n, Loaded 8 w0 q0 ∧ Loaded 8 w1 q1 ∧ Loaded 4 w2 n ∧ K s c t B q1 ∧ s.regs 3 = some q0 ∧
        s.regs 5 = some n ∧ s.regs 9 = some (gid c B t) ∧ rs = (pre w0 w1 w2).take 7
  | 8, s, rs => s.fault = false ∧ mt s = 0 ∧
      ∃ w0 w1 w2 q0 q1 n, Loaded 8 w0 q0 ∧ Loaded 8 w1 q1 ∧ Loaded 4 w2 n ∧ K s c t B q1 ∧ s.regs 3 = some q0 ∧
        s.regs 9 = some (gid c B t) ∧ s.regs 10 = some (past c B t n) ∧ rs = (pre w0 w1 w2).take 8
  | 9, s, rs => s.fault = false ∧ mt s = 0 ∧
      ∃ w0 w1 w2 q0 q1 n, Loaded 8 w0 q0 ∧ Loaded 8 w1 q1 ∧ Loaded 4 w2 n ∧ K s c t B q1 ∧ s.regs 3 = some q0 ∧
        s.regs 9 = some (gid c B t) ∧ s.regs 10 = some (past c B t n) ∧ s.regs 11 = some 0 ∧
        rs = (pre w0 w1 w2).take 9
  | 10, s, rs => s.fault = false ∧ mt s = 0 ∧
      ∃ w0 w1 w2 q0 q1 n, Loaded 8 w0 q0 ∧ Loaded 8 w1 q1 ∧ Loaded 4 w2 n ∧ K s c t B q1 ∧ s.regs 3 = some q0 ∧
        s.regs 9 = some (gid c B t) ∧ past c B t n = 0 ∧ rs = pre w0 w1 w2
  | 11, s, rs => s.fault = false ∧ mt s = 0 ∧
      ∃ w0 w1 w2 q0 q1 n, Loaded 8 w0 q0 ∧ Loaded 8 w1 q1 ∧ Loaded 4 w2 n ∧ K s c t B q1 ∧ s.regs 12 = some q0 ∧
        s.regs 9 = some (gid c B t) ∧ past c B t n = 0 ∧ rs = pre w0 w1 w2 ++ [e]
  | 12, s, rs => s.fault = false ∧ mt s = 0 ∧
      ∃ w0 w1 w2 q0 q1 n, Loaded 8 w0 q0 ∧ Loaded 8 w1 q1 ∧ Loaded 4 w2 n ∧ K s c t B q1 ∧ s.regs 12 = some q0 ∧
        s.regs 13 = some (AluOp.apply (.mulWide 32 true) [gid c B t, 4]) ∧ past c B t n = 0 ∧
        rs = pre w0 w1 w2 ++ [e, e]
  | 13, s, rs => s.fault = false ∧ mt s = 0 ∧
      ∃ w0 w1 w2 q0 q1 n, Loaded 8 w0 q0 ∧ Loaded 8 w1 q1 ∧ Loaded 4 w2 n ∧ K s c t B q1 ∧
        s.regs 14 = some (iaddr q0 (gid c B t)) ∧ past c B t n = 0 ∧ rs = pre w0 w1 w2 ++ [e, e, e]
  | 14, s, rs => s.fault = false ∧ mt s = 0 ∧
      ∃ w0 w1 w2 q0 q1 n I v, Loaded 8 w0 q0 ∧ Loaded 8 w1 q1 ∧ Loaded 4 w2 n ∧ First env c B t q0 n I v ∧
        K s c t B q1 ∧ s.regs 11 = some v ∧ rs = pre w0 w1 w2 ++ I
  | 15, s, rs => s.fault = false ∧ mt s = 0 ∧
      ∃ w0 w1 w2 q0 q1 n I v, Loaded 8 w0 q0 ∧ Loaded 8 w1 q1 ∧ Loaded 4 w2 n ∧ First env c B t q0 n I v ∧
        K s c t B q1 ∧ s.regs 11 = some v ∧ s.regs 15 = some (AluOp.apply (.shl 32) [t, 2]) ∧
        rs = pre w0 w1 w2 ++ I ++ [e]
  | 16, s, rs => s.fault = false ∧ mt s = 0 ∧
      ∃ w0 w1 w2 q0 q1 n I v, Loaded 8 w0 q0 ∧ Loaded 8 w1 q1 ∧ Loaded 4 w2 n ∧ First env c B t q0 n I v ∧
        K s c t B q1 ∧ s.regs 11 = some v ∧ s.regs 15 = some (AluOp.apply (.shl 32) [t, 2]) ∧
        s.regs 16 = some 1024 ∧ rs = pre w0 w1 w2 ++ I ++ [e, e]
  | 17, s, rs => s.fault = false ∧ mt s = 0 ∧
      ∃ w0 w1 w2 q0 q1 n I v, Loaded 8 w0 q0 ∧ Loaded 8 w1 q1 ∧ Loaded 4 w2 n ∧ First env c B t q0 n I v ∧
        K s c t B q1 ∧ s.regs 11 = some v ∧
        s.regs 17 = some (1024 + 4 * t) ∧ rs = pre w0 w1 w2 ++ I ++ [e, e, e]
  | 18, s, rs => mt s = 0 ∧ ∃ q1 R, Round0 env c t B q1 R ∧ K s c t B q1 ∧ s.regs 17 = some (1024 + 4 * t) ∧
      ((s.fault = false ∧ rs = R) ∨
        (s.fault = true ∧ ∃ ins, (ins.all (·.site == 18) && ins.all (·.arg == 0)) = false ∧ rs = R ++ [badRec env 0 18 ins]))
  | 19, s, rs => s.fault = false ∧ mt s = 1 ∧ ∃ q1 R ins u0 w0 u w, Round0 env c t B q1 R ∧ K s c t B q1 ∧
      s.regs 17 = some (1024 + 4 * t) ∧ rs = R ++ [barRec env 0 18 ins u0 w0 u w]
  | 20, s, rs => s.fault = false ∧ mt s = 1 ∧ ∃ q1 R ins u0 w0 u w, Round0 env c t B q1 R ∧ K s c t B q1 ∧
      s.regs 17 = some (1024 + 4 * t) ∧ s.regs 18 = some (σ B 0) ∧ rs = R ++ [barRec env 0 18 ins u0 w0 u w, e]
  | 21, s, rs => s.fault = false ∧ mt s = 1 ∧ ∃ q1 R ins u0 w0 u w, Round0 env c t B q1 R ∧ K s c t B q1 ∧
      s.regs 17 = some (1024 + 4 * t) ∧ s.regs 18 = some (σ B 0) ∧
      s.regs 19 = some (if σ B 0 = 0 then 1 else 0) ∧ rs = R ++ [barRec env 0 18 ins u0 w0 u w, e, e]
  | 22, s, rs => s.fault = false ∧ ∃ q1 W xs, Start env c t B q1 W ∧ K s c t B q1 ∧
      s.regs 17 = some (1024 + 4 * t) ∧ Its t B xs ∧ mt s = xs.length + 1 ∧ s.regs 18 = some (σ B xs.length) ∧
      σ B xs.length ≠ 0 ∧ rs = W ++ loopR env c t B 0 xs
  | 23, s, rs => s.fault = false ∧ ∃ q1 W xs, Start env c t B q1 W ∧ K s c t B q1 ∧
      s.regs 17 = some (1024 + 4 * t) ∧ Its t B xs ∧ mt s = xs.length + 1 ∧ s.regs 18 = some (σ B xs.length) ∧
      σ B xs.length ≠ 0 ∧ s.regs 20 = some (if σ B xs.length ≤ t then 1 else 0) ∧
      rs = W ++ loopR env c t B 0 xs ++ [e]
  | 24, s, rs => s.fault = false ∧ ∃ q1 W xs, Start env c t B q1 W ∧ K s c t B q1 ∧
      s.regs 17 = some (1024 + 4 * t) ∧ Its t B xs ∧ mt s = xs.length + 1 ∧ s.regs 18 = some (σ B xs.length) ∧
      t < σ B xs.length ∧ rs = W ++ loopR env c t B 0 xs ++ [e, e]
  | 25, s, rs => s.fault = false ∧ ∃ q1 W xs, Start env c t B q1 W ∧ K s c t B q1 ∧
      s.regs 17 = some (1024 + 4 * t) ∧ Its t B xs ∧ mt s = xs.length + 1 ∧ s.regs 18 = some (σ B xs.length) ∧
      t < σ B xs.length ∧ s.regs 21 = some (4 * σ B xs.length) ∧ rs = W ++ loopR env c t B 0 xs ++ [e, e, e]
  | 26, s, rs => s.fault = false ∧ ∃ q1 W xs, Start env c t B q1 W ∧ K s c t B q1 ∧
      s.regs 17 = some (1024 + 4 * t) ∧ Its t B xs ∧ mt s = xs.length + 1 ∧ s.regs 18 = some (σ B xs.length) ∧
      t < σ B xs.length ∧ s.regs 22 = some (1024 + 4 * (t + σ B xs.length)) ∧
      rs = W ++ loopR env c t B 0 xs ++ [e, e, e, e]
  | 27, s, rs => s.fault = false ∧ ∃ q1 W xs a na, Start env c t B q1 W ∧ K s c t B q1 ∧
      s.regs 17 = some (1024 + 4 * t) ∧ Its t B xs ∧ mt s = xs.length + 1 ∧ s.regs 18 = some (σ B xs.length) ∧
      t < σ B xs.length ∧ s.regs 22 = some (1024 + 4 * (t + σ B xs.length)) ∧ Loaded 4 a na ∧
      s.regs 23 = some na ∧ rs = W ++ loopR env c t B 0 xs ++ [e, e, e, e, ld (slot c t) a]
  | 28, s, rs => s.fault = false ∧ ∃ q1 W xs a b na nb, Start env c t B q1 W ∧ K s c t B q1 ∧
      s.regs 17 = some (1024 + 4 * t) ∧ Its t B xs ∧ mt s = xs.length + 1 ∧ s.regs 18 = some (σ B xs.length) ∧
      t < σ B xs.length ∧ Loaded 4 a na ∧ Loaded 4 b nb ∧ s.regs 23 = some na ∧ s.regs 24 = some nb ∧
      rs = W ++ loopR env c t B 0 xs ++ [e, e, e, e, ld (slot c t) a, ld (slot c (t + σ B xs.length)) b]
  | 29, s, rs => s.fault = false ∧ ∃ q1 W xs a b f, Start env c t B q1 W ∧ K s c t B q1 ∧
      s.regs 17 = some (1024 + 4 * t) ∧ Its t B xs ∧ mt s = xs.length + 1 ∧ s.regs 18 = some (σ B xs.length) ∧
      t < σ B xs.length ∧ Sum t B xs.length a b f ∧ s.regs 25 = some f ∧
      rs = W ++ loopR env c t B 0 xs ++ [e, e, e, e, ld (slot c t) a, ld (slot c (t + σ B xs.length)) b, e]
  | 30, s, rs => ∃ q1 W xs a b f, Start env c t B q1 W ∧ K s c t B q1 ∧
      s.regs 17 = some (1024 + 4 * t) ∧ Its t B xs ∧ mt s = xs.length + 1 ∧ s.regs 18 = some (σ B xs.length) ∧
      σ B xs.length ≠ 0 ∧ Sum t B xs.length a b f ∧
      ((s.fault = false ∧ rs = W ++ loopR env c t B 0 xs ++ part c t B xs.length a b f) ∨
        (s.fault = true ∧ ∃ ins, (ins.all (·.site == 30) && ins.all (·.arg == 0)) = false ∧
          rs = W ++ loopR env c t B 0 xs ++ part c t B xs.length a b f ++ [badRec env (xs.length + 1) 30 ins]))
  | 31, s, rs => s.fault = false ∧ ∃ q1 W xs it, Start env c t B q1 W ∧ K s c t B q1 ∧
      s.regs 17 = some (1024 + 4 * t) ∧ Its t B (xs ++ [it]) ∧ mt s = xs.length + 2 ∧
      s.regs 18 = some (σ B xs.length) ∧
      rs = W ++ loopR env c t B 0 xs ++ part c t B xs.length it.a it.b it.f ++
        [barRec env (xs.length + 1) 30 it.ins it.u0 it.w0 it.u it.w]
  | 32, s, rs => s.fault = false ∧ ∃ q1 W xs it, Start env c t B q1 W ∧ K s c t B q1 ∧
      s.regs 17 = some (1024 + 4 * t) ∧ Its t B (xs ++ [it]) ∧ mt s = xs.length + 2 ∧
      s.regs 18 = some (σ B (xs.length + 1)) ∧
      rs = W ++ loopR env c t B 0 xs ++ part c t B xs.length it.a it.b it.f ++
        [barRec env (xs.length + 1) 30 it.ins it.u0 it.w0 it.u it.w, e]
  | 33, s, rs => s.fault = false ∧ ∃ q1 W xs it, Start env c t B q1 W ∧ K s c t B q1 ∧
      s.regs 17 = some (1024 + 4 * t) ∧ Its t B (xs ++ [it]) ∧ mt s = xs.length + 2 ∧
      s.regs 18 = some (σ B (xs.length + 1)) ∧ s.regs 26 = some (if σ B (xs.length + 1) = 0 then 0 else 1) ∧
      rs = W ++ loopR env c t B 0 xs ++ part c t B xs.length it.a it.b it.f ++
        [barRec env (xs.length + 1) 30 it.ins it.u0 it.w0 it.u it.w, e, e]
  | 34, s, rs => s.fault = false ∧ ∃ q1 W xs, Start env c t B q1 W ∧ K s c t B q1 ∧ Its t B xs ∧
      σ B xs.length = 0 ∧ rs = W ++ loopR env c t B 0 xs
  | 35, s, rs => s.fault = false ∧ ∃ q1 W xs, Start env c t B q1 W ∧ K s c t B q1 ∧ Its t B xs ∧
      σ B xs.length = 0 ∧ s.regs 27 = some (if t = 0 then 0 else 1) ∧ rs = W ++ loopR env c t B 0 xs ++ [e]
  | 36, s, rs => s.fault = false ∧ t = 0 ∧ ∃ q1 W xs, Start env c t B q1 W ∧ K s c t B q1 ∧ Its t B xs ∧
      σ B xs.length = 0 ∧ rs = W ++ loopR env c t B 0 xs ++ [e, e]
  | 37, s, rs => s.fault = false ∧ t = 0 ∧ ∃ q1 W xs v nv, Start env c t B q1 W ∧ K s c t B q1 ∧ Its t B xs ∧
      σ B xs.length = 0 ∧ Loaded 4 v nv ∧ s.regs 28 = some nv ∧ rs = W ++ loopR env c t B 0 xs ++ [e, e, ld (slot c 0) v]
  | 38, s, rs => s.fault = false ∧ t = 0 ∧ ∃ q1 W xs v nv, Start env c t B q1 W ∧ K s c t B q1 ∧ Its t B xs ∧
      σ B xs.length = 0 ∧ Loaded 4 v nv ∧ s.regs 28 = some nv ∧ s.regs 29 = some q1 ∧
      rs = W ++ loopR env c t B 0 xs ++ [e, e, ld (slot c 0) v, e]
  | 39, s, rs => s.fault = false ∧ t = 0 ∧ ∃ q1 W xs v nv, Start env c t B q1 W ∧ K s c t B q1 ∧ Its t B xs ∧
      σ B xs.length = 0 ∧ Loaded 4 v nv ∧ s.regs 28 = some nv ∧ s.regs 29 = some q1 ∧
      s.regs 30 = some (AluOp.apply (.mulWide 32 false) [c, 4]) ∧
      rs = W ++ loopR env c t B 0 xs ++ [e, e, ld (slot c 0) v, e, e]
  | 40, s, rs => s.fault = false ∧ t = 0 ∧ ∃ q1 W xs v nv, Start env c t B q1 W ∧ K s c t B q1 ∧ Its t B xs ∧
      σ B xs.length = 0 ∧ Loaded 4 v nv ∧ s.regs 28 = some nv ∧ s.regs 31 = some (oaddr q1 c) ∧
      rs = W ++ loopR env c t B 0 xs ++ [e, e, ld (slot c 0) v, e, e, e]
  | 41, s, rs => s.fault = false ∧ ∃ q1 W xs P, Start env c t B q1 W ∧ Its t B xs ∧ σ B xs.length = 0 ∧
      Fin0 env c t q1 P ∧ rs = W ++ loopR env c t B 0 xs ++ P
  | 43, s, rs => s.fault = false ∧ ∃ q1 W xs P, Start env c t B q1 W ∧ Its t B xs ∧ σ B xs.length = 0 ∧
      Fin0 env c t q1 P ∧ rs = W ++ loopR env c t B 0 xs ++ P ++ [ex]
  | _, _, _ => False

/-- The annotation at the state's line, no line past the exited one. -/
def A (env : Env Reg Loc) (c t B : Nat) (s : TState Reg) (rs : List (StepOut Loc)) : Prop := s.pc ≤ 43 ∧ ann env c t B s.pc s rs

set_option hygiene false in
/-- **The walk over the lines**, at a state `s` with records `rs` annotated (`hA : A env c t B s rs`): one goal per line,
its invariant (`ann`) taken apart into its facts, each name it binds substituted; `len_le`, `phased_of`, `slots_of`,
`store_first` and `shape_of` each close the goals it leaves. -/
local macro "walk_lines" : tactic => `(tactic| (
  obtain ⟨hle, hA⟩ := hA
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle
  interval_cases k <;> simp only [ann] at hA
  all_goals try exact hA.elim
  all_goals casesm* _ ∧ _, ∃ _, _, _ ∨ _
  all_goals subst_vars))

/-! ## The register arithmetic -/

theorem σ_le (B j : Nat) : σ B j ≤ B / 2 := by
  simp only [σ, Nat.shiftRight_eq_div_pow]
  exact Nat.div_le_div_left (Nat.le_self_pow (Nat.succ_ne_zero j) 2) (by decide)

theorem σ_lt {B : Nat} (hB : B ≤ 1024) (j : Nat) : σ B j < 1024 := by have := σ_le B j; omega

theorem σ_succ (B j : Nat) : σ B (j + 1) = σ B j / 2 := by
  simp only [σ, Nat.shiftRight_eq_div_pow, Nat.pow_succ, Nat.div_div_eq_div_mul]

theorem add32 {a b : Nat} (h : a + b < 2 ^ 32) : AluOp.apply (.add 32) [a, b] = a + b := by
  simp only [AluOp.apply]; exact Nat.mod_eq_of_lt h

theorem shl2 {x : Nat} (h : x < 2 ^ 30) : AluOp.apply (.shl 32) [x, 2] = 4 * x := by
  simp only [AluOp.apply, Nat.shiftLeft_eq]
  norm_num; omega

theorem addr_slot {t : Nat} (ht : t < 1024) : AluOp.apply (.add 32) [1024, AluOp.apply (.shl 32) [t, 2]] = 1024 + 4 * t := by
  rw [shl2 (by omega), add32 (by omega)]

/-- Slot `t`'s address as `[%r5+0]` takes it (`Src.disp`, at 32 bits; as `simp` writes it): the slot's. -/
theorem disp_slot {t : Nat} (ht : t < 1024) : ofInt 32 (1024 + 4 * (t : Int)) = 1024 + 4 * t := by
  rw [show (1024 + 4 * (t : Int)) = ((1024 + 4 * t : Nat) : Int) by omega, ofInt_natCast]
  exact Nat.mod_eq_of_lt (by omega)

theorem shr_B {B : Nat} (hB : B ≤ 1024) : AluOp.apply (.shr 32 false) [B, 1] = σ B 0 := by
  simp only [AluOp.apply, σ, Nat.shiftRight_eq_div_pow]; norm_num; omega

theorem shr_σ {B : Nat} (hB : B ≤ 1024) (j : Nat) : AluOp.apply (.shr 32 false) [σ B j, 1] = σ B (j + 1) := by
  have := σ_lt hB j
  rw [σ_succ]; simp only [AluOp.apply]; norm_num; omega

theorem shl_σ {B : Nat} (hB : B ≤ 1024) (j : Nat) : AluOp.apply (.shl 32) [σ B j, 2] = 4 * σ B j :=
  shl2 (by have := σ_lt hB j; omega)

theorem eq0 {x : Nat} (hx : x < 2 ^ 31) : AluOp.apply (.setp .eq 32 true) [x, 0] = if x = 0 then 1 else 0 := by
  simp only [AluOp.apply, Cmp.on, Cmp.test, toInt, Nat.mod_eq_of_lt (show x < 2 ^ 32 by omega)]
  norm_num; split_ifs <;> simp_all

theorem ne0 {x : Nat} (hx : x < 2 ^ 31) : AluOp.apply (.setp .ne 32 true) [x, 0] = if x = 0 then 0 else 1 := by
  simp only [AluOp.apply, Cmp.on, Cmp.test, toInt, Nat.mod_eq_of_lt (show x < 2 ^ 32 by omega)]
  norm_num; split_ifs <;> simp_all

theorem ge_s {x y : Nat} (hx : x < 2 ^ 31) (hy : y < 2 ^ 31) :
    AluOp.apply (.setp .ge 32 true) [x, y] = if y ≤ x then 1 else 0 := by
  simp only [AluOp.apply, Cmp.on, Cmp.test, toInt, Nat.mod_eq_of_lt (show x < 2 ^ 32 by omega),
    Nat.mod_eq_of_lt (show y < 2 ^ 32 by omega)]
  norm_num; split_ifs <;> simp_all

theorem setp_eq_00 : AluOp.apply (.setp .eq 32 true) [0, 0] = 1 := by simpa using eq0 (x := 0) (by decide)
theorem setp_ne_00 : AluOp.apply (.setp .ne 32 true) [0, 0] = 0 := by simpa using ne0 (x := 0) (by decide)

theorem eqσ {B : Nat} (hB : B ≤ 1024) (j : Nat) :
    AluOp.apply (.setp .eq 32 true) [σ B j, 0] = if σ B j = 0 then 1 else 0 := eq0 (by have := σ_lt hB j; omega)
theorem neσ {B : Nat} (hB : B ≤ 1024) (j : Nat) :
    AluOp.apply (.setp .ne 32 true) [σ B j, 0] = if σ B j = 0 then 0 else 1 := ne0 (by have := σ_lt hB j; omega)
theorem geσ {t B : Nat} (ht : t < 1024) (hB : B ≤ 1024) (j : Nat) :
    AluOp.apply (.setp .ge 32 true) [t, σ B j] = if σ B j ≤ t then 1 else 0 :=
  ge_s (by omega) (by have := σ_lt hB j; omega)
theorem ne_t {t : Nat} (ht : t < 1024) : AluOp.apply (.setp .ne 32 true) [t, 0] = if t = 0 then 0 else 1 :=
  ne0 (by omega)

theorem addr_up {t B : Nat} (ht : t < 1024) (hB : B ≤ 1024) (j : Nat) :
    AluOp.apply (.add 32) [1024 + 4 * t, 4 * σ B j] = 1024 + 4 * (t + σ B j) := by
  have := σ_lt hB j; rw [add32 (by omega)]; omega

/-- The slot a stride above's address as `[%r+0]` takes it (`Src.disp`, at 32 bits; as `simp` writes it). -/
theorem disp_up {t B : Nat} (ht : t < 1024) (hB : B ≤ 1024) (j : Nat) :
    ofInt 32 (1024 + 4 * ((t : Int) + (σ B j : Int))) = 1024 + 4 * (t + σ B j) := by
  have := σ_lt hB j
  rw [show (1024 + 4 * ((t : Int) + (σ B j : Int))) = ((1024 + 4 * (t + σ B j) : Nat) : Int) by omega, ofInt_natCast]
  exact Nat.mod_eq_of_lt (by omega)

/-! ## The thread -/

theorem loopR_snoc (env : Env Reg Loc) (c t B : Nat) : ∀ (j : Nat) (xs : List It) (it : It),
    loopR env c t B j (xs ++ [it]) = loopR env c t B j xs ++ it.recs env c t B (j + xs.length)
  | j, [], it => by simp [loopR]
  | j, x :: xs, it => by
    simp only [List.cons_append, loopR, loopR_snoc env c t B (j + 1) xs it, List.append_assoc, List.length_cons]
    congr 3; omega

theorem its_snoc {t B : Nat} {xs : List It} {it : It} (h : Its t B xs) (hσ : σ B xs.length ≠ 0)
    (hs : Sum t B xs.length it.a it.b it.f) : Its t B (xs ++ [it]) := by
  intro j it' hj
  rcases Nat.lt_or_ge j xs.length with hlt | hge
  · rw [List.getElem?_append_left hlt] at hj; exact h j it' hj
  · rw [List.getElem?_append_right hge] at hj
    obtain ⟨hz, rfl⟩ : j - xs.length = 0 ∧ it = it' := by
      rcases hk : j - xs.length with _ | k <;> simp [hk] at hj; exact ⟨rfl, hj⟩
    obtain rfl : j = xs.length := by omega
    exact ⟨hσ, hs⟩

@[simp] theorem its_nil {t B : Nat} : Its t B [] := fun _ _ h => by simp at h

section Thread

variable {env : Env Reg Loc} {d : KDecoded} {vals : PTX.SReg → Nat} (hk : KEnv env d vals)
  (hD : d.Is body [.ntid .x, .ctaid .x, .tid .x] params) (hw : env.window = 0)
  (hs : ∀ u < vals (.ntid .x), env.bytes (.sp .shared) 4 4 (1024 + 4 * u) = some (slot (vals (.ctaid .x)) u))
include hk hD hw hs

theorem bytes_p0 : env.bytes (.sp .param) 8 8 262144 = some p0 :=
  hk.bytes_is hD (q := params[0]) (by simp [params])
theorem bytes_p1 : env.bytes (.sp .param) 8 8 524288 = some p1 :=
  hk.bytes_is hD (q := params[1]) (by simp [params])
theorem bytes_p2 : env.bytes (.sp .param) 4 4 786432 = some p2 :=
  hk.bytes_is hD (q := params[2]) (by simp [params])

omit hw hs in
/-- The kernel body has 43 lines. -/
theorem code_len : env.code.length = 43 := by rw [hk.code_is hD]; rfl

/-- The step of a line, its guard's two cases (`post_of_step`). -/
theorem post_at {k : Nat} {g : Guard Reg} {i : Instr Reg} {s s' : TState Reg} {r : StepOut Loc} (hpc : s.pc = k)
    (hl : body[k]? = some (g, i))
    (hv : Valid env s r s') :
    (g.eval env s = some true ∧ ∃ c, Instr.step env s i c = some (r, s')) ∨
      (g.eval env s = some false ∧ r = ⟨[], []⟩ ∧ s' = s.adv) := by
  unfold Valid at hv
  rw [hk.code_is hD, hpc, hl] at hv
  exact post_of_step hv

variable (ht : vals (.tid .x) < vals (.ntid .x)) (hB : vals (.ntid .x) ≤ 1024)
include ht hB

/-- Line 18, the first barrier. -/
theorem step18 {s s' : TState Reg} {rs : List (StepOut Loc)} {r : StepOut Loc} (hpc : s.pc = 18)
    (hA : ann env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.ntid .x)) 18 s rs) (hv : Valid env s r s') :
    A env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.ntid .x)) s' (rs ++ [r]) := by
  have hf := Valid.fault hv
  simp only [ann] at hA
  obtain ⟨hm, q1, R, hR, hK, h17, hA⟩ := hA
  obtain rfl : R = rs := by rcases hA with ⟨-, h⟩ | ⟨h, -⟩; exacts [h.symm, by simp [hf] at h]
  rcases barSync_step (by rw [hk.code_is hD, hpc]; rfl) hm hv with
    ⟨ins, u0, w0, u, w, -, rfl, rfl⟩ | ⟨ins, hins, rfl, rfl⟩
  · refine ⟨by simp [TState.adv, hpc], ?_⟩
    simp only [ann, TState.adv, hpc, mt] at hm ⊢
    exact ⟨hf, by simp [hm], q1, R, ins, u0, w0, u, w, hR, by simpa [K] using hK, by simpa using h17, by simp⟩
  · refine ⟨by simp [hpc], ?_⟩
    simp only [ann, hpc]
    exact ⟨hm, q1, R, hR, hK, h17, .inr ⟨by simp, ins, by simpa [hpc] using hins, by simp⟩⟩

/-- Line 30, the loop's barrier. -/
theorem step30 {s s' : TState Reg} {rs : List (StepOut Loc)} {r : StepOut Loc} (hpc : s.pc = 30)
    (hA : ann env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.ntid .x)) 30 s rs) (hv : Valid env s r s') :
    A env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.ntid .x)) s' (rs ++ [r]) := by
  have hf := Valid.fault hv
  simp only [ann] at hA
  obtain ⟨q1, W, xs, a, b, f, hW, hK, h17, hits, hm, h18, hσ0, hsum, hA⟩ := hA
  obtain rfl : rs = W ++ loopR env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.ntid .x)) 0 xs ++ part (vals (.ctaid .x)) (vals (.tid .x)) (vals (.ntid .x)) xs.length a b f :=
    by rcases hA with ⟨-, h⟩ | ⟨h, -⟩; exacts [h, by simp [hf] at h]
  rcases barSync_step (by rw [hk.code_is hD, hpc]; rfl) hm hv with
    ⟨ins, u0, w0, u, w, -, rfl, rfl⟩ | ⟨ins, hins, rfl, rfl⟩
  · refine ⟨by simp [TState.adv, hpc], ?_⟩
    simp only [ann, TState.adv, hpc, mt] at hm ⊢
    exact ⟨hf, q1, W, xs, ⟨a, b, f, ins, u0, w0, u, w⟩, hW, by simpa [K] using hK, by simpa using h17,
      its_snoc hits hσ0 hsum, by simp [hm], by simpa using h18, by simp⟩
  · refine ⟨by simp [hpc], ?_⟩
    simp only [ann, hpc]
    exact ⟨q1, W, xs, a, b, f, hW, hK, h17, hits, hm, h18, hσ0, hsum,
      .inr ⟨by simp, ins, by simpa [hpc] using hins, by simp⟩⟩

/-- Line 21, the loop's entry or its skip. -/
theorem step21 {s s' : TState Reg} {rs : List (StepOut Loc)} {r : StepOut Loc} (hpc : s.pc = 21)
    (hA : ann env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.ntid .x)) 21 s rs) (hv : Valid env s r s') :
    A env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.ntid .x)) s' (rs ++ [r]) := by
  have hf := Valid.fault hv
  simp only [ann] at hA
  obtain ⟨-, hm, q1, R, ins, u0, w0, u, w, hR, hK, h17, h18, h19, rfl⟩ := hA
  have hp := post_at hk hD hw hs hpc rfl hv
  have hW : Start env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.ntid .x)) q1 (R ++ [barRec env 0 18 ins u0 w0 u w, e, e, e]) :=
    ⟨R, ins, u0, w0, u, w, hR, rfl⟩
  by_cases h0 : σ (vals (.ntid .x)) 0 = 0
  · rcases hp with ⟨-, _, hp⟩ | ⟨hh, -⟩
    · simp only [Instr.step, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      refine ⟨by simp, ?_⟩
      simp only [ann]
      exact ⟨hf, q1, _, [], hW, hK, its_nil, h0, by simp [loopR, e]⟩
    · simp [Guard.eval, TState.num, TState.val, h19, h0] at hh
  · rcases hp with ⟨hh, -⟩ | ⟨-, rfl, rfl⟩
    · simp [Guard.eval, TState.num, TState.val, h19, h0] at hh
    · refine ⟨by simp [TState.adv, hpc], ?_⟩
      simp only [ann, TState.adv, hpc]
      exact ⟨hf, q1, _, [], hW, hK, h17, its_nil, by simpa using hm, h18, h0, by simp [loopR, e]⟩

/-- Line 23, the test against the stride. -/
theorem step23 {s s' : TState Reg} {rs : List (StepOut Loc)} {r : StepOut Loc} (hpc : s.pc = 23)
    (hA : ann env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.ntid .x)) 23 s rs) (hv : Valid env s r s') :
    A env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.ntid .x)) s' (rs ++ [r]) := by
  have hf := Valid.fault hv
  simp only [ann] at hA
  obtain ⟨-, q1, W, xs, hW, hK, h17, hits, hm, h18, hσ0, h20, rfl⟩ := hA
  have hp := post_at hk hD hw hs hpc rfl hv
  by_cases hlt : σ (vals (.ntid .x)) xs.length ≤ vals (.tid .x)
  · rcases hp with ⟨-, _, hp⟩ | ⟨hh, -⟩
    · simp only [Instr.step, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      refine ⟨by simp, ?_⟩
      simp only [ann]
      exact ⟨q1, W, xs, .num 0, .num 0, 0, hW, hK, h17, hits, hm, h18, hσ0, fun h => absurd h (by omega),
        .inl ⟨hf, by simp [part, show ¬vals (.tid .x) < σ (vals (.ntid .x)) xs.length by omega, e]⟩⟩
    · simp [Guard.eval, TState.num, TState.val, h20, hlt] at hh
  · rcases hp with ⟨hh, -⟩ | ⟨-, rfl, rfl⟩
    · simp [Guard.eval, TState.num, TState.val, h20, hlt] at hh
    · refine ⟨by simp [TState.adv, hpc], ?_⟩
      simp only [ann, TState.adv, hpc]
      exact ⟨hf, q1, W, xs, hW, hK, h17, hits, hm, h18, by omega, by simp [e]⟩

/-- Line 28, the sum (`add.rn.f32`, a value PTX gives). -/
theorem step28 {s s' : TState Reg} {rs : List (StepOut Loc)} {r : StepOut Loc} (hpc : s.pc = 28)
    (hA : ann env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.ntid .x)) 28 s rs) (hv : Valid env s r s') :
    A env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.ntid .x)) s' (rs ++ [r]) := by
  have hf := Valid.fault hv
  simp only [ann] at hA
  obtain ⟨-, q1, W, xs, a, b, na, nb, hW, hK, h17, hits, hm, h18, hlt, ha, hb, h23, h24, rfl⟩ := hA
  obtain ⟨n, hn⟩ := valid_line (by rw [hk.code_is hD, hpc]; rfl) hv
  simp [Instr.step, guard, AluOp.arity, Float.Arith.arity, TState.num, TState.val, h23, h24] at hn
  by_cases hg : (AluOp.flt .add Float.f32 1 .rn false false).gives [nb, na] n = true
  swap; · simp [hg] at hn
  simp only [hg, ite_true] at hn
  obtain ⟨rfl, rfl⟩ : r = ⟨[], []⟩ ∧ s' = (s.set 25 n).adv := by simpa using hn.symm
  refine ⟨by simp [TState.adv, TState.set, hpc], ?_⟩
  simp only [ann, TState.adv, TState.set, hpc]
  refine ⟨hf, q1, W, xs, a, b, n, hW, by simpa [K] using hK, by simpa using h17, hits, hm, by simpa using h18, hlt,
    fun _ => ⟨na, nb, ha, hb, hg⟩, by simp, by simp [e]⟩

/-- Line 33, the branch back or out. -/
theorem step33 {s s' : TState Reg} {rs : List (StepOut Loc)} {r : StepOut Loc} (hpc : s.pc = 33)
    (hA : ann env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.ntid .x)) 33 s rs) (hv : Valid env s r s') :
    A env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.ntid .x)) s' (rs ++ [r]) := by
  have hf := Valid.fault hv
  simp only [ann] at hA
  obtain ⟨-, q1, W, xs, it, hW, hK, h17, hits, hm, h18, h26, rfl⟩ := hA
  have hp := post_at hk hD hw hs hpc rfl hv
  have hrs : W ++ loopR env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.ntid .x)) 0 xs ++ part (vals (.ctaid .x)) (vals (.tid .x)) (vals (.ntid .x)) xs.length it.a it.b it.f ++
      [barRec env (xs.length + 1) 30 it.ins it.u0 it.w0 it.u it.w, e, e] ++ [e] =
      W ++ loopR env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.ntid .x)) 0 (xs ++ [it]) := by
    simp [loopR_snoc, It.recs]
  by_cases h0 : σ (vals (.ntid .x)) (xs.length + 1) = 0
  · rcases hp with ⟨hh, -⟩ | ⟨-, rfl, rfl⟩
    · simp [Guard.eval, TState.num, TState.val, h26, h0] at hh
    · refine ⟨by simp [TState.adv, hpc], ?_⟩
      simp only [ann, TState.adv, hpc]
      exact ⟨hf, q1, W, xs ++ [it], hW, hK, hits, by simpa using h0, hrs⟩
  · rcases hp with ⟨-, _, hp⟩ | ⟨hh, -⟩
    · simp only [Instr.step, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      refine ⟨by simp, ?_⟩
      simp only [ann]
      exact ⟨hf, q1, W, xs ++ [it], hW, hK, h17, hits, by simpa using hm, by simpa using h18, by simpa using h0, hrs⟩
    · simp [Guard.eval, TState.num, TState.val, h26, h0] at hh

set_option maxHeartbeats 4000000 in
/-- Lines 0–17: the parameters, the index, the input's load and the slot's store. -/
theorem step_lo {s s' : TState Reg} {rs : List (StepOut Loc)} {r : StepOut Loc} {k : Nat} (hpc : s.pc = k) (hk16 : k ≤ 16)
    (hA : ann env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.ntid .x)) k s rs) (hv : Valid env s r s') :
    A env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.ntid .x)) s' (rs ++ [r]) := by
  have hcode := hk.code_is hD
  have hp0 := bytes_p0 hk hD hw hs
  have hp1 := bytes_p1 hk hD hw hs
  have hp2 := bytes_p2 hk hD hw hs
  have hsl := hs (vals (.tid .x)) ht
  have hf := Valid.fault hv
  interval_cases k
  all_goals try (simp [ann] at hA; done)
  all_goals kstep hcode hpc hv [A, ann, TState.adv, TState.set, TState.num, TState.val, e, ld, st, nc, ex, pre, body, K,
    First, Round0, hw, addr_slot (ht.trans_le hB), mt]

/-- Line 17, the first value's store to the thread's slot. -/
theorem step17 {s s' : TState Reg} {rs : List (StepOut Loc)} {r : StepOut Loc} (hpc : s.pc = 17)
    (hA : ann env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.ntid .x)) 17 s rs) (hv : Valid env s r s') :
    A env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.ntid .x)) s' (rs ++ [r]) := by
  have hf := Valid.fault hv
  simp only [ann] at hA
  obtain ⟨-, hm, w0, w1, w2, q0, q1, n, I, v, h0, h1, h2, hF, hK, h11, h17, rfl⟩ := hA
  rcases post_at hk hD hw hs hpc rfl hv with ⟨-, _, hp⟩ | ⟨hh, -⟩
  · simp [Instr.step, Env.elems_one, TState.num, TState.val, h17, h11, disp_slot (ht.trans_le hB), hs (vals (.tid .x)) ht] at hp
    obtain ⟨rfl, rfl⟩ := hp
    refine ⟨by simp [TState.adv, hpc], ?_⟩
    simp only [ann, TState.adv, hpc]
    exact ⟨hm, q1, _, ⟨w0, w1, w2, q0, n, I, v, h0, h1, h2, hF, rfl⟩, hK, h17, .inl ⟨hf, by simp [st, e]⟩⟩
  · simp [Guard.eval] at hh

set_option maxHeartbeats 4000000 in
/-- Lines 19–29 but the loop's entry, test and sum. -/
theorem step_mid {s s' : TState Reg} {rs : List (StepOut Loc)} {r : StepOut Loc} {k : Nat} (hpc : s.pc = k)
    (hk1 : 19 ≤ k) (hk2 : k ≤ 27) (h21 : k ≠ 21) (h23 : k ≠ 23)
    (hA : ann env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.ntid .x)) k s rs) (hv : Valid env s r s') :
    A env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.ntid .x)) s' (rs ++ [r]) := by
  have hcode := hk.code_is hD
  have hsl := hs (vals (.tid .x)) ht
  have hup : ∀ j, vals (.tid .x) < σ (vals (.ntid .x)) j →
      env.bytes (.sp .shared) 4 4 (1024 + 4 * (vals (.tid .x) + σ (vals (.ntid .x)) j)) = some (slot (vals (.ctaid .x)) (vals (.tid .x) + σ (vals (.ntid .x)) j)) :=
    fun j hj => hs _ (by have := σ_le (vals (.ntid .x)) j; omega)
  have hf := Valid.fault hv
  interval_cases k
  all_goals try (simp [ann] at hA; done)
  all_goals kstep hcode hpc hv [A, ann, TState.adv, TState.set, TState.num, TState.val, e, ld, st, nc, ex, pre, body, K,
    part, hw, shr_B hB, shr_σ hB, shl_σ hB, addr_up (ht.trans_le hB) hB, disp_slot (ht.trans_le hB), disp_up (ht.trans_le hB) hB, geσ (ht.trans_le hB) hB, eqσ hB, setp_eq_00, mt]

set_option maxHeartbeats 4000000 in
/-- Lines 31–43 but the branch back: the halving, the end. -/
theorem step_hi {s s' : TState Reg} {rs : List (StepOut Loc)} {r : StepOut Loc} {k : Nat} (hpc : s.pc = k)
    (hk1 : 31 ≤ k) (hk2 : k ≤ 43) (h33 : k ≠ 33)
    (hA : ann env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.ntid .x)) k s rs) (hv : Valid env s r s') :
    A env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.ntid .x)) s' (rs ++ [r]) := by
  have hcode := hk.code_is hD
  have hz : env.bytes (.sp .shared) 4 4 1024 = some (slot (vals (.ctaid .x)) 0) := by simpa using hs 0 (by omega)
  have hf := Valid.fault hv
  interval_cases k
  all_goals try (simp [ann] at hA; done)
  all_goals kstep hcode hpc hv [A, ann, TState.adv, TState.set, TState.num, TState.val, e, ld, st, nc, ex, pre, body, K,
    Fin0, hw, shr_σ hB, neσ hB, ne_t (ht.trans_le hB), setp_ne_00, mt]

/-- Line 29, the sum's store. -/
theorem step29 {s s' : TState Reg} {rs : List (StepOut Loc)} {r : StepOut Loc} (hpc : s.pc = 29)
    (hA : ann env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.ntid .x)) 29 s rs) (hv : Valid env s r s') :
    A env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.ntid .x)) s' (rs ++ [r]) := by
  have hf := Valid.fault hv
  simp only [ann] at hA
  obtain ⟨-, q1, W, xs, a, b, f, hW, hK, h17, hits, hm, h18, hlt, hsum, h25, rfl⟩ := hA
  rcases post_at hk hD hw hs hpc rfl hv with ⟨-, _, hp⟩ | ⟨hh, -⟩
  · simp [Instr.step, Env.elems_one, TState.num, TState.val, h17, h25, disp_slot (ht.trans_le hB), hs (vals (.tid .x)) ht] at hp
    obtain ⟨rfl, rfl⟩ := hp
    refine ⟨by simp [TState.adv, hpc], ?_⟩
    simp only [ann, TState.adv, hpc]
    exact ⟨q1, W, xs, a, b, f, hW, hK, h17, hits, hm, h18, by omega, hsum, .inl ⟨hf, by simp [part, hlt, st, ld, e]⟩⟩
  · simp [Guard.eval] at hh

/-- **The annotation holds of every run** of a thread of CTA `vals (.ctaid .x)`, `%tid.x` `vals (.tid .x)` below 1024, in a CTA of
`vals (.ntid .x) ≤ 1024` threads. -/
theorem annot : Inv env (A env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.ntid .x))) := by
  refine ⟨⟨by simp [Env.start, hk.entry], ?_⟩, ?_⟩
  · simp [Env.start, hk.entry, ann, mt, hk.initial_is hD]
  rintro s rs r s' ⟨hle, hA⟩ hv
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle
  have := hk; have := hD; have := hw; have := hs; have := ht; have := hB
  by_cases a1 : k ≤ 16
  · exact step_lo hk hD hw hs ht hB hpc a1 hA hv
  by_cases a2 : k = 17
  · subst a2; exact step17 hk hD hw hs ht hB hpc hA hv
  by_cases a3 : k = 18
  · subst a3; exact step18 hk hD hw hs ht hB hpc hA hv
  by_cases a4 : k = 21
  · subst a4; exact step21 hk hD hw hs ht hB hpc hA hv
  by_cases a5 : k = 23
  · subst a5; exact step23 hk hD hw hs ht hB hpc hA hv
  by_cases a6 : k ≤ 27
  · exact step_mid hk hD hw hs ht hB hpc (by omega) a6 a4 a5 hA hv
  by_cases a7 : k = 28
  · subst a7; exact step28 hk hD hw hs ht hB hpc hA hv
  by_cases a8 : k = 29
  · subst a8; exact step29 hk hD hw hs ht hB hpc hA hv
  by_cases a9 : k = 30
  · subst a9; exact step30 hk hD hw hs ht hB hpc hA hv
  by_cases a10 : k = 33
  · subst a10; exact step33 hk hD hw hs ht hB hpc hA hv
  exact step_hi hk hD hw hs ht hB hpc (by omega) hle a10 hA hv

end Thread

/-! ## The launch -/

/-- **Slot `u` of CTA `c`'s array `s`**, as each of its threads addresses it (`1024 + 4u`, the decode's base of `s`),
where the launch's dynamic shared memory holds it. -/
theorem bytes_slot {d : KDecoded} (hd : decodeKernelText text = .ok d) (ℓ : KLaunch) (single : ℓ.cluster = (1, 1, 1))
    (c t : Nat) {u : Nat}
    (hu : 4 * u + 4 ≤ ℓ.dyn) (hw : u < 1024) : (ℓ.env d c t).bytes (.sp .shared) 4 4 (1024 + 4 * u) = some (slot c u) := by
  have h := decoded_s
  rw [hd] at h
  simp only [Except.toOption, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
  obtain ⟨hext, v₀, hvs₀, hn, -, hal, hb⟩ : d.ext = some "s" ∧ ∃ v : Var, d.V.vars.filter (·.space == .shared) = [v] ∧
      v.name = "s" ∧ v.size = 0 ∧ v.align = 16 ∧ v.base = 1024 := by simpa using h
  have hsh : v₀.space = .shared := by
    have : v₀ ∈ d.V.vars.filter (·.space == .shared) := by rw [hvs₀]; simp
    simpa using (List.mem_filter.1 this).2
  have hvs : (d.vars ℓ.dyn).vars.filter (·.space == .shared) = [{ v₀ with size := ℓ.dyn }] := by
    rw [d.vars_shared, hvs₀]; simp [hext, hn]
  have hloc : ∀ al j, al ∣ 4 → j < 4 → al ∣ j →
      (ℓ.env d c t).locate (.sp .shared) al (1024 + 4 * u + j) = some (.byte "s" (some (c, none)) (4 * u + j)) := by
    intro al j hal4 hj halj
    have hw : 1024 + 4 * u + j < PTX.ctaSharedWindow := by unfold PTX.ctaSharedWindow; omega
    simp only [KLaunch.env, Front.threadEnv, KLaunch.locate, KLaunch.clusters, single,
      Vars.locateIn, Nat.div_eq_of_lt hw, Nat.mod_eq_of_lt hw, Clusters.rank_one, ite_true, Vars.locate, hvs]
    have h1 : v₀.align % al = 0 := by rw [hal]; exact Nat.mod_eq_zero_of_dvd (Nat.dvd_trans hal4 (by norm_num))
    have h2 : (1024 + 4 * u + j - 1024) % al = 0 := Nat.mod_eq_zero_of_dvd (by
      rw [show 1024 + 4 * u + j - 1024 = 4 * u + j by omega]
      exact Nat.dvd_add (Nat.dvd_trans hal4 (Nat.dvd_mul_right 4 u)) halj)
    have h3 : 1024 + 4 * u + j < 1024 + ℓ.dyn := by omega
    simp [hb, hn, hsh, h1, h2, h3]
    omega
  unfold Env.bytes
  rw [show 1024 + 4 * u = 1024 + 4 * u + 0 by rfl, hloc 4 0 (dvd_refl 4) (by decide) (dvd_zero 4)]
  simp only [Option.isSome_some, guard, ite_true, pure_bind, slot, Nat.add_zero]
  exact mapM_some fun j hj => by
    have hj4 : j < 4 := List.mem_range.1 hj
    exact hloc 1 j (one_dvd 4) hj4 (one_dvd j)

/-- A thread of a 1-D launch. -/
abbrev Th (G B D : Nat) (args : List Nat) (allocs : List Alloc) :=
  Fin (KLaunch.line G B D args allocs).nctas × Fin (KLaunch.line G B D args allocs).nthreads

section Line

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {G B D : Nat} {args : List Nat} {allocs : List Alloc}
include hd

omit hd in
theorem th_lt (th : Th G B D args allocs) : (th.1 : Nat) < G ∧ (th.2 : Nat) < B := by
  have h1 := th.1.isLt; have h2 := th.2.isLt
  simp only [KLaunch.nctas, KLaunch.nthreads, PTX.vol, KLaunch.line, Nat.mul_one] at h1 h2
  exact ⟨h1, h2⟩

omit hd in
/-- A thread's `%tid.x`, `%ctaid.x` and `%ntid.x` in a 1-D launch. -/
theorem sregs (d : KDecoded) (th : Th G B D args allocs) :
    let ℓ := KLaunch.line G B D args allocs
    let vals := sregOf (ℓ.clusters) ℓ.block ℓ.gridid th.1 (ℓ.env d th.1 th.2)
    vals (.tid .x) = th.2 ∧ vals (.ctaid .x) = th.1 ∧ vals (.ntid .x) = B := by
  obtain ⟨h1, h2⟩ := th_lt th
  simp [sregOf, pos, coord, KLaunch.line, KLaunch.env, Front.threadEnv, Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2]

/-- **Every thread's annotation**, in a 1-D launch of at most 1024 threads a CTA. -/
theorem th_annot (hB : B ≤ 1024) (hdyn : 4 * B ≤ D) (th : Th G B D args allocs) :
    Inv ((KLaunch.line G B D args allocs).env d th.1 th.2) (A ((KLaunch.line G B D args allocs).env d th.1 th.2) th.1 th.2 B) := by
  obtain ⟨h0, h6, h3⟩ := sregs d th
  have := annot (KLaunch.kenv (KLaunch.line G B D args allocs) d th.1 th.2) (KDecoded.is_of decoded hd)
    (by simp only [KLaunch.env, Front.threadEnv, KLaunch.clusters, KLaunch.line,
      Clusters.rank_one, Nat.zero_mul])
    (fun u hu => by rw [h6]; exact bytes_slot hd _ (by rfl) _ _ (by rw [h3] at hu; simp only [KLaunch.line]; omega) (by rw [h3] at hu; omega))
    (by rw [h0, h3]; exact (th_lt th).2) (by rw [h3]; exact hB)
  rwa [h0, h6, h3] at this

end Line

/-! ## The rounds -/

/-- The barriers' lines: the first at 18, the loop's at 30. -/
def site (m : Nat) : Nat := if m = 0 then 18 else 30

section Rounds

variable {env : Env Reg Loc} {c t B : Nat}

/-- A footprint of global bytes or of CTA `c`'s. -/
def Own (c : Nat) (ls : List Loc) : Prop := ∀ l ∈ ls, l.ByteAt none ∨ ∃ nm b, l = .byte nm (some (c, none)) b

theorem own_none {ls : List Loc} (h : ∀ l ∈ ls, l.ByteAt none) : Own c ls :=
  fun l hl => .inl (h l hl)

@[simp] theorem own_slot (u : Nat) : Own c (slot c u) := fun l hl => by
  simp only [slot, List.mem_map] at hl; obtain ⟨j, -, rfl⟩ := hl; exact .inr ⟨_, _, rfl⟩
@[simp] theorem own_p0 : Own c p0 := own_none fun l hl => by simp only [p0, List.mem_map] at hl; obtain ⟨j, -, rfl⟩ := hl; rfl
@[simp] theorem own_p1 : Own c p1 := own_none fun l hl => by simp only [p1, List.mem_map] at hl; obtain ⟨j, -, rfl⟩ := hl; rfl
@[simp] theorem own_p2 : Own c p2 := own_none fun l hl => by simp only [p2, List.mem_map] at hl; obtain ⟨j, -, rfl⟩ := hl; rfl

@[simp] theorem data_e : e.Data c := ⟨rfl, .inl rfl⟩
@[simp] theorem data_ex : ex.Data c := ⟨rfl, .inr ⟨_, rfl, trivial⟩⟩
@[simp] theorem data_ld {ls : List Loc} {v : Val} (h : Own c ls) : (ld ls v).Data c :=
  ⟨rfl, .inr ⟨_, rfl, h, .inl ⟨_, _, rfl⟩⟩⟩
@[simp] theorem data_st {ls : List Loc} {n : Nat} (h : Own c ls) : (st ls n).Data c :=
  ⟨rfl, .inr ⟨_, rfl, h, .inr (.inl ⟨_, _, rfl⟩)⟩⟩
@[simp] theorem data_nc {ls : List Loc} {v : Val} (h : Own c ls) : (nc ls v).Data c :=
  ⟨rfl, .inr ⟨_, rfl, h, .inr (.inr ⟨_, rfl⟩)⟩⟩
@[simp] theorem data_badRec {m k : Nat} {ins : Offers} : (badRec env m k ins).Data c ↔ False := by
  simp [StepOut.Data, badRec, Ev.Data]

variable (hg : ∀ al k n ls, env.bytes (.sp .global) al k n = some ls → ∀ l ∈ ls, l.ByteAt none)
include hg

theorem first_data {q n v : Nat} {I : List (StepOut Loc)} (hF : First env c B t q n I v) : ∀ r ∈ I, r.Data c := by
  rcases hF with ⟨-, rfl, -⟩ | ⟨-, ls, x, hls, -, rfl⟩
  · simp
  · simp [own_none (c := c) (hg _ _ _ _ hls)]

theorem round0_data {q1 : Nat} {R : List (StepOut Loc)} (hR : Round0 env c t B q1 R) : ∀ r ∈ R, r.Data c := by
  obtain ⟨w0, w1, w2, q0, n, I, v, -, -, -, hF, rfl⟩ := hR
  have := first_data hg hF
  simp only [List.forall_mem_append, List.forall_mem_cons]
  simp_all [pre]

theorem start_phased {q1 : Nat} {W : List (StepOut Loc)} (hW : Start env c t B q1 W) : Phased env c site 1 W := by
  obtain ⟨R, ins, u0, w0, u, w, hR, rfl⟩ := hW
  have h := Phased.bar (env := env) (site := site) (ins := ins) (u0 := u0) (w0 := w0) (u := u) (w := w)
    (Phased.of_data (env := env) (round0_data hg hR))
  simpa [site] using Phased.app h (ds := [e, e, e]) (by simp)

omit hg in
theorem part_data {j : Nat} {a b : Val} {f : Nat} : ∀ r ∈ part c t B j a b f, r.Data c := by
  unfold part; split_ifs <;> simp

omit hg in
theorem loop_phased : ∀ (xs : List It) (j : Nat) (rs : List (StepOut Loc)), Phased env c site (j + 1) rs →
    Phased env c site (j + 1 + xs.length) (rs ++ loopR env c t B j xs)
  | [], j, rs, h => by simpa [loopR] using h
  | it :: xs, j, rs, h => by
    have h1 := Phased.bar (site := site) (ins := it.ins) (u0 := it.u0) (w0 := it.w0) (u := it.u) (w := it.w)
      (Phased.app h (part_data (c := c) (t := t) (B := B) (j := j) (a := it.a) (b := it.b) (f := it.f)))
    have h2 := Phased.app h1 (ds := [e, e, e]) (by simp)
    have h3 := loop_phased xs (j + 1) _ (by simpa [site] using h2)
    rw [show j + 1 + (it :: xs).length = j + 1 + 1 + xs.length by simp; omega]
    simpa [loopR, It.recs, site] using h3

theorem fin_data {q1 : Nat} {P : List (StepOut Loc)} (hP : Fin0 env c t q1 P) : ∀ r ∈ P, r.Data c := by
  rcases hP with ⟨-, rfl⟩ | ⟨-, v, nv, ls, -, hls, rfl⟩
  · simp
  · simp [own_none (c := c) (hg _ _ _ _ hls)]

end Rounds

/-! ## Each thread's records: phased, bounded -/

section Shape

variable {env : Env Reg Loc} {c t B : Nat}

theorem pre_data {w0 w1 w2 : Val} : ∀ r ∈ pre w0 w1 w2, r.Data c := by simp [pre]

theorem its_len {xs : List It} (hits : Its t B xs) (hB : B ≤ 1024) : xs.length ≤ 10 := by
  by_contra h
  obtain ⟨it, hit⟩ : ∃ it, xs[10]? = some it := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  have := (hits 10 it hit).1
  simp only [σ, Nat.shiftRight_eq_div_pow] at this
  exact this (Nat.div_eq_of_lt (by norm_num; omega))

theorem its_len_lt {xs : List It} (hits : Its t B xs) (hσ : σ B xs.length ≠ 0) (hB : B ≤ 1024) : xs.length ≤ 9 := by
  have := its_len hits hB
  by_contra h
  have h10 : xs.length = 10 := by omega
  rw [h10] at hσ
  simp only [σ, Nat.shiftRight_eq_div_pow] at hσ
  exact hσ (Nat.div_eq_of_lt (by norm_num; omega))

theorem part_len {j : Nat} {a b : Val} {f : Nat} : (part c t B j a b f).length ≤ 8 := by
  unfold part; split_ifs <;> simp

theorem loopR_len : ∀ (j : Nat) (xs : List It), (loopR env c t B j xs).length ≤ 12 * xs.length
  | _, [] => by simp [loopR]
  | j, it :: xs => by
    have := loopR_len (j + 1) xs
    have := part_len (c := c) (t := t) (B := B) (j := j) (a := it.a) (b := it.b) (f := it.f)
    simp only [loopR, It.recs, List.length_append, List.length_cons, List.length_nil, List.length_cons]; omega

theorem round0_len {q1 : Nat} {R : List (StepOut Loc)} (hR : Round0 env c t B q1 R) : R.length ≤ 18 := by
  obtain ⟨w0, w1, w2, q0, n, I, v, -, -, -, hF, rfl⟩ := hR
  rcases hF with ⟨-, rfl, -⟩ | ⟨-, ls, x, -, -, rfl⟩ <;> simp [pre]

theorem first_data_len {q n v : Nat} {I : List (StepOut Loc)} (hF : First env c B t q n I v) : I.length ≤ 4 := by
  rcases hF with ⟨-, rfl, -⟩ | ⟨-, ls, x, -, -, rfl⟩ <;> simp

theorem start_len {q1 : Nat} {W : List (StepOut Loc)} (hW : Start env c t B q1 W) : W.length ≤ 22 := by
  obtain ⟨R, ins, u0, w0, u, w, hR, rfl⟩ := hW
  have := round0_len hR; simp; omega

theorem fin_len {q1 : Nat} {P : List (StepOut Loc)} (hP : Fin0 env c t q1 P) : P.length ≤ 7 := by
  rcases hP with ⟨-, rfl⟩ | ⟨-, v, nv, ls, -, -, rfl⟩ <;> simp

theorem len_bar0 {q1 : Nat} {R ds : List (StepOut Loc)} {ins : Offers} {u0 w0 u w : Val} (hR : Round0 env c t B q1 R)
    (hds : ds.length ≤ 3) : (R ++ barRec env 0 18 ins u0 w0 u w :: ds).length ≤ 157 := by
  have := round0_len hR; simp; omega

theorem len_loop {q1 : Nat} {W ds : List (StepOut Loc)} {xs : List It} (hW : Start env c t B q1 W) (hits : Its t B xs)
    (hB : B ≤ 1024) (hds : ds.length ≤ 15) : (W ++ loopR env c t B 0 xs ++ ds).length ≤ 157 := by
  have := start_len hW; have := its_len hits hB; have := loopR_len (env := env) (c := c) (t := t) (B := B) 0 xs
  simp; omega

theorem len_loop_bar {q1 : Nat} {W ds : List (StepOut Loc)} {xs : List It} {it : It} {a b : Val} {f : Nat} {ins : Offers}
    {u0 w0 u w : Val} (hW : Start env c t B q1 W) (hits : Its t B (xs ++ [it])) (hB : B ≤ 1024) (hds : ds.length ≤ 2) :
    (W ++ loopR env c t B 0 xs ++ part c t B xs.length a b f ++ barRec env (xs.length + 1) 30 ins u0 w0 u w :: ds).length
      ≤ 157 := by
  have := start_len hW; have := its_len hits hB; have := loopR_len (env := env) (c := c) (t := t) (B := B) 0 xs
  have := part_len (c := c) (t := t) (B := B) (j := xs.length) (a := a) (b := b) (f := f)
  simp at *; omega

theorem len_loop0 {q1 : Nat} {W : List (StepOut Loc)} {xs : List It} (hW : Start env c t B q1 W) (hits : Its t B xs)
    (hB : B ≤ 1024) : (W ++ loopR env c t B 0 xs).length ≤ 157 := by
  simpa using len_loop (ds := []) hW hits hB (by simp)

theorem len_part {q1 : Nat} {W ds : List (StepOut Loc)} {xs : List It} {a b : Val} {f : Nat} (hW : Start env c t B q1 W)
    (hits : Its t B xs) (hσ : σ B xs.length ≠ 0) (hB : B ≤ 1024) (hds : ds.length ≤ 1) :
    (W ++ loopR env c t B 0 xs ++ part c t B xs.length a b f ++ ds).length ≤ 157 := by
  have := start_len hW; have := its_len_lt hits hσ hB; have := loopR_len (env := env) (c := c) (t := t) (B := B) 0 xs
  have := part_len (c := c) (t := t) (B := B) (j := xs.length) (a := a) (b := b) (f := f)
  simp at *; omega

theorem len_fin {q1 : Nat} {W P ds : List (StepOut Loc)} {xs : List It} (hW : Start env c t B q1 W) (hits : Its t B xs)
    (hB : B ≤ 1024) (hP : Fin0 env c t q1 P) (hds : ds.length ≤ 1) : (W ++ loopR env c t B 0 xs ++ P ++ ds).length ≤ 157 := by
  have := start_len hW; have := its_len hits hB; have := loopR_len (env := env) (c := c) (t := t) (B := B) 0 xs
  have := fin_len hP
  simp at *; omega

set_option maxHeartbeats 4000000 in
/-- **A thread's run has at most 157 records**, the loop's iterations at most 10 (`B ≤ 1024`). -/
theorem len_le {s : TState Reg} {rs : List (StepOut Loc)} (hA : A env c t B s rs) (hB : B ≤ 1024) : rs.length ≤ 157 := by
  walk_lines
  all_goals first
    | (simp [pre]; done)
    | (have := round0_len ‹Round0 _ _ _ _ _ _›; simp; omega)
    | (have := first_data_len ‹First _ _ _ _ _ _ _ _›; simp [pre]; omega)
    | exact len_bar0 ‹_› (by simp)
    | exact len_loop ‹_› ‹_› hB (by simp)
    | exact len_loop0 ‹_› ‹_› hB
    | (simpa using len_part (ds := []) ‹_› ‹_› ‹_› hB (by simp))
    | exact len_part ‹_› ‹_› ‹_› hB (by simp)
    | exact len_loop_bar ‹_› ‹_› hB (by simp)
    | (simpa using len_fin (ds := []) ‹_› ‹_› hB ‹_› (by simp))
    | exact len_fin ‹_› ‹_› hB ‹_› (by simp)

end Shape

section Phase

variable {env : Env Reg Loc} {c t B : Nat}
  (hg : ∀ al k n ls, env.bytes (.sp .global) al k n = some ls → ∀ l ∈ ls, l.ByteAt none)
include hg

theorem pre_ds {w0 w1 w2 : Val} {q n v : Nat} {I ds : List (StepOut Loc)} (hF : First env c B t q n I v)
    (hds : ∀ r ∈ ds, r.Data c) : ∀ r ∈ pre w0 w1 w2 ++ I ++ ds, r.Data c := by
  have := first_data hg hF
  simp only [List.forall_mem_append]; exact ⟨⟨pre_data, this⟩, hds⟩

theorem bar0_phased {q1 : Nat} {R ds : List (StepOut Loc)} {ins : Offers} {u0 w0 u w : Val} (hR : Round0 env c t B q1 R)
    (hds : ∀ r ∈ ds, r.Data c) : Phased env c site 1 (R ++ barRec env 0 18 ins u0 w0 u w :: ds) := by
  have h := Phased.bar (env := env) (site := site) (ins := ins) (u0 := u0) (w0 := w0) (u := u) (w := w)
    (Phased.of_data (env := env) (round0_data hg hR))
  simpa [site] using Phased.app h hds

theorem loop_ds {q1 : Nat} {W ds : List (StepOut Loc)} {xs : List It} (hW : Start env c t B q1 W)
    (hds : ∀ r ∈ ds, r.Data c) : Phased env c site (1 + xs.length) (W ++ loopR env c t B 0 xs ++ ds) := by
  have := Phased.app (loop_phased (t := t) (B := B) xs 0 W (start_phased hg hW)) hds
  simpa [Nat.add_comm] using this

theorem loop_bar {q1 : Nat} {W ds : List (StepOut Loc)} {xs : List It} {a b : Val} {f : Nat} {ins : Offers}
    {u0 w0 u w : Val} (hW : Start env c t B q1 W) (hds : ∀ r ∈ ds, r.Data c) :
    Phased env c site (1 + xs.length + 1)
      (W ++ loopR env c t B 0 xs ++ part c t B xs.length a b f ++ barRec env (xs.length + 1) 30 ins u0 w0 u w :: ds) := by
  have h := Phased.bar (env := env) (site := site) (ins := ins) (u0 := u0) (w0 := w0) (u := u) (w := w)
    (loop_ds (ds := part c t B xs.length a b f) (xs := xs) hg hW part_data)
  have := Phased.app h hds
  simpa [site, Nat.add_comm] using this

theorem bad0 {q1 : Nat} {R : List (StepOut Loc)} {ins : Offers} (hR : Round0 env c t B q1 R) :
    PhasedUpTo env c site (R ++ [badRec env 0 18 ins]) :=
  .inr ⟨0, R, ins, Phased.of_data (round0_data hg hR), by simp [site]⟩

theorem bad30 {q1 : Nat} {W : List (StepOut Loc)} {xs : List It} {a b : Val} {f : Nat} {ins : Offers}
    (hW : Start env c t B q1 W) :
    PhasedUpTo env c site
      (W ++ loopR env c t B 0 xs ++ part c t B xs.length a b f ++ [badRec env (xs.length + 1) 30 ins]) :=
  .inr ⟨1 + xs.length, _, ins, loop_ds (ds := part c t B xs.length a b f) hg hW part_data,
    by simp [site, Nat.add_comm]⟩

theorem up_ds {q1 : Nat} {W ds : List (StepOut Loc)} {xs : List It} (hW : Start env c t B q1 W)
    (hds : ∀ r ∈ ds, r.Data c) : PhasedUpTo env c site (W ++ loopR env c t B 0 xs ++ ds) := .inl ⟨_, loop_ds hg hW hds⟩

theorem up0 {q1 : Nat} {W : List (StepOut Loc)} {xs : List It} (hW : Start env c t B q1 W) :
    PhasedUpTo env c site (W ++ loopR env c t B 0 xs) := by
  simpa using up_ds (ds := []) hg (xs := xs) hW (by simp)

theorem up_fin {q1 : Nat} {W P : List (StepOut Loc)} {xs : List It} (hW : Start env c t B q1 W) (hP : Fin0 env c t q1 P) :
    PhasedUpTo env c site (W ++ loopR env c t B 0 xs ++ P ++ [ex]) := by
  simpa using up_ds (ds := P ++ [ex]) hg (xs := xs) hW
    (by simp only [List.forall_mem_append]; exact ⟨fin_data hg hP, by simp [data_ex]⟩)

theorem up_bar {q1 : Nat} {W ds : List (StepOut Loc)} {xs : List It} {a b : Val} {f : Nat} {ins : Offers}
    {u0 w0 u w : Val} (hW : Start env c t B q1 W) (hds : ∀ r ∈ ds, r.Data c) :
    PhasedUpTo env c site
      (W ++ loopR env c t B 0 xs ++ part c t B xs.length a b f ++ barRec env (xs.length + 1) 30 ins u0 w0 u w :: ds) :=
  .inl ⟨_, loop_bar hg hW hds⟩

theorem up_bar0 {q1 : Nat} {R ds : List (StepOut Loc)} {ins : Offers} {u0 w0 u w : Val} (hR : Round0 env c t B q1 R)
    (hds : ∀ r ∈ ds, r.Data c) : PhasedUpTo env c site (R ++ barRec env 0 18 ins u0 w0 u w :: ds) :=
  .inl ⟨1, bar0_phased hg hR hds⟩

/-- A data record of the annotation's lists. -/
macro "data_leaf" : tactic => `(tactic| first
  | exact pre_data | exact part_data | exact data_e | exact data_ex
  | (refine data_ld ?_; simp; done) | (refine data_st ?_; simp; done)
  | (apply first_data; assumption; assumption)
  | (apply round0_data; assumption; assumption)
  | (apply fin_data; assumption; assumption)
  | (intro r hr; simp at hr; done)
  | (intro r hr; exact pre_data r (List.mem_of_mem_take hr)))

/-- The annotation's lists are data records. -/
macro "data_tac" : tactic => `(tactic| (
    try simp only [List.forall_mem_append, List.forall_mem_cons, List.forall_mem_nil, and_true]
    repeat (any_goals (first | data_leaf | refine ⟨?_, ?_⟩))))

set_option maxHeartbeats 4000000 in
/-- **A thread's run, stopped anywhere, is phased** (`PhasedUpTo`): data records and its barriers, the first at line
18, the loop's at 30, or a failed meeting there last. -/
theorem phased_of {s : TState Reg} {rs : List (StepOut Loc)} (hA : A env c t B s rs) : PhasedUpTo env c site rs := by
  walk_lines
  all_goals first
    | exact .inl ⟨0, .nil⟩
    | (refine .inl ⟨0, Phased.of_data ?_⟩; data_tac; done)
    | (refine .inl ⟨0, ?_⟩; apply Phased.of_data; apply round0_data hg; assumption)
    | (apply bad0 hg; assumption)
    | (apply up_bar0 hg; assumption; data_tac; done)
    | (apply up0 hg; assumption)
    | (apply up_ds hg; assumption; data_tac; done)
    | (apply up_bar hg; assumption; data_tac; done)
    | (apply bad30 hg; assumption)
    | (apply up_fin hg <;> assumption)

/-- **A complete run makes `1 + log₂ B` barriers**: the exited line's records are phased, its iterations the strides
`B/2, …, 1`. -/
theorem phased_exit (hB0 : 0 < B) {s : TState Reg} {rs : List (StepOut Loc)} (hA : A env c t B s rs) (h43 : s.pc = 43) :
    Phased env c site (1 + Nat.log2 B) rs := by
  obtain ⟨-, hA⟩ := hA
  rw [h43] at hA
  obtain ⟨-, q1, W, xs, P, hW, hits, hσ, hP, rfl⟩ := hA
  have hL : xs.length = Nat.log2 B := by
    have hB' : B ≠ 0 := by omega
    have h1 : B < 2 ^ (xs.length + 1) := by
      simp only [σ, Nat.shiftRight_eq_div_pow] at hσ
      exact (Nat.div_eq_zero_iff_lt (by positivity)).1 hσ
    have h2 : 2 ^ xs.length ≤ B := by
      rcases hxs : xs.length with _ | j
      · simp; omega
      · obtain ⟨it, hit⟩ : ∃ it, xs[j]? = some it := ⟨_, List.getElem?_eq_getElem (by omega)⟩
        have := (hits j it hit).1
        simp only [σ, Nat.shiftRight_eq_div_pow] at this
        by_contra h
        exact this (Nat.div_eq_of_lt (by omega))
    have := (Nat.le_log2 hB').2 h2
    have := (Nat.log2_lt hB').2 h1
    omega
  rw [← hL]
  simpa using loop_ds (ds := P ++ [ex]) hg hW (by simp only [List.forall_mem_append]; exact ⟨fin_data hg hP, by simp⟩)

omit hg in
/-- The iterations done are at most `log₂ B`: the last's stride `B >>> (j + 1)` is not 0. -/
theorem its_le (hB0 : 0 < B) {xs : List It} (hits : Its t B xs) : xs.length ≤ Nat.log2 B := by
  rcases hxs : xs.length with _ | j
  · exact Nat.zero_le _
  · obtain ⟨it, hit⟩ : ∃ it, xs[j]? = some it := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have := (hits j it hit).1
    simp only [σ, Nat.shiftRight_eq_div_pow] at this
    exact (Nat.le_log2 (by omega)).2 (by by_contra h; exact this (Nat.div_eq_of_lt (by omega)))

set_option maxHeartbeats 4000000 in
/-- **A run stopped anywhere makes at most `1 + log₂ B` barriers**: the first at line 18, then one for each iteration
(`its_le`). -/
theorem bars_le (hbar : ∀ m k ins u0 w0 u w, (barRec env m k ins u0 w0 u w).isBar = true) (hB0 : 0 < B)
    {s : TState Reg} {rs : List (StepOut Loc)} (hA : A env c t B s rs) : (rs.filter StepOut.isBar).length ≤ 1 + Nat.log2 B := by
  have hb : ∀ m ins u0 w0 u w, (barRec env m (site m) ins u0 w0 u w).isBar = true := fun m => hbar m (site m)
  have k1 : ∀ {m rs}, Phased env c site m rs → m ≤ 1 + Nat.log2 B → (rs.filter StepOut.isBar).length ≤ 1 + Nat.log2 B :=
    fun h hm => ((h.recs hb).1).trans_le hm
  have k0 : ∀ {m rs}, Phased env c site m (rs ++ []) → m ≤ 1 + Nat.log2 B →
      (rs.filter StepOut.isBar).length ≤ 1 + Nat.log2 B := fun h hm => by simpa using k1 h hm
  have k2 : ∀ {m rs0} {r : StepOut Loc}, Phased env c site m rs0 → r.isBar = false → m ≤ 1 + Nat.log2 B →
      ((rs0 ++ [r]).filter StepOut.isBar).length ≤ 1 + Nat.log2 B := fun h hr hm => by
    simpa [List.filter_append, hr, (h.recs hb).1] using hm
  walk_lines
  all_goals first
    | exact k1 .nil (Nat.zero_le _)
    | (refine k1 (Phased.of_data ?_) (Nat.zero_le _); data_tac; done)
    | (exact k2 (Phased.of_data (round0_data hg ‹_›)) rfl (Nat.zero_le _))
    | (refine k1 (bar0_phased hg ‹_› ?_) (by omega); data_tac; done)
    | (exact k0 (loop_ds hg ‹_› (by simp)) (by have := its_le hB0 ‹_›; omega))
    | (refine k1 (loop_ds hg ‹_› ?_) (by have := its_le hB0 ‹_›; omega); data_tac; done)
    | (exact k2 (loop_ds hg ‹_› part_data) rfl (by have := its_le hB0 ‹_›; omega))
    | (refine k1 (loop_bar hg ‹_› ?_) (by have := its_le hB0 ‹_›; simp at this; omega); data_tac; done)
    | (rw [List.append_assoc]; refine k1 (loop_ds hg ‹_› ?_) (by have := its_le hB0 ‹_›; omega); data_tac; done)

end Phase

/-! ## The array's accesses by round -/

/-- An event's write flag. -/
def wr : Ev Loc → Bool
  | .acc ⟨_, a⟩ => a.writes
  | _ => false

/-- **What thread `t` may access of its CTA's array in round `m`** (slot `u`; `w`, a write): in round 0 it writes
its slot; in round `j + 1` (iteration `j`), below the stride, it reads its slot and the slot a stride above and writes
its own; in the last round (stride 0) thread 0 reads slot 0. -/
def SlotAcc (t B m u : Nat) (w : Bool) : Prop :=
  (m = 0 ∧ u = t ∧ w = true) ∨ (0 < m ∧ t < σ B (m - 1) ∧ (u = t ∨ (u = t + σ B (m - 1) ∧ w = false))) ∨
    (0 < m ∧ σ B (m - 1) = 0 ∧ t = 0 ∧ u = 0 ∧ w = false)

/-- **Two threads' accesses of one slot in one round, one a write, are one thread's.** -/
theorem SlotAcc.eq {t t' B m u : Nat} {w w' : Bool} (h : SlotAcc t B m u w) (h' : SlotAcc t' B m u w')
    (hw : w = true ∨ w' = true) : t = t' := by
  unfold SlotAcc at h h'
  cases w <;> cases w' <;> simp at h h' hw <;> omega

/-- An event's accesses of a CTA's shared bytes are loads and stores of the array `s`, `SlotAcc`'s in round `m`. -/
def SlotEv (t B m : Nat) (x : Ev Loc) : Prop :=
  ∀ nm c b, Loc.byte nm (some (c, none)) b ∈ x.fp → nm = "s" ∧ (∃ fp a, x = .acc ⟨fp, a⟩ ∧ ∀ v, a ≠ .nc v) ∧ SlotAcc t B m (b / 4) (wr x)

/-- **A thread's data events' accesses of its CTA's array**, by their records' rounds. -/
def Slots (c t B : Nat) (rs : List (StepOut Loc)) : Prop :=
  ∀ i r x, rs[i]? = some r → r.own = [[x]] → x.Data c → SlotEv t B (rnd rs i) x

/-- Records whose data events access the array as round `m` lets. -/
def SlotRecs (c t B m : Nat) (ds : List (StepOut Loc)) : Prop := ∀ r ∈ ds, ∀ x, r.own = [[x]] → x.Data c → SlotEv t B m x

section Slots

variable {env : Env Reg Loc} {c t B : Nat}

theorem Slots.app {rs ds : List (StepOut Loc)} (h : Slots c t B rs) (hb : ∀ r ∈ ds, r.isBar = false)
    (hds : SlotRecs c t B (rs.filter StepOut.isBar).length ds) : Slots c t B (rs ++ ds) := by
  intro i r x hi hr hx
  by_cases hlt : i < rs.length
  · rw [List.getElem?_append_left hlt] at hi
    have : rnd (rs ++ ds) i = rnd rs i := by simp [rnd, List.take_append_of_le_length hlt.le]
    rw [this]; exact h i r x hi hr hx
  · have hle : rs.length ≤ i := by omega
    rw [List.getElem?_append_right hle] at hi
    have hnil : List.filter StepOut.isBar (List.take (i - rs.length) ds) = [] :=
      List.filter_eq_nil_iff.2 fun r hr => by simp [hb r (List.mem_of_mem_take hr)]
    have : rnd (rs ++ ds) i = (rs.filter StepOut.isBar).length := by
      simp only [rnd, List.take_append, List.filter_append, List.length_append, List.take_of_length_le hle,
        hnil, List.length_nil, Nat.add_zero]
    rw [this]; exact hds r (List.mem_of_getElem? hi) x hr hx

theorem Slots.snoc {rs : List (StepOut Loc)} {r : StepOut Loc} (h : Slots c t B rs)
    (hr : ∀ x, r.own = [[x]] → x.Data c → SlotEv t B (rs.filter StepOut.isBar).length x) : Slots c t B (rs ++ [r]) := by
  intro i r' x hi hr' hx
  by_cases hlt : i < rs.length
  · rw [List.getElem?_append_left hlt] at hi
    have : rnd (rs ++ [r]) i = rnd rs i := by simp [rnd, List.take_append_of_le_length hlt.le]
    rw [this]; exact h i r' x hi hr' hx
  · have hle : rs.length ≤ i := by omega
    rw [List.getElem?_append_right hle] at hi
    obtain ⟨hi0, rfl⟩ : i - rs.length = 0 ∧ r = r' := by
      rcases h' : i - rs.length with _ | k <;> simp_all
    have : i = rs.length := by omega
    subst this
    have : rnd (rs ++ [r]) rs.length = (rs.filter StepOut.isBar).length := by
      simp [rnd, List.take_append_of_le_length (Nat.le_refl _)]
    rw [this]; exact hr x hr' hx

theorem Slots.of {ds : List (StepOut Loc)} (hds : ∀ r ∈ ds, r.Data c) (h : SlotRecs c t B 0 ds) : Slots c t B ds := by
  have := Slots.app (c := c) (t := t) (B := B) (rs := []) (ds := ds) (fun _ _ _ h => by simp at h)
    (fun r hr => (hds r hr).isBar) (by simpa using h)
  simpa using this

@[simp] theorem own_barRec {m k : Nat} {ins : Offers} {u0 w0 u w : Val} {x : Ev Loc} :
    (barRec env m k ins u0 w0 u w).own = [[x]] ↔ False := by simp [barRec]

@[simp] theorem isBar_e : e.isBar = false := by simp [e, StepOut.isBar]

@[simp] theorem own_badRec {m k : Nat} {ins : Offers} {x : Ev Loc} :
    (badRec env m k ins).own = [[x]] → x.Data c → False := by
  intro h hx; simp only [badRec, List.cons.injEq, and_true] at h; subst h; exact hx

theorem sr_slot {m u : Nat} {a : Op Empty .thread} (h : SlotAcc t B m u a.writes) (hnc : ∀ v, a ≠ .nc v) : SlotEv t B m (.acc ⟨(slot c u), a⟩) := by
  intro nm c' b hb
  simp only [Ev.fp, slot, List.mem_map, List.mem_range, Loc.byte.injEq] at hb
  obtain ⟨j, hj, rfl, -, rfl⟩ := hb
  rw [show (4 * u + j) / 4 = u by omega]; exact ⟨rfl, ⟨_, _, rfl, hnc⟩, h⟩

theorem sr_none {m : Nat} {x : Ev Loc} (h : ∀ l ∈ x.fp, l.ByteAt none) : SlotEv t B m x := by
  intro nm c' b hb
  have hu := h _ hb
  simp [Loc.ByteAt] at hu

@[simp] theorem sr_nil {m : Nat} : SlotRecs c t B m [] := by simp [SlotRecs]
theorem sr_app {m : Nat} {as bs : List (StepOut Loc)} (ha : SlotRecs c t B m as) (hb : SlotRecs c t B m bs) :
    SlotRecs c t B m (as ++ bs) := fun r hr => (List.mem_append.1 hr).elim (ha r) (hb r)
theorem sr_cons {m : Nat} {r : StepOut Loc} {bs : List (StepOut Loc)} (ha : ∀ x, r.own = [[x]] → x.Data c → SlotEv t B m x)
    (hb : SlotRecs c t B m bs) : SlotRecs c t B m (r :: bs) := by
  intro r' hr'; rcases List.mem_cons.1 hr' with rfl | h
  · exact ha
  · exact hb r' h
theorem sr_take {m k : Nat} {bs : List (StepOut Loc)} (h : SlotRecs c t B m bs) : SlotRecs c t B m (bs.take k) :=
  fun r hr => h r (List.mem_of_mem_take hr)
theorem sr_e {m : Nat} : ∀ x, e.own = [[x]] → x.Data c → SlotEv t B m x := by simp [e]
theorem sr_ex {m : Nat} : ∀ x, ex.own = [[x]] → x.Data c → SlotEv t B m x := by
  intro x h _; simp only [ex, List.cons.injEq, and_true] at h; subst h; intro _ _ _ hb; simp [Ev.fp] at hb
theorem sr_ldp {m : Nat} {ls : List Loc} {v : Val} (h : ∀ l ∈ ls, l.ByteAt none) :
    ∀ x, (ld ls v).own = [[x]] → x.Data c → SlotEv t B m x := by
  intro x hx _; simp only [ld, List.cons.injEq, and_true] at hx; subst hx; exact sr_none h
theorem sr_stp {m : Nat} {ls : List Loc} {n : Nat} (h : ∀ l ∈ ls, l.ByteAt none) :
    ∀ x, (st ls n).own = [[x]] → x.Data c → SlotEv t B m x := by
  intro x hx _; simp only [st, List.cons.injEq, and_true] at hx; subst hx; exact sr_none h
theorem sr_ncp {m : Nat} {ls : List Loc} {v : Val} (h : ∀ l ∈ ls, l.ByteAt none) :
    ∀ x, (nc ls v).own = [[x]] → x.Data c → SlotEv t B m x := by
  intro x hx _; simp only [nc, List.cons.injEq, and_true] at hx; subst hx; exact sr_none h
theorem sr_lds {m u : Nat} {v : Val} (h : SlotAcc t B m u false) :
    ∀ x, (ld (slot c u) v).own = [[x]] → x.Data c → SlotEv t B m x := by
  intro x hx _; simp only [ld, List.cons.injEq, and_true] at hx; subst hx; exact sr_slot h (by simp)
theorem sr_sts {m u n : Nat} (h : SlotAcc t B m u true) :
    ∀ x, (st (slot c u) n).own = [[x]] → x.Data c → SlotEv t B m x := by
  intro x hx _; simp only [st, List.cons.injEq, and_true] at hx; subst hx; exact sr_slot h (by simp)

theorem p_none {ls : List Loc} (h : ls = p0 ∨ ls = p1 ∨ ls = p2) : ∀ l ∈ ls, l.ByteAt none := by
  rcases h with rfl | rfl | rfl <;> intro l hl <;> simp only [p0, p1, p2, List.mem_map] at hl <;>
    obtain ⟨j, -, rfl⟩ := hl <;> rfl

theorem pre_slots {m : Nat} {w0 w1 w2 : Val} : SlotRecs c t B m (pre w0 w1 w2) := by
  simp only [pre]
  refine sr_cons (sr_ldp (p_none (.inl rfl))) (sr_cons (sr_ldp (p_none (.inr (.inl rfl))))
    (sr_cons (sr_ldp (p_none (.inr (.inr rfl)))) ?_))
  repeat (first | exact sr_nil | refine sr_cons sr_e ?_)

theorem acc0 : SlotAcc t B 0 t true := .inl ⟨rfl, rfl, rfl⟩
theorem acc_iter {j : Nat} {w : Bool} (h : t < σ B j) : SlotAcc t B (j + 1) t w :=
  .inr (.inl ⟨Nat.succ_pos j, h, .inl rfl⟩)
theorem acc_up {j : Nat} (h : t < σ B j) : SlotAcc t B (j + 1) (t + σ B j) false :=
  .inr (.inl ⟨Nat.succ_pos j, h, .inr ⟨rfl, rfl⟩⟩)
theorem acc_last {j : Nat} (h : σ B j = 0) : SlotAcc 0 B (j + 1) 0 false := .inr (.inr ⟨Nat.succ_pos j, h, rfl, rfl, rfl⟩)

/-- Iteration `j`'s part is round `j + 1`'s. -/
theorem part_slots {j : Nat} {a b : Val} {f : Nat} : SlotRecs c t B (j + 1) (part c t B j a b f) := by
  unfold part
  split_ifs with h
  · simp only [List.cons_append, List.nil_append]
    exact sr_cons sr_e (sr_cons sr_e (sr_cons sr_e (sr_cons sr_e (sr_cons (sr_lds (acc_iter h))
      (sr_cons (sr_lds (acc_up h)) (sr_cons sr_e (sr_cons (sr_sts (acc_iter h)) sr_nil)))))))
  · simp only [List.append_nil]
    exact sr_cons sr_e (sr_cons sr_e sr_nil)

theorem part_bars {j : Nat} {a b : Val} {f : Nat} : (part c t B j a b f).filter StepOut.isBar = [] :=
  List.filter_eq_nil_iff.2 fun r hr => by simp [(part_data r hr).isBar]

variable (hbar : ∀ m k ins u0 w0 u w, (barRec env m k ins u0 w0 u w).isBar = true)
include hbar

theorem bars_barRec {m k : Nat} {ins : Offers} {u0 w0 u w : Val} :
    ([barRec env m k ins u0 w0 u w].filter StepOut.isBar).length = 1 := by simp [hbar]

theorem loop_bars : ∀ (xs : List It) (j : Nat), ((loopR env c t B j xs).filter StepOut.isBar).length = xs.length
  | [], _ => by simp [loopR]
  | it :: xs, j => by
    simp only [loopR, It.recs, List.filter_append, List.length_append, part_bars, loop_bars xs (j + 1),
      List.nil_append, List.filter_cons, hbar]
    simp [e, StepOut.isBar]; omega

theorem loop_slots : ∀ (xs : List It) (j : Nat) (rs : List (StepOut Loc)), Slots c t B rs →
    (rs.filter StepOut.isBar).length = j + 1 → Slots c t B (rs ++ loopR env c t B j xs)
  | [], j, rs, h, _ => by simpa [loopR] using h
  | it :: xs, j, rs, h, hr => by
    have hpb : ∀ r ∈ part c t B j it.a it.b it.f, r.isBar = false := fun r hr => (part_data r hr).isBar
    have h1 := Slots.app h hpb (by rw [hr]; exact part_slots)
    have h2 := Slots.snoc (r := barRec env (j + 1) 30 it.ins it.u0 it.w0 it.u it.w) h1 (by simp)
    have h3 := Slots.app (ds := [e, e, e]) h2 (by simp) (sr_cons sr_e (sr_cons sr_e (sr_cons sr_e sr_nil)))
    have h4 := loop_slots xs (j + 1) _ h3 (by
      simp only [List.filter_append, List.length_append, hr, part_bars, bars_barRec hbar]; simp [e, StepOut.isBar])
    simpa [loopR, It.recs] using h4


variable (hg : ∀ al k n ls, env.bytes (.sp .global) al k n = some ls → ∀ l ∈ ls, l.ByteAt none)
include hg

theorem first_slots {m q n v : Nat} {I : List (StepOut Loc)} (hF : First env c B t q n I v) : SlotRecs c t B m I := by
  rcases hF with ⟨-, rfl, -⟩ | ⟨-, ls, x, hls, -, rfl⟩
  · exact sr_nil
  · exact sr_cons sr_e (sr_cons sr_e (sr_cons sr_e (sr_cons (sr_ncp (hg _ _ _ _ hls)) sr_nil)))

theorem round0_slots {q1 : Nat} {R : List (StepOut Loc)} (hR : Round0 env c t B q1 R) : SlotRecs c t B 0 R := by
  obtain ⟨w0, w1, w2, q0, n, I, v, -, -, -, hF, rfl⟩ := hR
  exact sr_app (sr_app pre_slots (first_slots hbar hg hF))
    (sr_cons sr_e (sr_cons sr_e (sr_cons sr_e (sr_cons (sr_sts acc0) sr_nil))))

theorem round0_bars {q1 : Nat} {R : List (StepOut Loc)} (hR : Round0 env c t B q1 R) : R.filter StepOut.isBar = [] :=
  List.filter_eq_nil_iff.2 fun r hr => by simp [(round0_data hg hR r hr).isBar]

theorem start_slots {q1 : Nat} {W : List (StepOut Loc)} (hW : Start env c t B q1 W) :
    Slots c t B W ∧ (W.filter StepOut.isBar).length = 1 := by
  obtain ⟨R, ins, u0, w0, u, w, hR, rfl⟩ := hW
  have hd := round0_data hg hR
  have h0 := Slots.of hd (round0_slots hbar hg hR)
  have h1 := Slots.snoc (r := barRec env 0 18 ins u0 w0 u w) h0 (by simp)
  have h2 := Slots.app (ds := [e, e, e]) h1 (by simp) (sr_cons sr_e (sr_cons sr_e (sr_cons sr_e sr_nil)))
  refine ⟨by simpa using h2, ?_⟩
  rw [List.filter_append, round0_bars hbar hg hR]
  simp [hbar]

theorem sl_ds {q1 : Nat} {W ds : List (StepOut Loc)} {xs : List It} (hW : Start env c t B q1 W)
    (hd : ∀ r ∈ ds, r.Data c) (hds : SlotRecs c t B (xs.length + 1) ds) :
    Slots c t B (W ++ loopR env c t B 0 xs ++ ds) := by
  obtain ⟨h1, h2⟩ := start_slots hbar hg hW
  refine Slots.app (loop_slots hbar xs 0 W h1 h2) (fun r hr => (hd r hr).isBar) ?_
  rw [List.filter_append, List.length_append, h2, loop_bars hbar, Nat.add_comm]; exact hds

theorem sl_bar {q1 : Nat} {W ds : List (StepOut Loc)} {xs : List It} {a b : Val} {f : Nat} {ins : Offers}
    {u0 w0 u w : Val} (hW : Start env c t B q1 W) (hds : ∀ r ∈ ds, r = e) :
    Slots c t B
      (W ++ loopR env c t B 0 xs ++ part c t B xs.length a b f ++ barRec env (xs.length + 1) 30 ins u0 w0 u w :: ds) := by
  have h1 := sl_ds hbar hg (ds := part c t B xs.length a b f) (xs := xs) hW part_data part_slots
  have h2 := Slots.snoc (r := barRec env (xs.length + 1) 30 ins u0 w0 u w) h1 (by simp)
  have h3 := Slots.app (ds := ds) h2 (fun r hr => by rw [hds r hr]; simp) (fun r hr => by rw [hds r hr]; exact sr_e)
  simpa using h3

theorem sl_bad30 {q1 : Nat} {W : List (StepOut Loc)} {xs : List It} {a b : Val} {f : Nat} {ins : Offers}
    (hW : Start env c t B q1 W) :
    Slots c t B (W ++ loopR env c t B 0 xs ++ part c t B xs.length a b f ++ [badRec env (xs.length + 1) 30 ins]) :=
  Slots.snoc (sl_ds hbar hg (xs := xs) hW part_data part_slots) fun _ h hx => (own_badRec h hx).elim

theorem sl_bar0 {q1 : Nat} {R ds : List (StepOut Loc)} {ins : Offers} {u0 w0 u w : Val} (hR : Round0 env c t B q1 R)
    (hds : ∀ r ∈ ds, r = e) : Slots c t B (R ++ barRec env 0 18 ins u0 w0 u w :: ds) := by
  have h0 := Slots.of (round0_data hg hR) (round0_slots hbar hg hR)
  have h1 := Slots.snoc (r := barRec env 0 18 ins u0 w0 u w) h0 (by simp)
  have h3 := Slots.app (ds := ds) h1 (fun r hr => by rw [hds r hr]; simp) (fun r hr => by rw [hds r hr]; exact sr_e)
  simpa using h3

theorem sl_bad0 {q1 : Nat} {R : List (StepOut Loc)} {ins : Offers} (hR : Round0 env c t B q1 R) :
    Slots c t B (R ++ [badRec env 0 18 ins]) :=
  Slots.snoc (Slots.of (round0_data hg hR) (round0_slots hbar hg hR)) fun _ h hx => (own_badRec h hx).elim

theorem fin_slots {q1 : Nat} {P : List (StepOut Loc)} {j : Nat} (hP : Fin0 env c t q1 P) (hσ : σ B j = 0) :
    SlotRecs c t B (j + 1) P := by
  rcases hP with ⟨-, rfl⟩ | ⟨rfl, v, nv, ls, -, hls, rfl⟩
  · exact sr_cons sr_e (sr_cons sr_e sr_nil)
  · exact sr_cons sr_e (sr_cons sr_e (sr_cons (sr_lds (acc_last hσ)) (sr_cons sr_e (sr_cons sr_e (sr_cons sr_e
      (sr_cons (sr_stp (hg _ _ _ _ hls)) sr_nil))))))

theorem sl_fin {q1 : Nat} {W P : List (StepOut Loc)} {xs : List It} (hW : Start env c t B q1 W) (hP : Fin0 env c t q1 P)
    (hσ : σ B xs.length = 0) : Slots c t B (W ++ loopR env c t B 0 xs ++ P ++ [ex]) := by
  have := sl_ds hbar hg (ds := P ++ [ex]) (xs := xs) hW
    (by simp only [List.forall_mem_append]; exact ⟨fin_data hg hP, by simp [data_ex]⟩)
    (sr_app (fin_slots hbar hg hP hσ) (sr_cons sr_ex sr_nil))
  simpa using this

theorem sl_up0 {q1 : Nat} {W : List (StepOut Loc)} {xs : List It} (hW : Start env c t B q1 W) :
    Slots c t B (W ++ loopR env c t B 0 xs) := by
  simpa using sl_ds hbar hg (ds := []) (xs := xs) hW (by simp) sr_nil

/-- The annotation's lists, round by round (`SlotRecs`). -/
macro "slot_tac" : tactic => `(tactic| (
    repeat (any_goals (first
      | exact sr_nil | exact pre_slots | exact sr_take pre_slots | exact part_slots
      | (apply first_slots <;> assumption) | (apply round0_slots <;> assumption)
      | (apply fin_slots <;> assumption)
      | exact sr_e | exact sr_ex | exact sr_ldp (p_none (by simp))
      | exact sr_lds (acc_iter ‹_›) | exact sr_lds (acc_up ‹_›) | exact sr_sts (acc_iter ‹_›)
      | exact sr_lds (acc_last ‹_›) | exact sr_sts acc0
      | refine sr_cons ?_ ?_ | refine sr_app ?_ ?_))))

set_option maxHeartbeats 4000000 in
/-- **Each thread's accesses of its CTA's array, by round** (`SlotAcc`), in every run stopped anywhere. -/
theorem slots_of {s : TState Reg} {rs : List (StepOut Loc)} (hA : A env c t B s rs) : Slots c t B rs := by
  walk_lines
  all_goals first
    | (refine Slots.of ?_ ?_ <;> first | (data_tac; done) | (slot_tac; done))
    | (apply sl_bad0 hbar hg; assumption)
    | (apply sl_bar0 hbar hg; assumption; simp [e])
    | (apply sl_bad30 hbar hg; assumption)
    | (apply sl_bar hbar hg; assumption; simp [e])
    | (apply sl_fin hbar hg <;> assumption)
    | (apply sl_up0 hbar hg; assumption)
    | (apply sl_ds hbar hg; assumption; all_goals first | (data_tac; done) | (slot_tac; done))

/-- A run's barrier of round 0 comes right after its store to its slot. -/
def StoreFirst (c t : Nat) (rs : List (StepOut Loc)) : Prop :=
  ∀ i0 r, rs[i0]? = some r → r.isBar = true → rnd rs i0 = 0 → ∃ v, 0 < i0 ∧ rs[i0 - 1]? = some (st (slot c t) v)

omit hbar hg in
theorem sf_free {rs : List (StepOut Loc)} (hd : ∀ r ∈ rs, r.isBar = false) : StoreFirst c t rs :=
  fun _ r hr hb _ => absurd hb (by simp [hd r (List.mem_of_getElem? hr)])

theorem sf_bar {q1 : Nat} {R : List (StepOut Loc)} {b : StepOut Loc} (hR : Round0 env c t B q1 R) (hb : b.isBar = true)
    (rest : List (StepOut Loc)) : StoreFirst c t (R ++ b :: rest) := by
  intro i0 r hr hrb h0
  have hRb := round0_bars hbar hg hR
  have hRd := round0_data hg hR
  rcases Nat.lt_trichotomy i0 R.length with hl | rfl | hl
  · rw [List.getElem?_append_left hl] at hr
    simp [(hRd r (List.mem_of_getElem? hr)).isBar] at hrb
  · obtain ⟨w0, w1, w2, q0, n, I, v, -, -, -, -, rfl⟩ := hR
    refine ⟨v, by simp, ?_⟩
    rw [List.getElem?_append_left (by simp)]
    simp
  · exfalso
    have : 1 ≤ rnd (R ++ b :: rest) i0 := by
      obtain ⟨k, hk⟩ : ∃ k, i0 - R.length = k + 1 := ⟨i0 - R.length - 1, by omega⟩
      simp only [rnd, List.take_append, hk, List.take_succ_cons, List.filter_append, List.filter_cons, hb,
        List.length_append]
      simp
      omega
    omega

omit hbar in
theorem sf_bad0 {q1 : Nat} {R : List (StepOut Loc)} {ins : Offers} (hR : Round0 env c t B q1 R) :
    StoreFirst c t (R ++ [badRec env 0 18 ins]) := by
  refine sf_free fun r hr => ?_
  rcases List.mem_append.1 hr with h | h
  · exact (round0_data hg hR r h).isBar
  · simp at h; subst h; exact Phased.badRec_isBar _ _ _ _

theorem sf_start {q1 : Nat} {W : List (StepOut Loc)} (hW : Start env c t B q1 W) (X : List (StepOut Loc)) :
    StoreFirst c t (W ++ X) := by
  obtain ⟨R, ins, u0, w0, u, w, hR, rfl⟩ := hW
  simpa using sf_bar hbar hg hR (hbar 0 18 ins u0 w0 u w) ([e, e, e] ++ X)

set_option maxHeartbeats 4000000 in
/-- **Each run's first barrier follows its store to its slot**, in every run stopped anywhere. -/
theorem store_first {s : TState Reg} {rs : List (StepOut Loc)} (hA : A env c t B s rs) : StoreFirst c t rs := by
  walk_lines
  all_goals first
    | (apply sf_free; intro r hr; apply StepOut.Data.isBar (c := c); revert r hr; data_tac; done)
    | (apply sf_bad0 hg; assumption)
    | (apply sf_bar hbar hg; assumption; exact hbar _ _ _ _ _ _ _)
    | (simp only [List.append_assoc]; apply sf_start hbar hg; assumption)
    | (apply sf_start hbar hg; assumption)

end Slots

/-! ## No race on the array -/

section Race

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {G B D : Nat} {args : List Nat} {allocs : List Alloc}
  (hℓ : (KLaunch.line G B D args allocs).Admits d) (hdyn : 4 * B ≤ D)
  {runs : Th G B D args allocs → List (StepOut Loc)}
  (hrun : ∀ th, ∃ s, Run ((KLaunch.line G B D args allocs).env d th.1 th.2)
    ((KLaunch.line G B D args allocs).env d th.1 th.2).start (runs th) s)
include hd hℓ hdyn hrun

/-- Each run is phased, its barriers at lines 18 and 30. -/
theorem runs_phased (th : Th G B D args allocs) :
    PhasedUpTo ((KLaunch.line G B D args allocs).env d th.1 th.2) th.1 site (runs th) := by
  obtain ⟨s, g⟩ := hrun th
  exact phased_of (fun _ _ _ _ h => KLaunch.bytes_plain _ _ _ _ _ _ _ h) ((th_annot hd (KLaunch.line_shape hℓ).2.2.2 hdyn th).run g)

/-- Each run's accesses of its CTA's array, by round. -/
theorem runs_slots (th : Th G B D args allocs) : Slots th.1 th.2 B (runs th) := by
  obtain ⟨s, g⟩ := hrun th
  exact slots_of (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ h => KLaunch.bytes_plain _ _ _ _ _ _ _ h)
    ((th_annot hd (KLaunch.line_shape hℓ).2.2.2 hdyn th).run g)

variable {E : Type} {X : Exec (ids (Th G B D args allocs) Nat Nat Loc) E}
  (hx : ((KLaunch.line G B D args allocs).prog d).Executes runs X)
include hx

/-- A thread's data event is its record's one event. -/
theorem rec_of_ev {a : E} {t : Th G B D args allocs} {i : Nat} {x : Ev Loc} (ha : X.ev a = .own t (t, i) 0 x)
    (hxd : x.Data t.1) : ∃ rr, (runs t)[i]? = some rr ∧ rr.own = [[x]] := by
  have hx' := hx
  obtain ⟨name, -, -, hn, -⟩ := hx'
  have hph := runs_phased hd hℓ hdyn hrun
  obtain ⟨i', j, rr, hti, hnm, hrr, -⟩ := Phased.own_shape hn hph ha
  obtain rfl : i = i' := (Prod.mk.inj hti).2
  have hown : ownAt runs t i 0 j = some x := by
    have := hn a; rw [hnm, ha] at this; simpa [Prog.evAt, Event.mapE] using this
  simp only [ownAt, hrr, Option.bind_some] at hown
  have hnd : ∀ y, ¬(rr.Data t.1) → (rr.own[0]?).bind (·[j]?) = some y → ¬y.Data t.1 := by
    intro y hnd hy hyd
    rcases hph t with ⟨M, hP⟩ | ⟨m, rs0, ins, hP, hrs⟩
    · rcases (Phased.recs (fun _ _ _ _ _ _ => Phased.launch_bar _ _ _ _ _ _ _ _ _) hP).2 i rr hrr with h | ⟨ins, u0, w0, u, w, rfl⟩
      · exact hnd h
      · simp only [barRec, List.getElem?_cons_zero, Option.bind_some] at hy
        rcases j with _ | _ | j <;> simp at hy <;> subst hy <;> simp [Ev.Data] at hyd
    · rw [hrs] at hrr
      rcases Nat.lt_or_ge i rs0.length with hl | hl
      · rw [List.getElem?_append_left hl] at hrr
        rcases (Phased.recs (fun _ _ _ _ _ _ => Phased.launch_bar _ _ _ _ _ _ _ _ _) hP).2 i rr hrr with h | ⟨ins, u0, w0, u, w, rfl⟩
        · exact hnd h
        · simp only [barRec, List.getElem?_cons_zero, Option.bind_some] at hy
          rcases j with _ | _ | j <;> simp at hy <;> subst hy <;> simp [Ev.Data] at hyd
      · rw [List.getElem?_append_right hl] at hrr
        rcases hk : i - rs0.length with _ | k <;> rw [hk] at hrr <;> simp at hrr
        subst hrr
        simp only [badRec, List.getElem?_cons_zero, Option.bind_some] at hy
        rcases j with _ | j <;> simp at hy
        subst hy; simp [Ev.Data] at hyd
  by_cases hrd : rr.Data t.1
  · rcases hrd with ⟨-, h0 | ⟨x', hx', -⟩⟩
    · simp [h0] at hown
    · rw [hx'] at hown
      rcases j with _ | j <;> simp at hown
      exact ⟨rr, hrr, by rw [hx', hown]⟩
  · exact absurd hxd (hnd x hrd hown)

/-- **Two threads' accesses of one byte of an array, one a write, are of one CTA and two rounds** (`SlotAcc.eq`). -/
theorem shared_rule {a b : E} {t t' : Th G B D args allocs} {i i' : Nat} {x y : Ev Loc}
    (ha : X.ev a = .own t (t, i) 0 x) (hb : X.ev b = .own t' (t', i') 0 y) (htt : t ≠ t') (hxd : x.Data t.1)
    (hyd : y.Data t'.1) {nm : String} {c bb : Nat} (hla : X.In a (.byte nm (some (c, none)) bb))
    (hlb : X.In b (.byte nm (some (c, none)) bb)) (hw : X.Writes a ∨ X.Writes b) :
    (t.1 : Nat) = t'.1 ∧ rnd (runs t) i ≠ rnd (runs t') i' := by
  simp only [Exec.In, Exec.fp, ha, hb] at hla hlb
  have hc : ∀ {u : Th G B D args allocs} {z : Ev Loc}, z.Data u.1 → Loc.byte nm (some (c, none)) bb ∈ z.fp → c = u.1 := by
    intro u z hz hl
    rcases hz.fp hl with h | ⟨_, _, h⟩
    · simp [Loc.ByteAt] at h
    · cases h; rfl
  have h1 := hc hxd hla
  have h2 := hc hyd hlb
  refine ⟨h1 ▸ h2, fun hr => htt ?_⟩
  obtain ⟨rr, hrr, hro⟩ := rec_of_ev hd hℓ hdyn hrun hx ha hxd
  obtain ⟨rr', hrr', hro'⟩ := rec_of_ev hd hℓ hdyn hrun hx hb hyd
  have sa := runs_slots hd hℓ hdyn hrun t i rr x hrr hro hxd nm c bb hla
  have sb := runs_slots hd hℓ hdyn hrun t' i' rr' y hrr' hro' hyd nm c bb hlb
  rw [hr] at sa
  have hwo : ∀ {e : E} {u : Th G B D args allocs} {r : Th G B D args allocs × Nat} {z : Ev Loc},
      X.ev e = .own u r 0 z → (X.Writes e ↔ wr z = true) := fun {e u r z} h => by
    cases z <;> simp [Exec.Writes, Exec.acc?, h, wr]
  have hwr : wr x = true ∨ wr y = true := by
    simpa only [hwo ha, hwo hb] using hw
  have h22 := SlotAcc.eq sa.2.2 sb.2.2 hwr
  exact Prod.ext (Fin.ext (h1 ▸ h2)) (Fin.ext h22)

/-- **A load of the array after a barrier reads a store**: the source of each of its bytes is no initial value (the
array's launch contents, leftover), since the slot's owner stored it in round 0, caused before (`Rounds.cause`,
`rf_not_init`). -/
theorem slot_src (hadm : X.Admitted) {y : E} {t' : Th G B D args allocs} {k : Nat} {x : Ev Loc}
    (hy : X.ev y = .own t' (t', k) 0 x) (hxd : x.Data t'.1) (hrd : X.Reads y) {nm : String} {c bb : Nat}
    (hl : X.In y (.byte nm (some (c, none)) bb)) {w : E} (hrf : X.rf w (.byte nm (some (c, none)) bb) y) : ¬X.IsInit w := by
  have hx' := hx
  obtain ⟨name, -, -, hn, -, hcta, -⟩ := hx'
  have hct : ∀ th : Th G B D args allocs, X.cta th = th.1 := fun th => by rw [hcta]; rfl
  have hph := runs_phased hd hℓ hdyn hrun
  have hR := rounds hx hph
  have hB := (KLaunch.line_shape hℓ).2.2.2
  obtain ⟨rr, hrr, hro⟩ := rec_of_ev hd hℓ hdyn hrun hx hy hxd
  have hl' : Loc.byte nm (some (c, none)) bb ∈ x.fp := by simpa [Exec.In, Exec.fp, hy] using hl
  obtain ⟨rfl, ⟨fp, a, rfl, hnc⟩, hsa⟩ := runs_slots hd hℓ hdyn hrun t' k rr _ hrr hro hxd nm c bb hl'
  have hc : c = t'.1 := by
    rcases hxd.1 _ hl' with h | ⟨_, _, h⟩
    · simp [Loc.ByteAt] at h
    · cases h; rfl
  subst hc
  -- a read: round past 0, its slot a thread's of the CTA
  have hwr : wr (.acc ⟨fp, a⟩) = false := by
    have h := hxd.2
    obtain ⟨s', v', rfl⟩ | ⟨s', n', rfl⟩ | ⟨v', rfl⟩ := h
    · rfl
    · simp [Exec.Reads, Exec.acc?, hy, Op.reads] at hrd
    · rfl
  rw [hwr] at hsa
  set m := rnd (runs t') k with hm
  set u := bb / 4 with hu
  obtain ⟨hm0, hut⟩ : 0 < m ∧ u < B := by
    have h2 := σ_le B (m - 1)
    have := (th_lt t').2
    rcases hsa with ⟨-, -, h⟩ | ⟨h0, h1, h | ⟨h, -⟩⟩ | ⟨h0, -, h1, h, -⟩
    · cases h
    all_goals exact ⟨h0, by omega⟩
  obtain ⟨tu, htu1, htu2⟩ : ∃ tu : Th G B D args allocs, (tu.1 : Nat) = t'.1 ∧ (tu.2 : Nat) = u :=
    ⟨(t'.1, ⟨u, by simpa [KLaunch.nthreads, KLaunch.line] using hut⟩), rfl, rfl⟩
  -- the thread waited at round 1, where every thread of the CTA arrived
  have hoff : ∀ {e : E} {th : Th G B D args allocs} {i : Nat} {z : Ev Loc}, X.ev e = .own th (th, i) 0 z →
      z.Data th.1 → X.OffWords (fun c => .bar c 0) e := fun {e th i z} he hz t'' hin => by
    simp only [Exec.In, Exec.fp, he] at hin
    rcases hz.fp hin with h | ⟨_, _, h⟩
    · exact h
    · cases h
  have hmy : X.IsMemOp y := .inl hrd
  have hρy : round runs X y = m := by simp [round, hy, hm]
  obtain ⟨ab, bw, hab, hiab, hbw, -⟩ := hR.before y t' (t', k) 0 _ 0 hy hmy (hoff hy hxd) (by rw [hρy]; exact hm0)
  have hcu : X.cta tu = X.cta t' := by rw [hct, hct]; exact htu1
  have hw := hR.word t'
  rw [hw.phase hadm hab, hiab] at hbw
  obtain ⟨a', ha', hia'⟩ := hw.arrived hadm hbw tu hcu
  obtain ⟨r', kk, uu, hae⟩ := ha'
  -- its arrival is its first barrier's record, right after its store to slot `u`
  obtain ⟨i0, rr0, hti, -, hrr0, hbar0, -, -⟩ := Phased.bar_pos hn hph hae
  subst hti
  have h0 : rnd (runs tu) i0 = 0 ∧ rr0.isBar = true := ⟨by simpa [round, hae] using hia', hbar0⟩
  have hA := (by obtain ⟨s, g⟩ := hrun tu; exact ⟨s, (th_annot hd hB hdyn tu).run g⟩ :
    ∃ s, A ((KLaunch.line G B D args allocs).env d tu.1 tu.2) tu.1 tu.2 B s (runs tu))
  obtain ⟨sA, hA⟩ := hA
  obtain ⟨v, hi0, hst⟩ := store_first (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ h => KLaunch.bytes_plain _ _ _ _ _ _ _ h) hA i0 rr0 hrr0
    h0.2 h0.1
  rw [htu1, htu2] at hst
  obtain ⟨w0, hw0⟩ := hx.own_event (t := tu) (i := i0 - 1) (k := 0) (j := 0)
    (x := .acc ⟨(slot t'.1 u), .write .weak (v % 2 ^ 32)⟩) (by simp [ownAt, hst, st])
  have hρ0 : round runs X w0 = 0 := by
    have := Phased.rnd_mono (runs tu) (show i0 - 1 ≤ i0 by omega)
    simp [round, hw0]; omega
  have hdw0 : Ev.Data tu.1 (.acc ⟨(slot t'.1 u), .write .weak (v % 2 ^ 32)⟩) := by
    refine ⟨fun l hl => ?_, .inr (.inl ⟨_, _, rfl⟩)⟩
    simp only [slot, List.mem_map] at hl
    obtain ⟨j, -, rfl⟩ := hl
    exact .inr ⟨_, _, by rw [htu1]⟩
  have hcause := Rounds.cause hadm hR hw0 hy (.inr (by simp [Exec.Writes, Exec.acc?, hw0, Op.writes])) hmy
    (hoff hw0 hdw0) (hoff hy hxd) hcu (by rw [hρ0, hρy]; exact hm0)
  refine rf_not_init hadm (by simp [Exec.Writes, Exec.acc?, hw0, Op.writes]) ?_ (not_init_own hw0) hcause
    (not_init_own hy) (not_nc_acc hy hnc) ?_ hrf
  · simp only [Exec.In, Exec.fp, hw0, Ev.fp, slot, List.mem_map, List.mem_range, Loc.byte.injEq]
    refine ⟨bb % 4, Nat.mod_lt _ (by decide), ?_⟩
    simp only [true_and]
    omega
  · rintro rfl
    simp [Exec.Reads, Exec.acc?, hw0, Op.reads] at hrd

end Race

/-! ## The facts -/

/-- **The buffers t04 is proved for**, beyond the contract (`KLaunch.Admits`) and a 1-D launch (`KLaunch.line`; with
a block of two rows two threads store one slot, a race) whose dynamic shared memory holds a slot for each thread
(`hdyn : 4 * B ≤ D`, the array `s` the launch's `D` bytes, `KDecoded.vars`): the arguments are the input pointer,
the output pointer and the count; the input's `n` elements are host-written 4-byte words inside an allocation, the
output's `G` inside one, the two ranges disjoint; and every thread's global index is a nonnegative `.s32`
(`mad.lo.s32`, `setp.ge.s32`). -/
def Buffers (G B : Nat) (args : List Nat) (allocs : List Alloc) : Prop :=
  ∃ pin pout n Ai Ao, args = [pin, pout, n] ∧ Ai ∈ allocs ∧ Ao ∈ allocs ∧ pin % 4 = 0 ∧ pout % 4 = 0 ∧
    Ai.base ≤ pin ∧ pin + 4 * n ≤ Ai.base + Ai.size ∧
    (∀ b, pin ≤ Ai.base + b → Ai.base + b < pin + 4 * n → (Ai.init b).isSome) ∧
    Ao.base ≤ pout ∧ pout + 4 * G ≤ Ao.base + Ao.size ∧ (pin + 4 * n ≤ pout ∨ pout + 4 * G ≤ pin) ∧
    G * B ≤ 2 ^ 31

section Facts

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {G B D : Nat} {args : List Nat} {allocs : List Alloc}
  (hℓ : (KLaunch.line G B D args allocs).Admits d) (hdyn : 4 * B ≤ D)
include hd hℓ hdyn

/-- A run's exited state is line 43's. -/
theorem exited_pc (th : Th G B D args allocs) {rs : List (StepOut Loc)} {s : TState Reg}
    (g : Run ((KLaunch.line G B D args allocs).env d th.1 th.2) ((KLaunch.line G B D args allocs).env d th.1 th.2).start rs s)
    (hx : Exited ((KLaunch.line G B D args allocs).env d th.1 th.2) s) : s.pc = 43 := by
  have h1 := ((th_annot hd (KLaunch.line_shape hℓ).2.2.2 hdyn th).run g).1
  have h2 := List.getElem?_eq_none_iff.1 hx
  rw [code_len (KLaunch.kenv _ d th.1 th.2) (KDecoded.is_of decoded hd)] at h2
  omega

/-- **t04 ends**, in every 1-D launch (`KLaunch.line`) the contract admits: a thread's run, stopped anywhere, makes at most 157 records
(`1 + log₂ B ≤ 11` barriers, `log₂ B ≤ 10` iterations); and the program does not hang (`Prog.Hangs`,
`Lachesis.not_hangs`): each run stopped anywhere is phased with at most `1 + log₂ B` barriers (`phased_of`, `bars_le`),
exactly that many once exited (`phased_exit`). -/
theorem ends :
    (∀ (th : Th G B D args allocs) {rs : List (StepOut Loc)} {s : TState Reg},
      Run ((KLaunch.line G B D args allocs).env d th.1 th.2) ((KLaunch.line G B D args allocs).env d th.1 th.2).start rs s →
        rs.length ≤ 157) ∧
    ¬((KLaunch.line G B D args allocs).prog d).Hangs := by
  have hB := (KLaunch.line_shape hℓ).2.2.2
  refine ⟨fun th rs s g => len_le ((th_annot hd hB hdyn th).run g) hB,
    Lachesis.not_hangs (site := fun _ => site) (M := 1 + Nat.log2 B) ((KDecoded.is_of decoded hd).noCancel (by simp [body]))
      fun th rs s g => ?_⟩
  have hg : ∀ al k n ls, ((KLaunch.line G B D args allocs).env d th.1 th.2).bytes (.sp .global) al k n = some ls →
      ∀ l ∈ ls, l.ByteAt none := fun _ _ _ _ h => KLaunch.bytes_plain _ _ _ _ _ _ _ h
  have hB0 : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le _) (th_lt th).2
  have hA := (th_annot hd hB hdyn th).run g
  exact ⟨phased_of hg hA, bars_le hg (fun _ _ _ _ _ _ _ => rfl) hB0 hA,
    fun hxe => phased_exit hg hB0 hA (exited_pc hd hℓ hdyn th g hxe)⟩

end Facts

section Params

/-! ## The parameters' reads and the `ld.global.nc` reads -/

/-- **A record past the parameters' loads** (records 10 on of an annotated run): an empty record or an exit; a load or
store of a slot of the thread's CTA; a barrier's record, or a failed meeting's; the input element's `ld.global.nc`
where the index is in range, at the address the input pointer `q0` gives; thread 0's store to the output's element at
the address the output pointer `q1` gives. -/
def Later (env : Env Reg Loc) (c t B q0 q1 n : Nat) (r : StepOut Loc) : Prop :=
  r = e ∨ r = ex ∨ (∃ u v, r = ld (slot c u) v) ∨ (∃ u m, r = st (slot c u) m) ∨
    (∃ m k ins u0 w0 u w, r = barRec env m k ins u0 w0 u w) ∨ (∃ m k ins, r = badRec env m k ins) ∨
    (past c B t n = 0 ∧ ∃ ls x, env.bytes (.sp .global) 4 4 (iaddr q0 (gid c B t)) = some ls ∧ r = nc ls x) ∨
    (t = 0 ∧ ∃ ls m, env.bytes (.sp .global) 4 4 (oaddr q1 c) = some ls ∧ r = st ls m)

/-- **An annotated run's records** (`shape_of`): a prefix of `pre`'s, or `pre`'s then later records, the pointers and
the count those the parameters' loads read. -/
def Shape (env : Env Reg Loc) (c t B : Nat) (rs : List (StepOut Loc)) : Prop :=
  ∃ w0 w1 w2 q0 q1 n, Loaded 8 w0 q0 ∧ Loaded 8 w1 q1 ∧ Loaded 4 w2 n ∧
    (rs <+: pre w0 w1 w2 ∨ ∃ rest, rs = pre w0 w1 w2 ++ rest ∧ ∀ r ∈ rest, Later env c t B q0 q1 n r)

section Shapes

variable {env : Env Reg Loc} {c t B q0 q1 n : Nat}

theorem later_e : Later env c t B q0 q1 n e := .inl rfl
theorem later_ex : Later env c t B q0 q1 n ex := .inr (.inl rfl)
theorem later_ld {u : Nat} {v : Val} : Later env c t B q0 q1 n (ld (slot c u) v) := .inr (.inr (.inl ⟨u, v, rfl⟩))
theorem later_st {u m : Nat} : Later env c t B q0 q1 n (st (slot c u) m) := .inr (.inr (.inr (.inl ⟨u, m, rfl⟩)))
theorem later_bar {m k : Nat} {ins : Offers} {u0 w0 u w : Val} : Later env c t B q0 q1 n (barRec env m k ins u0 w0 u w) :=
  .inr (.inr (.inr (.inr (.inl ⟨m, k, ins, u0, w0, u, w, rfl⟩))))
theorem later_bad {m k : Nat} {ins : Offers} : Later env c t B q0 q1 n (badRec env m k ins) :=
  .inr (.inr (.inr (.inr (.inr (.inl ⟨m, k, ins, rfl⟩)))))

theorem later_part {j : Nat} {a b : Val} {f : Nat} : ∀ r ∈ part c t B j a b f, Later env c t B q0 q1 n r := by
  unfold part; split_ifs <;> simp [later_e, later_ld, later_st]

theorem later_loopR : ∀ (j : Nat) (xs : List It), ∀ r ∈ loopR env c t B j xs, Later env c t B q0 q1 n r
  | _, [] => by simp [loopR]
  | j, it :: xs => by
    simp only [loopR, It.recs, List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact ⟨⟨later_part, later_bar, later_e, later_e, later_e⟩, later_loopR (j + 1) xs⟩

theorem later_first {v : Nat} {I : List (StepOut Loc)} (hF : First env c B t q0 n I v) :
    ∀ r ∈ I, Later env c t B q0 q1 n r := by
  rcases hF with ⟨-, rfl, -⟩ | ⟨h0, ls, x, hls, -, rfl⟩
  · simp
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨later_e, later_e, later_e, .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨h0, ls, x, hls, rfl⟩))))))⟩

theorem later_fin {P : List (StepOut Loc)} (hP : Fin0 env c t q1 P) : ∀ r ∈ P, Later env c t B q0 q1 n r := by
  rcases hP with ⟨-, rfl⟩ | ⟨h0, v, nv, ls, -, hls, rfl⟩
  · simp [later_e]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨later_e, later_e, later_ld, later_e, later_e, later_e,
      .inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨h0, ls, nv, hls, rfl⟩))))))⟩

theorem shape_pre {w0 w1 w2 : Val} (h0 : Loaded 8 w0 q0) (h1 : Loaded 8 w1 q1) (h2 : Loaded 4 w2 n)
    {rs : List (StepOut Loc)} (h : rs <+: pre w0 w1 w2) : Shape env c t B rs :=
  ⟨w0, w1, w2, q0, q1, n, h0, h1, h2, .inl h⟩

theorem shape_nil : Shape env c t B [] :=
  shape_pre (w0 := .num 0) (w1 := .num 0) (w2 := .num 0) (q0 := 0) (q1 := 0) (n := 0) (by simp [Loaded])
    (by simp [Loaded]) (by simp [Loaded]) (by simp)

theorem shape_1 {w0 : Val} (h0 : Loaded 8 w0 q0) : Shape env c t B [ld p0 w0] :=
  shape_pre (w1 := .num 0) (w2 := .num 0) (q1 := 0) (n := 0) h0 (by simp [Loaded]) (by simp [Loaded]) ⟨_, rfl⟩

theorem shape_2 {w0 w1 : Val} (h0 : Loaded 8 w0 q0) (h1 : Loaded 8 w1 q1) :
    Shape env c t B [ld p0 w0, ld p1 w1] :=
  shape_pre (w2 := .num 0) (n := 0) h0 h1 (by simp [Loaded]) ⟨_, rfl⟩

theorem shape_take {w0 w1 w2 : Val} (h0 : Loaded 8 w0 q0) (h1 : Loaded 8 w1 q1) (h2 : Loaded 4 w2 n) (k : Nat) :
    Shape env c t B ((pre w0 w1 w2).take k) :=
  shape_pre h0 h1 h2 (List.take_prefix _ _)

theorem shape_all {w0 w1 w2 : Val} (h0 : Loaded 8 w0 q0) (h1 : Loaded 8 w1 q1) (h2 : Loaded 4 w2 n) :
    Shape env c t B (pre w0 w1 w2) :=
  shape_pre h0 h1 h2 (List.prefix_refl _)

theorem shape_rest {w0 w1 w2 : Val} (h0 : Loaded 8 w0 q0) (h1 : Loaded 8 w1 q1) (h2 : Loaded 4 w2 n)
    {rest : List (StepOut Loc)} (h : ∀ r ∈ rest, Later env c t B q0 q1 n r) : Shape env c t B (pre w0 w1 w2 ++ rest) :=
  ⟨w0, w1, w2, q0, q1, n, h0, h1, h2, .inr ⟨rest, rfl, h⟩⟩

theorem shape_R {R ds : List (StepOut Loc)} (hR : Round0 env c t B q1 R)
    (hds : ∀ q0 n, ∀ r ∈ ds, Later env c t B q0 q1 n r) : Shape env c t B (R ++ ds) := by
  obtain ⟨w0, w1, w2, q0, n, I, v, h0, h1, h2, hF, rfl⟩ := hR
  refine shape_rest h0 h1 h2 (rest := I ++ [e, e, e, st (slot c t) v] ++ ds) ?_
  · simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨⟨later_first hF, later_e, later_e, later_e, later_st⟩, hds q0 n⟩

theorem shape_R0 {R : List (StepOut Loc)} (hR : Round0 env c t B q1 R) : Shape env c t B R := by
  simpa using shape_R (ds := []) hR (by simp)

theorem shape_W {W ds : List (StepOut Loc)} (hW : Start env c t B q1 W)
    (hds : ∀ q0 n, ∀ r ∈ ds, Later env c t B q0 q1 n r) : Shape env c t B (W ++ ds) := by
  obtain ⟨R, ins, u0, w0, u, w, hR, rfl⟩ := hW
  rw [List.append_assoc]
  refine shape_R hR fun q0 n => ?_
  simp only [List.cons_append, List.nil_append, List.forall_mem_cons]
  exact ⟨later_bar, later_e, later_e, later_e, hds q0 n⟩

/-- Later records of the annotation's lists. -/
macro "later_tac" : tactic => `(tactic| (
    try simp only [List.forall_mem_append, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
      and_true]
    repeat (any_goals (first
      | exact later_e | exact later_ex | exact later_ld | exact later_st | exact later_bar | exact later_bad
      | exact later_part | exact later_loopR _ _ | (apply later_first; assumption) | (apply later_fin; assumption)
      | (intro r hr; simp at hr; done) | refine ⟨?_, ?_⟩))))

set_option maxHeartbeats 4000000 in
/-- **An annotated run's records**, stopped anywhere: `pre`'s first ones, then later records. -/
theorem shape_of {s : TState Reg} {rs : List (StepOut Loc)} (hA : A env c t B s rs) : Shape env c t B rs := by
  walk_lines
  all_goals first
    | exact shape_nil
    | exact shape_1 ‹_›
    | exact shape_2 ‹_› ‹_›
    | exact shape_take ‹_› ‹_› ‹_› _
    | exact shape_all ‹_› ‹_› ‹_›
    | ((try simp only [List.append_assoc]); exact shape_rest ‹_› ‹_› ‹_› (by later_tac; done))
    | exact shape_R0 ‹_›
    | ((try simp only [List.append_assoc]); refine shape_R ‹_› fun q0 n => ?_; later_tac; done)
    | ((try simp only [List.append_assoc]); refine shape_W ‹_› fun q0 n => ?_; later_tac; done)

theorem pre_unit {w0 w1 w2 : Val} : ∀ r ∈ pre w0 w1 w2, r.unit = [] := by simp [pre, e, ld]

theorem later_unit {r : StepOut Loc} (h : Later env c t B q0 q1 n r) : r.unit = [] := by
  rcases h with rfl | rfl | ⟨u, v, rfl⟩ | ⟨u, m, rfl⟩ | ⟨m, k, ins, u0, w0, u, w, rfl⟩ | ⟨m, k, ins, rfl⟩ |
    ⟨-, ls, x, -, rfl⟩ | ⟨-, ls, m, -, rfl⟩ <;> rfl

/-- A record of a run's `Shape` starts no unit. -/
theorem shape_unit {rs : List (StepOut Loc)} (h : Shape env c t B rs) : ∀ r ∈ rs, r.unit = [] := by
  obtain ⟨w0, w1, w2, q0, q1, n, -, -, -, ⟨t', ht⟩ | ⟨rest, rfl, hl⟩⟩ := h
  · intro r hr; exact pre_unit r (ht ▸ List.mem_append_left t' hr)
  · intro r hr
    rcases List.mem_append.1 hr with hr | hr
    exacts [pre_unit r hr, later_unit (hl r hr)]

theorem pre_get {rs : List (StepOut Loc)} {w0 w1 w2 : Val} (h : pre w0 w1 w2 <+: rs) :
    rs[0]? = some (ld p0 w0) ∧ rs[1]? = some (ld p1 w1) ∧ rs[2]? = some (ld p2 w2) := by
  obtain ⟨t', rfl⟩ := h; simp [pre]

/-- `pre`'s records access by loads only. -/
theorem pre_reads {w0 w1 w2 : Val} {r : StepOut Loc} (hr : r ∈ pre w0 w1 w2) {sg : List (Ev Loc)} (hsg : sg ∈ r.own)
    {x : Ev Loc} (hx : x ∈ sg) : ∃ fp v, x = .acc ⟨fp, .read .weak .ret v⟩ := by
  simp only [pre, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [e, ld] at hsg <;> subst hsg <;> simp at hx <;> exact ⟨_, _, hx⟩

/-- **The writes of an annotated run**: a slot's store, a barrier's arrival at its warp's word or its CTA's barrier
word, or thread 0's store to the output, past the parameters' loads. -/
theorem shape_write {rs : List (StepOut Loc)} (h : Shape env c t B rs) {r : StepOut Loc} (hr : r ∈ rs)
    {sg : List (Ev Loc)} (hsg : sg ∈ r.own) {fp : List Loc} {a : Op Empty .thread} (hx : .acc ⟨fp, a⟩ ∈ sg) (ha : a.writes = true) :
    (∃ u, fp = slot c u) ∨ (∃ m, fp = [env.meet m] ∨ fp = [env.bar 0]) ∨
      (t = 0 ∧ ∃ w0 w1 w2 q1, Loaded 8 w1 q1 ∧ pre w0 w1 w2 <+: rs ∧
        env.bytes (.sp .global) 4 4 (oaddr q1 c) = some fp) := by
  obtain ⟨w0, w1, w2, q0, q1, n, -, h1, -, ⟨t', ht⟩ | ⟨rest, rfl, hl⟩⟩ := h
  · obtain ⟨fp', v, hv⟩ := pre_reads (ht ▸ List.mem_append_left t' hr) hsg hx
    cases hv; simp [Op.writes] at ha
  · rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨fp', v, hv⟩ := pre_reads hr hsg hx
      cases hv; simp [Op.writes] at ha
    rcases hl r hr with rfl | rfl | ⟨u, v, rfl⟩ | ⟨u, m, rfl⟩ | ⟨m, k, ins, u0, w0', u, w, rfl⟩ | ⟨m, k, ins, rfl⟩ |
      ⟨-, ls, x, -, rfl⟩ | ⟨ht, ls, m, hls, rfl⟩
    · simp [e] at hsg
    · simp [ex] at hsg; subst hsg; simp at hx
    · simp [ld] at hsg; subst hsg; simp at hx; simp [hx.2, Op.writes] at ha
    · simp [st] at hsg; subst hsg; simp at hx; exact .inl ⟨u, hx.1⟩
    · simp [barRec] at hsg
      rcases hsg with rfl | rfl | rfl | rfl <;> simp at hx
      · exact .inr (.inl ⟨m, .inl hx.1⟩)
      · simp [hx.2, Op.writes] at ha
      · exact .inr (.inl ⟨m, .inr hx.1⟩)
      · simp [hx.2, Op.writes] at ha
    · simp [badRec] at hsg; subst hsg; simp at hx
    · simp [nc] at hsg; subst hsg; simp at hx; simp [hx.2, Op.writes] at ha
    · simp [st] at hsg; subst hsg; simp at hx
      exact .inr (.inr ⟨ht, w0, w1, w2, q1, h1, List.prefix_append _ _, hx.1 ▸ hls⟩)

/-- **The `ld.global.nc` reads of an annotated run**: the input element's, where the index is in range, at the address
the input pointer gives. -/
theorem shape_nc {rs : List (StepOut Loc)} (h : Shape env c t B rs) {r : StepOut Loc} (hr : r ∈ rs)
    {sg : List (Ev Loc)} (hsg : sg ∈ r.own) {fp : List Loc} {v : Val} (hx : .acc ⟨fp, .nc v⟩ ∈ sg) :
    ∃ w0 w1 w2 q0 n, Loaded 8 w0 q0 ∧ Loaded 4 w2 n ∧ pre w0 w1 w2 <+: rs ∧ past c B t n = 0 ∧
      env.bytes (.sp .global) 4 4 (iaddr q0 (gid c B t)) = some fp := by
  obtain ⟨w0, w1, w2, q0, q1, n, h0, -, h2, ⟨t', ht⟩ | ⟨rest, rfl, hl⟩⟩ := h
  · obtain ⟨fp', v, hv⟩ := pre_reads (ht ▸ List.mem_append_left t' hr) hsg hx
    cases hv
  · rcases List.mem_append.1 hr with hr | hr
    · obtain ⟨fp', v, hv⟩ := pre_reads hr hsg hx
      cases hv
    rcases hl r hr with rfl | rfl | ⟨u, v, rfl⟩ | ⟨u, m, rfl⟩ | ⟨m, k, ins, u0, w0', u, w, rfl⟩ | ⟨m, k, ins, rfl⟩ |
      ⟨hp, ls, x, hls, rfl⟩ | ⟨ht, ls, m, hls, rfl⟩
    · simp [e] at hsg
    · simp [ex] at hsg; subst hsg; simp at hx
    · simp [ld] at hsg; subst hsg; simp at hx
    · simp [st] at hsg; subst hsg; simp at hx
    · simp [barRec] at hsg
      rcases hsg with rfl | rfl | rfl | rfl <;> simp at hx
    · simp [badRec] at hsg; subst hsg; simp at hx
    · simp [nc] at hsg; subst hsg; simp at hx
      exact ⟨w0, w1, w2, q0, n, h0, h2, List.prefix_append _ _, hp, hx.1 ▸ hls⟩
    · simp [st] at hsg; subst hsg; simp at hx

/-- **The reads of an annotated run**: a parameter's load, a slot's load, or a barrier's access of its warp's word or its
CTA's barrier word. -/
theorem shape_read {rs : List (StepOut Loc)} (h : Shape env c t B rs) {r : StepOut Loc} (hr : r ∈ rs)
    {sg : List (Ev Loc)} (hsg : sg ∈ r.own) {fp : List Loc} {a : Op Empty .thread} (hx : .acc ⟨fp, a⟩ ∈ sg) (ha : a.writes = false) (hnc : ∀ v, a ≠ .nc v) :
    (fp = p0 ∨ fp = p1 ∨ fp = p2) ∨ (∃ u, fp = slot c u) ∨
      ∃ m, fp = [env.meet m] ∨ fp = [env.bar 0] := by
  have hpre : ∀ {w0 w1 w2 : Val}, r ∈ pre w0 w1 w2 → fp = p0 ∨ fp = p1 ∨ fp = p2 := fun {w0 w1 w2} hr => by
    simp only [pre, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [e, ld] at hsg <;> subst hsg <;> simp at hx <;> simp [hx.1]
  obtain ⟨w0, w1, w2, q0, q1, n, -, -, -, ⟨t', ht⟩ | ⟨rest, rfl, hl⟩⟩ := h
  · exact .inl (hpre (ht ▸ List.mem_append_left t' hr))
  · rcases List.mem_append.1 hr with hr | hr
    · exact .inl (hpre hr)
    rcases hl r hr with rfl | rfl | ⟨u, v, rfl⟩ | ⟨u, m, rfl⟩ | ⟨m, k, ins, u0, w0', u, w, rfl⟩ | ⟨m, k, ins, rfl⟩ |
      ⟨-, ls, x, -, rfl⟩ | ⟨-, ls, m, -, rfl⟩
    · simp [e] at hsg
    · simp [ex] at hsg; subst hsg; simp at hx
    · simp [ld] at hsg; subst hsg; simp at hx; exact .inr (.inl ⟨u, hx.1⟩)
    · simp [st] at hsg; subst hsg; simp at hx; simp [hx.2, Op.writes] at ha
    · simp [barRec] at hsg
      rcases hsg with rfl | rfl | rfl | rfl <;> simp at hx
      · exact .inr (.inr ⟨m, .inl hx.1⟩)
      · exact .inr (.inr ⟨m, .inl hx.1⟩)
      · exact .inr (.inr ⟨m, .inr hx.1⟩)
      · exact .inr (.inr ⟨m, .inr hx.1⟩)
    · simp [badRec] at hsg; subst hsg; simp at hx
    · simp [nc] at hsg; subst hsg; simp at hx; exact absurd hx.2 (hnc _)
    · simp [st] at hsg; subst hsg; simp at hx; simp [hx.2, Op.writes] at ha

/-- **The loads of an annotated run** (a reading access on no object): a parameter's or a slot's. -/
theorem shape_load {rs : List (StepOut Loc)} (h : Shape env c t B rs) {r : StepOut Loc} (hr : r ∈ rs)
    {sg : List (Ev Loc)} (hsg : sg ∈ r.own) {fp : List Loc} {a : Op Empty .thread} (hx : .acc ⟨fp, a⟩ ∈ sg) (ha : a.reads = true)
    (hobj : a.obj = false) (hnc : ∀ v, a ≠ .nc v) : (fp = p0 ∨ fp = p1 ∨ fp = p2) ∨ ∃ u, fp = slot c u := by
  have hpre : ∀ {w0 w1 w2 : Val}, r ∈ pre w0 w1 w2 → fp = p0 ∨ fp = p1 ∨ fp = p2 := fun {w0 w1 w2} hr => by
    simp only [pre, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [e, ld] at hsg <;> subst hsg <;> simp at hx <;> simp [hx.1]
  obtain ⟨w0, w1, w2, q0, q1, n, -, -, -, ⟨t', ht⟩ | ⟨rest, rfl, hl⟩⟩ := h
  · exact .inl (hpre (ht ▸ List.mem_append_left t' hr))
  · rcases List.mem_append.1 hr with hr | hr
    · exact .inl (hpre hr)
    rcases hl r hr with rfl | rfl | ⟨u, v, rfl⟩ | ⟨u, m, rfl⟩ | ⟨m, k, ins, u0, w0', u, w, rfl⟩ | ⟨m, k, ins, rfl⟩ |
      ⟨-, ls, x, -, rfl⟩ | ⟨-, ls, m, -, rfl⟩
    · simp [e] at hsg
    · simp [ex] at hsg; subst hsg; simp at hx
    · simp [ld] at hsg; subst hsg; simp at hx; exact .inr ⟨u, hx.1⟩
    · simp [st] at hsg; subst hsg; simp at hx; simp [hx.2, Op.reads] at ha
    · simp [barRec] at hsg
      rcases hsg with rfl | rfl | rfl | rfl <;> simp at hx <;> simp [hx.2, Op.obj, Upd.obj, Cond.obj] at hobj
    · simp [badRec] at hsg; subst hsg; simp at hx
    · simp [nc] at hsg; subst hsg; simp at hx; exact absurd hx.2 (hnc _)
    · simp [st] at hsg; subst hsg; simp at hx; simp [hx.2, Op.reads] at ha

end Shapes

/-! ### Addresses -/

/-- **A `.global` access names allocation bytes**, each the one its address names: the decode declares no `.global`
variable (`KDecoded.Is.locateIn_global`, D-PWIN). -/
theorem alloc_bytes {d : KDecoded} (hd : decodeKernelText text = .ok d) {ℓ : KLaunch} {c t m : Nat} {ls : List Loc}
    (h : (ℓ.env d c t).bytes (.sp .global) 4 4 m = some ls) : ∀ l ∈ ls, ∃ j < 4, ℓ.allocLoc 1 (m + j) = some l := by
  have hD := KDecoded.is_of decoded hd
  intro l hl
  unfold Env.bytes at h
  by_cases hg : ((ℓ.env d c t).locate (.sp .global) 4 m).isSome
  · simp only [hg, guard, ite_true, pure_bind] at h
    obtain ⟨j, hj, hl'⟩ := mapM_mem h l hl
    have hj4 := List.mem_range.1 hj
    have hnone := hD.locateIn_global (dyn := ℓ.dyn) (K := ℓ.clusters) c t 1 (m + j)
    exact ⟨j, hj4, by simpa [KLaunch.env, Front.threadEnv, KLaunch.locate, hnone] using hl'⟩
  · simp [hg, guard] at h

theorem iaddr_eq {q g : Nat} (hg : g < 2 ^ 31) (h : q + 4 * g < 2 ^ 64) : iaddr q g = q + 4 * g := by
  have h4 : ofInt 64 (toInt 32 g * toInt 32 4) = 4 * g := by
    have hg' : toInt 32 g = g := by simp only [toInt]; norm_num; split_ifs <;> omega
    have h4' : toInt 32 4 = 4 := by decide
    rw [hg', h4', ofInt]
    have : ((g : Int) * 4) % 2 ^ 64 = (g : Int) * 4 := Int.emod_eq_of_lt (by omega) (by omega)
    rw [this]; omega
  simp only [iaddr, AluOp.apply, product, ite_true, h4]
  exact Nat.mod_eq_of_lt h

theorem oaddr_eq {q c : Nat} (hc : c < 2 ^ 31) (h : q + 4 * c < 2 ^ 64) : oaddr q c = q + 4 * c := by
  have h4 : ofInt 64 ((c % 2 ^ 32 * (4 % 2 ^ 32) : Nat) : Int) = 4 * c := by
    rw [Nat.mod_eq_of_lt (show c < 2 ^ 32 by omega), ofInt]
    have : (((c * (4 % 2 ^ 32) : Nat)) : Int) % 2 ^ 64 = ((c * 4 : Nat) : Int) :=
      Int.emod_eq_of_lt (by omega) (by omega)
    rw [this]; omega
  simp only [oaddr, AluOp.apply, product, Bool.false_eq_true, ite_false, h4]
  exact Nat.mod_eq_of_lt h

theorem gid_eq {c t G B : Nat} (hc : c < G) (ht : t < B) (hGB : G * B ≤ 2 ^ 31) :
    gid c B t = c * B + t ∧ c * B + t < 2 ^ 31 := by
  have : c * B + t < G * B := by
    have h1 : (c + 1) * B ≤ G * B := Nat.mul_le_mul_right B (Nat.succ_le_of_lt hc)
    rw [Nat.succ_mul] at h1; omega
  refine ⟨?_, by omega⟩
  simp only [gid, AluOp.apply]; exact Nat.mod_eq_of_lt (by omega)

/-- **The index tested in range** (`setp.ge.s32`, the index a nonnegative `.s32`) is below the count. -/
theorem past_lt {c B t n : Nat} (hg : gid c B t < 2 ^ 31) (hn : n < 2 ^ 32) (h : past c B t n = 0) : gid c B t < n := by
  unfold past at h
  generalize gid c B t = g at *
  simp [AluOp.apply, Cmp.on, Cmp.test, toInt] at h
  split_ifs at h <;> omega

/-- A parameter's byte is in `.param` (`Vars.spaceOf`): the decode declares each parameter a `.param` variable. -/
theorem space_param {d : KDecoded} (hd : decodeKernelText text = .ok d) {q : Var} (hq : q ∈ params) (b : Nat) :
    d.V.spaceOf (.byte q.name none b) = .param := by
  have hD := KDecoded.is_of decoded hd
  have hv : q ∈ d.V.vars.filter (·.space != .shared) := by rw [hD.vars]; exact hq
  have hqp : q.space = .param := by
    simp only [params, List.mem_cons, List.not_mem_nil, or_false] at hq; rcases hq with rfl | rfl | rfl <;> rfl
  have hany : d.V.vars.any (fun x => x.name == q.name && x.space == .param) = true :=
    List.any_eq_true.2 ⟨_, (List.mem_filter.1 hv).1, by simp [hqp]⟩
  simp [Vars.spaceOf, hany]

/-! ### The launch -/

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {G B D : Nat} {args : List Nat} {allocs : List Alloc}
  (hℓ : (KLaunch.line G B D args allocs).Admits d) (hdyn : 4 * B ≤ D)
  {runs : Th G B D args allocs → List (StepOut Loc)}
  (hrun : ∀ th, ∃ s, Run ((KLaunch.line G B D args allocs).env d th.1 th.2)
    ((KLaunch.line G B D args allocs).env d th.1 th.2).start (runs th) s)
  {E : Type} {X : Exec (ids (Th G B D args allocs) Nat Nat Loc) E}
  (hx : ((KLaunch.line G B D args allocs).prog d).Executes runs X) (hadm : X.Admitted)
include hd hℓ hdyn hrun

/-- Every thread's run has the annotation's shape. -/
theorem th_shape (th : Th G B D args allocs) :
    Shape ((KLaunch.line G B D args allocs).env d th.1 th.2) th.1 th.2 B (runs th) := by
  obtain ⟨s, g⟩ := hrun th
  exact shape_of ((th_annot hd (KLaunch.line_shape hℓ).2.2.2 hdyn th).run g)

include hx

/-- An event: an initial value, or a thread's at a record of its run. -/
theorem ev_rec (e' : E) : X.IsInit e' ∨ ∃ th i k x r, X.ev e' = .own th (th, i) k x ∧ r ∈ runs th ∧
    ∃ sg ∈ r.own, x ∈ sg := by
  have hx' := hx
  obtain ⟨name, -, -, hn, -⟩ := hx'
  rcases Prog.event_cases hn (fun th i r hr => shape_unit (th_shape hd hℓ hdyn hrun th) r (List.mem_of_getElem? hr)) e' with
    ⟨l, -, h⟩ | ⟨th, i, k, j, x, hm, -, h⟩
  · exact .inl ⟨_, _, h⟩
  · have := ownAt_of_mem hm
    simp only [ownAt, Option.bind_eq_some_iff] at this
    obtain ⟨r, hr, sg, hsg, hxj⟩ := this
    exact .inr ⟨th, i, k, x, r, h, List.mem_of_getElem? hr, sg, List.mem_of_getElem? hsg, List.mem_of_getElem? hxj⟩

/-- **A thread's write**: a slot's store, a barrier's arrival (at a word, no byte), or thread 0's store to the output
past its parameters' loads. -/
theorem write_of {w' : E} (hw : X.Writes w') (hwi : ¬X.IsInit w') :
    ∃ th i k fp a, X.ev w' = .own th (th, i) k (.acc ⟨fp, a⟩) ∧
      ((∃ u, fp = slot th.1 u) ∨ (∀ l ∈ fp, ∀ p, ¬l.ByteAt p) ∨
        ((th.2 : Nat) = 0 ∧ ∃ w0 w1 w2 q1, Loaded 8 w1 q1 ∧ pre w0 w1 w2 <+: runs th ∧
          ((KLaunch.line G B D args allocs).env d th.1 th.2).bytes (.sp .global) 4 4 (oaddr q1 th.1) = some fp)) := by
  rcases ev_rec hd hℓ hdyn hrun hx w' with hi | ⟨th, i, k, x, r, h, hr, sg, hsg, hxs⟩
  · exact absurd hi hwi
  · cases x with
    | acc a =>
      obtain ⟨fp, a⟩ := a
      have ha : a.writes = true := by simpa [Exec.Writes, Exec.acc?, h] using hw
      refine ⟨th, i, k, fp, a, h, ?_⟩
      rcases shape_write (th_shape hd hℓ hdyn hrun th) hr hsg hxs ha with hs | ⟨m, rfl | rfl⟩ | ho
      · exact .inl hs
      · exact .inr (.inl (by simp [KLaunch.env, Front.threadEnv, Loc.ByteAt]))
      · exact .inr (.inl (by simp [KLaunch.env, Front.threadEnv, Loc.ByteAt]))
      · exact .inr (.inr ho)
    | _ => simp [Exec.Writes, Exec.acc?, h] at hw

/-- **A thread's `ld.global.nc` read**: the input element's, at the address its input pointer gives, the index in
range. -/
theorem nc_of {i' : E} {th : Th G B D args allocs} {ri : Th G B D args allocs × Nat} {k : Nat} {fp : List Loc} {v : Val}
    (h : X.ev i' = .own th ri k (.acc ⟨fp, .nc v⟩)) :
    ∃ w0 w1 w2 q0 n, Loaded 8 w0 q0 ∧ Loaded 4 w2 n ∧ pre w0 w1 w2 <+: runs th ∧ past th.1 B th.2 n = 0 ∧
      ((KLaunch.line G B D args allocs).env d th.1 th.2).bytes (.sp .global) 4 4 (iaddr q0 (gid th.1 B th.2)) =
        some fp := by
  rcases ev_rec hd hℓ hdyn hrun hx i' with ⟨l, v', hi⟩ | ⟨th', i, k', x, r, h', hr, sg, hsg, hxs⟩
  · rw [h] at hi; cases hi
  · rw [h] at h'
    obtain ⟨rfl, -, -, rfl⟩ := Event.own.inj h'
    exact shape_nc (th_shape hd hℓ hdyn hrun th) hr hsg hxs

/-- **No store writes a parameter's byte**: a thread's write is a slot's store (a shared byte), a barrier's arrival (a
word), or thread 0's store at a `.global` address, which names an allocation's byte or nothing (`alloc_bytes`: the
decode declares no `.global` variable, and no `.global` address names a parameter's byte, D-PWIN), whatever pointer
the parameter load returned. -/
theorem no_param_write {w : E} {l : Loc} (hw : X.Writes w) (hwi : ¬X.IsInit w) (hl : X.In w l) : X.space l ≠ .param := by
  obtain ⟨th, i, k, fp, a, h, hfp⟩ := write_of hd hℓ hdyn hrun hx hw hwi
  have hl' : l ∈ fp := by simpa [Exec.In, Exec.fp, Ev.fp, h] using hl
  obtain ⟨-, -, -, -, -, -, -, hsp, -⟩ := hx
  rw [hsp]
  rcases hfp with ⟨u, rfl⟩ | hnb | ⟨-, w0, w1, w2, q1, -, -, hbytes⟩
  · simp only [slot, List.mem_map] at hl'
    obtain ⟨j, -, rfl⟩ := hl'
    simp [KLaunch.prog, Vars.spaceOf]
  · cases l with
    | byte nm sh b => exact (hnb _ hl' sh rfl).elim
    | _ => simp [KLaunch.prog, Vars.spaceOf]
  · obtain ⟨j, -, hj⟩ := alloc_bytes hd hbytes l hl'
    obtain ⟨-, -, -, -, -, rfl⟩ := allocLoc_byte hj
    simp [KLaunch.prog, Vars.spaceOf]

include hadm

omit hrun in
/-- **A parameter's load returns its argument**, in an admitted execution of records issued past failed lines too
(`Prog.Later`): each byte it reads is the launch's, the argument's (`KLaunch.init`), since no step writes a parameter's
byte (`Warp.param_reads`). -/
theorem param_read (hL : ∀ th, Prog.Later (((KLaunch.line G B D args allocs).prog d).env th)
      (((KLaunch.line G B D args allocs).prog d).env th).start (runs th)) {th : Th G B D args allocs} {r : E} {i k : Nat} {ls : List Loc} {w : Val} {a : Nat}
    (hr : X.ev r = .own th (th, i) k (.acc ⟨ls, .read .weak .ret w⟩))
    (hp : (ls, a) ∈ [p0, p1, p2].zip args) : ∃ y, w = .num y ∧ y % 256 ^ ls.length = a := by
  have hD := KDecoded.is_of decoded hd
  have hlen : args.length = 3 := by have := hℓ.2.2.1; rw [hD.params] at this; simpa [params, KLaunch.line] using this
  obtain ⟨a0, a1, a2, rfl⟩ : ∃ a0 a1 a2, args = [a0, a1, a2] := by
    match args, hlen with | [a0, a1, a2], _ => exact ⟨a0, a1, a2, rfl⟩
  obtain ⟨q, hq, rfl, hfind⟩ : ∃ q ∈ params, ls = q.locs q.size ∧
      (d.params.zip [a0, a1, a2]).find? (·.1.name == q.name) = some (q, a) := by
    rw [hD.params]
    simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact ⟨params[0], by simp [params], rfl, by simp [params]⟩
    · exact ⟨params[1], by simp [params], rfl, by simp [params]⟩
    · exact ⟨params[2], by simp [params], rfl, by simp [params]⟩
  have hsrc : ∀ w' l, X.rf w' l r → X.IsInit w' := by
    intro w' l hrf
    obtain ⟨b, -, rfl⟩ : ∃ b, b < q.size ∧ l = .byte q.name none b := by
      simpa [Exec.In, Exec.fp, Ev.fp, hr, Var.locs, eq_comm] using (hadm.wf.rf_wf w' l r hrf).2.2.2
    refine Warp.param_reads (by simpa [hd, Except.toOption] using names)
      (by rw [hD.body]; decide) hL hx.upTo hadm ?_ hrf
    rw [hx.space]
    exact space_param hd hq b
  obtain ⟨y, hy1, hy2⟩ := load_of_inits hx.upTo hadm hr (KLaunch.init_locs hfind) hsrc
  refine ⟨y, hy1, ?_⟩
  rw [hy2]
  apply Nat.mod_eq_of_lt
  have := hℓ.2.2.2.1 q a (List.mem_of_find?_eq_some hfind)
  simpa [Var.locs] using this

omit hrun in
/-- A parameter load's value, as the thread holds it (`Loaded`), is its argument. -/
theorem arg_of (hL : ∀ th, Prog.Later (((KLaunch.line G B D args allocs).prog d).env th)
      (((KLaunch.line G B D args allocs).prog d).env th).start (runs th)) {th : Th G B D args allocs} {j : Nat} {ls : List Loc} {w : Val} {a q : Nat}
    (hj : (runs th)[j]? = some (ld ls w)) (hp : (ls, a) ∈ [p0, p1, p2].zip args) (hq : Loaded ls.length w q) :
    q = a := by
  obtain ⟨r, hr⟩ := hx.own_event (t := th) (i := j) (k := 0) (j := 0) (x := .acc ⟨ls, .read .weak .ret w⟩)
    (by simp [ownAt, hj, ld])
  obtain ⟨y, rfl, hy⟩ := param_read hd hℓ hdyn hx hadm hL hr hp
  simp only [Loaded] at hq
  rw [hq, ← hy, pow_mul]; norm_num

omit hadm in
/-- **No write touches an `ld.global.nc` read's byte**, for the launches `Buffers` states, where the parameters' loads
read the arguments (`harg`, as `arg_of` gives): the read is of the input element of its thread's index, in range, at
the input pointer; a write a slot's store (shared bytes), a barrier's arrival (a word) or thread 0's store to its CTA's
output element, at the output pointer; and the two ranges are apart. -/
theorem nc_free (hb : Buffers G B args allocs)
    (harg : ∀ th {j : Nat} {ls : List Loc} {w : Val} {a q : Nat}, (runs th)[j]? = some (ld ls w) →
      (ls, a) ∈ [p0, p1, p2].zip args → Loaded ls.length w q → q = a)
    {i' w' : E} {th : Th G B D args allocs} {ri : Th G B D args allocs × Nat} {k : Nat} {fp : List Loc} {v : Val}
    (hi : X.ev i' = .own th ri k (.acc ⟨fp, .nc v⟩)) (hw : X.Writes w') (hwi : ¬X.IsInit w') {l : Loc} (hwl : X.In w' l)
    (hil : X.In i' l) : False := by
  obtain ⟨pin, pout, n, Ai, Ao, rfl, hAi, hAo, -, -, hbi, hti, -, hbo, hto, hdis, hGB⟩ := hb
  have hAi64 := hℓ.2.2.2.2.1 Ai hAi
  have hAo64 := hℓ.2.2.2.2.1 Ao hAo
  have hn32 : n < 2 ^ 32 := by
    have hD := KDecoded.is_of decoded hd
    have := hℓ.2.2.2.1 params[2] n (by rw [hD.params]; simp [params, KLaunch.line])
    simpa [params] using this
  -- the read: input element `gid < n`
  obtain ⟨w0, w1, w2, q0, n', h0, h2, hpre, hpast, hbytes⟩ := nc_of hd hℓ hdyn hrun hx hi
  obtain ⟨h3, -, h5⟩ := pre_get hpre
  obtain rfl : pin = q0 := (harg th h3 (by simp) (by simpa [p0] using h0)).symm
  obtain rfl : n = n' := (harg th h5 (by simp) (by simpa [p2] using h2)).symm
  obtain ⟨hc, ht⟩ := th_lt th
  obtain ⟨hgid, hg31⟩ := gid_eq hc ht hGB
  have hgn := past_lt (by omega) hn32 hpast
  rw [hgid] at hgn hbytes
  have hia : iaddr pin (th.1 * B + th.2) = pin + 4 * (th.1 * B + th.2) := iaddr_eq hg31 (by omega)
  rw [hia] at hbytes
  have hil' : l ∈ fp := by simpa [Exec.In, Exec.fp, Ev.fp, hi] using hil
  obtain ⟨j, hj, hl1⟩ := alloc_bytes hd hbytes l hil'
  -- the write
  obtain ⟨th', i'', k', fp', a', h, hfp⟩ := write_of hd hℓ hdyn hrun hx hw hwi
  have hwl' : l ∈ fp' := by simpa [Exec.In, Exec.fp, Ev.fp, h] using hwl
  rcases hfp with ⟨u, rfl⟩ | hnb | ⟨-, w0', w1', w2', q1, h1', hpre', hbytes'⟩
  · have h := KLaunch.bytes_plain _ _ _ _ _ _ _ hbytes l hil'
    obtain ⟨_, -, rfl⟩ := List.mem_map.1 hwl'
    simp [Loc.ByteAt] at h
  · exact hnb l hwl' none (KLaunch.bytes_plain _ _ _ _ _ _ _ hbytes l hil')
  obtain ⟨-, h4', -⟩ := pre_get hpre'
  obtain rfl : pout = q1 := (harg th' h4' (by simp) (by simpa [p1] using h1')).symm
  obtain ⟨hc', -⟩ := th_lt th'
  have hG := (KLaunch.line_shape hℓ).2.1
  have hoa : oaddr pout th'.1 = pout + 4 * th'.1 := oaddr_eq (by omega) (by omega)
  rw [hoa] at hbytes'
  obtain ⟨j', hj', hl2⟩ := alloc_bytes hd hbytes' l hwl'
  have := allocLoc_inj hl1 hl2
  omega

/-- **No `ld.global.nc` read's byte is written** (`NcWritten`), for the launches `Buffers` states (`nc_free`). -/
theorem nc_written (hb : Buffers G B args allocs) : ¬X.NcWritten :=
  fun ⟨_, _, ⟨_, _, _, _, _, hi⟩, hw, hwi, _, hwl, hil⟩ =>
    nc_free hd hℓ hdyn hrun hx hb (fun _ _ _ _ _ _ hj hp hq => arg_of hd hℓ hdyn hx hadm (Prog.runs_later hrun) hj hp hq) hi hw hwi hwl hil

/-- **No data race**, for the launches `Buffers` states: two threads' accesses of one byte of the array, one a write, are
of one CTA and two rounds (`shared_rule`); of a byte no CTA owns, the only writes are thread 0's stores, one output
element per CTA (`allocLoc_inj`), apart from the input (`nc_written`) and the parameters (`no_param_write`). -/
theorem race_free (hb : Buffers G B args allocs) : ¬X.Race := by
  have hb' := hb
  obtain ⟨pin, pout, n, Ai, Ao, rfl, -, hAo, -, -, -, -, -, hbo, hto, -, -⟩ := hb'
  have hAo64 := hℓ.2.2.2.2.1 Ao hAo
  have hG := (KLaunch.line_shape hℓ).2.1
  -- a write of a byte no CTA owns is thread 0's store to its CTA's output element
  have hout : ∀ {a : E} {t : Th G B D [pin, pout, n] allocs} {i : Nat} {x : Ev Loc} {l : Loc},
      X.ev a = .own t (t, i) 0 x → X.Writes a → X.In a l → l.ByteAt none → (t.2 : Nat) = 0 ∧
        ∃ j < 4, (KLaunch.line G B D [pin, pout, n] allocs).allocLoc 1 (pout + 4 * t.1 + j) = some l := by
    intro a t i x l ha hw hl hb
    obtain ⟨th, i0, k, fp, act, h, hfp⟩ := write_of hd hℓ hdyn hrun hx hw (not_init_own ha)
    rw [ha] at h
    obtain ⟨hth, -, -, hxe⟩ := Event.own.inj h
    subst hxe
    rw [hth]
    have hl' : l ∈ fp := by simpa [Exec.In, Exec.fp, Ev.fp, ha] using hl
    rcases hfp with ⟨u, rfl⟩ | hnb | ⟨ht0, w0, w1, w2, q1, h1, hpre, hbytes⟩
    · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hl'
      simp [Loc.ByteAt] at hb
    · exact (hnb _ hl' none hb).elim
    obtain ⟨-, h4, -⟩ := pre_get hpre
    obtain rfl : pout = q1 := (arg_of hd hℓ hdyn hx hadm (Prog.runs_later hrun) h4 (by simp) (by simpa [p1] using h1)).symm
    obtain ⟨hc, -⟩ := th_lt th
    have hoa : oaddr pout th.1 = pout + 4 * th.1 := oaddr_eq (by omega) (by omega)
    rw [hoa] at hbytes
    exact ⟨ht0, alloc_bytes hd hbytes _ hl'⟩
  -- a write of a byte no CTA owns and another thread's access of it
  have key : ∀ {a b : E} {t t' : Th G B D [pin, pout, n] allocs} {i i' : Nat} {x y : Ev Loc} {l : Loc},
      X.ev a = .own t (t, i) 0 x → X.ev b = .own t' (t', i') 0 y → t ≠ t' → y.Data t'.1 → X.Writes a →
        X.In a l → X.In b l → l.ByteAt none → False := by
    intro a b t t' i i' x y l ha hb2 htt hyd hw hla hlb hnb
    obtain ⟨h0, j, hj, hj'⟩ := hout ha hw hla hnb
    by_cases hwb : X.Writes b
    · obtain ⟨h0', j', hj2, hj''⟩ := hout hb2 hwb hlb hnb
      have := allocLoc_inj hj' hj''
      obtain ⟨hc, -⟩ := th_lt t
      obtain ⟨hc', -⟩ := th_lt t'
      exact htt (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
    · cases y with
      | acc act =>
        obtain ⟨fp, act⟩ := act
        by_cases hnc : ∃ v, act = .nc v
        · obtain ⟨v, rfl⟩ := hnc
          exact nc_written hd hℓ hdyn hrun hx hadm hb ⟨b, a, ⟨t', _, 0, fp, v, hb2⟩, hw, not_init_own ha, _, hla, hlb⟩
        obtain ⟨rr, hrr, hro⟩ := rec_of_ev hd hℓ hdyn hrun hx hb2 hyd
        have hwa : act.writes = false := by simpa [Exec.Writes, Exec.acc?, hb2] using hwb
        have hl' : l ∈ fp := by simpa [Exec.In, Exec.fp, Ev.fp, hb2] using hlb
        rcases shape_read (th_shape hd hℓ hdyn hrun t') (List.mem_of_getElem? hrr) (sg := [.acc ⟨fp, act⟩]) (fp := fp) (a := act)
            (by simp [hro]) (by simp) hwa (fun v h => hnc ⟨v, h⟩) with
          hp | ⟨u, rfl⟩ | ⟨m, rfl | rfl⟩
        · obtain ⟨ka, A, -, -, -, hheap⟩ := allocLoc_byte hj'
          rw [hheap] at hl'
          rcases hp with hp | hp | hp <;> rw [hp] at hl' <;>
            obtain ⟨_, -, hbyte⟩ := List.mem_map.1 hl' <;> cases hbyte
        · obtain ⟨_, -, rfl⟩ := List.mem_map.1 hl'
          simp [Loc.ByteAt] at hnb
        · have := List.mem_singleton.1 hl'
          subst l; exact hnb
        · have := List.mem_singleton.1 hl'
          subst l; exact hnb
      | _ => first | (simp [Ev.Data] at hyd; done) | simp [Exec.In, Exec.fp, hb2, Ev.fp] at hlb
  refine Lachesis.no_race (site := fun _ => site) hadm hx (runs_phased hd hℓ hdyn hrun)
    fun a b t t' i i' x y ha hb2 htt hxd hyd hov hw => ?_
  obtain ⟨l, hla, hlb⟩ := hov
  have hlx : l ∈ x.fp := by simpa [Exec.In, Exec.fp, ha] using hla
  rcases hxd.fp hlx with hnb | ⟨nm, bb, rfl⟩
  · exfalso
    rcases hw with hw | hw
    · exact key ha hb2 htt hyd hw hla hlb hnb
    · exact key hb2 ha (Ne.symm htt) hxd hw hlb hla hnb
  · exact .inr (shared_rule hd hℓ hdyn hrun hx ha hb2 htt hxd hyd hla hlb hw)

/-- **No read of leftover contents**, for the launches `Buffers` states: a parameter's load reads the argument's bytes; a load of the array reads a store
(`slot_src`); an `ld.global.nc` read reads the input's contents, which no store writes (`nc_written`) and the launch
gives (`init_alloc`); a barrier's accesses are an object's. -/
theorem no_leftover (hb : Buffers G B args allocs) (i : E) : ¬X.ReadsLeftover i := by
  have hD := KDecoded.is_of decoded hd
  have hb' := hb
  obtain ⟨pin, pout, n, Ai, Ao, rfl, hAi, -, -, -, hbi, hti, hini, -, -, -, hGB⟩ := hb'
  rintro ⟨hobj, w, l, hrf, hwv⟩
  obtain ⟨hw, hr, hwl, hil⟩ := hadm.wf.rf_wf w l i hrf
  have hi := hr.not_init
  rcases ev_rec hd hℓ hdyn hrun hx i with hii | ⟨th, j, k, x, r, h, hr', sg, hsg, hxs⟩
  · exact hi hii
  cases x with
  | acc act =>
    obtain ⟨fp, act⟩ := act
    by_cases hnc : ∃ v, act = .nc v
    · obtain ⟨v, rfl⟩ := hnc
      by_cases hwi : X.IsInit w
      swap
      · exact nc_written hd hℓ hdyn hrun hx hadm hb ⟨i, w, ⟨th, _, k, fp, v, h⟩, hw, hwi, l, hwl, hil⟩
      obtain ⟨l', v', hw'⟩ := hwi
      have hl : l = l' := by simpa [Exec.In, Exec.fp, hw'] using hwl
      subst hl
      simp only [Exec.wv, hw', Exec.acc?, Op.mapR] at hwv
      rw [hx.initial_value hw'] at hwv
      have hl' : l ∈ fp := by simpa [Exec.In, Exec.fp, Ev.fp, h] using hil
      obtain ⟨w0, w1, w2, q0, n', h0, h2, hpre, hpast, hbytes⟩ := nc_of hd hℓ hdyn hrun hx h
      obtain ⟨h3, -, h5⟩ := pre_get hpre
      obtain rfl : pin = q0 := (arg_of hd hℓ hdyn hx hadm (Prog.runs_later hrun) h3 (by simp) (by simpa [p0] using h0)).symm
      obtain rfl : n = n' := (arg_of hd hℓ hdyn hx hadm (Prog.runs_later hrun) h5 (by simp) (by simpa [p2] using h2)).symm
      have hAi64 := hℓ.2.2.2.2.1 Ai hAi
      have hn32 : n < 2 ^ 32 := by
        have := hℓ.2.2.2.1 params[2] n (by rw [hD.params]; simp [params, KLaunch.line])
        simpa [params] using this
      obtain ⟨hc, ht⟩ := th_lt th
      obtain ⟨hgid, hg31⟩ := gid_eq hc ht hGB
      have hgn := past_lt (by omega) hn32 hpast
      rw [hgid] at hgn hbytes
      have hia : iaddr pin (th.1 * B + th.2) = pin + 4 * (th.1 * B + th.2) := iaddr_eq hg31 (by omega)
      rw [hia] at hbytes
      obtain ⟨j', hj', hl1⟩ := alloc_bytes hd hbytes l hl'
      obtain ⟨ka, Al, hA, hb1, hb2, rfl⟩ := allocLoc_byte hl1
      obtain ⟨ki, hki⟩ := List.mem_iff_getElem?.1 hAi
      have hki' : (KLaunch.line G B D [pin, pout, n] allocs).allocs[ki]? = some Ai := hki
      obtain rfl : ka = ki := by
        by_contra hne
        rcases hℓ.2.2.2.2.2.1 ka ki Al Ai hA hki' hne with h' | h' <;> omega
      rw [hki'] at hA
      cases hA
      exact init_alloc (d := d) hki' (hini _ (by omega) (by omega)) hwv
    have hra : act.reads = true := by simpa [Exec.Reads, Exec.acc?, h] using hr
    have hoa : act.obj = false := by simpa [Exec.obj, h, Exec.acc?] using hobj
    have hx' := hx
    obtain ⟨name, -, -, hn, -⟩ := hx'
    obtain ⟨j', jj, rr, -, -, -, hcase⟩ := Phased.own_shape hn (runs_phased hd hℓ hdyn hrun) h
    obtain ⟨rfl, hxd⟩ : k = 0 ∧ (Ev.acc ⟨fp, act⟩).Data th.1 := by
      rcases hcase with ⟨-, hk, -, hxd⟩ | ⟨ins, u0, w0, u, w, -, hc⟩ | ⟨ins, -, -, -, hc⟩
      · exact ⟨hk, hxd⟩
      · rcases hc with ⟨-, -, hc⟩ | ⟨-, -, hc⟩ | ⟨-, -, hc⟩ | ⟨-, -, hc⟩ | ⟨-, -, hc⟩ <;> cases hc <;>
          simp [Op.obj, Upd.obj, Cond.obj] at hoa
      · cases hc
    have hl' : l ∈ fp := by simpa [Exec.In, Exec.fp, Ev.fp, h] using hil
    rcases shape_load (th_shape hd hℓ hdyn hrun th) hr' hsg hxs hra hoa (fun v h => hnc ⟨v, h⟩) with hp | ⟨u, rfl⟩
    · by_cases hwi : X.IsInit w
      swap
      · refine no_param_write hd hℓ hdyn hrun hx hw hwi hwl ?_
        have hx' := hx
        obtain ⟨-, -, -, -, -, -, -, hsp, -⟩ := hx'
        rw [hsp]
        rcases hp with rfl | rfl | rfl <;> simp only [p0, p1, p2, List.mem_map, List.mem_range] at hl' <;>
          obtain ⟨b', -, rfl⟩ := hl'
        · exact space_param hd (q := params[0]) (by simp [params]) b'
        · exact space_param hd (q := params[1]) (by simp [params]) b'
        · exact space_param hd (q := params[2]) (by simp [params]) b'
      obtain ⟨l', v', hw'⟩ := hwi
      have hl : l = l' := by simpa [Exec.In, Exec.fp, hw'] using hwl
      subst hl
      simp only [Exec.wv, hw', Exec.acc?, Op.mapR] at hwv
      rw [hx.initial_value hw'] at hwv
      rcases hp with rfl | rfl | rfl <;> simp only [p0, p1, p2, List.mem_map, List.mem_range] at hl' <;>
        obtain ⟨b', -, rfl⟩ := hl' <;> simp [KLaunch.prog, KLaunch.init, Loc.init, KLaunch.line, hD.params, params] at hwv
    · simp only [slot, List.mem_map, List.mem_range] at hl'
      obtain ⟨b', -, rfl⟩ := hl'
      obtain ⟨m, hm⟩ := Phased.byte_num hx (runs_phased hd hℓ hdyn hrun) hw (slot_src hd hℓ hdyn hrun hx hadm h hxd hr hil hrf)
        hwl
      rw [hm] at hwv
      cases hwv
  | _ => simp [Exec.Reads, Exec.acc?, h] at hr

end Params

section Fault

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {G B D : Nat} {args : List Nat} {allocs : List Alloc}
  (hℓ : (KLaunch.line G B D args allocs).Admits d) (hdyn : 4 * B ≤ D)
include hd hℓ hdyn

/-- **No fault**, for the launches `Buffers` states, every 1-D launch (`KLaunch.line`) the contract admits with
buffers apart: no admitted execution of runs of its threads stopped anywhere (each thread's run from its start) is
faulty. -/
theorem no_fault (hb : Buffers G B args allocs) {runs : Th G B D args allocs → List (StepOut Loc)}
    (hrun : ∀ th, ∃ s, Run ((KLaunch.line G B D args allocs).env d th.1 th.2)
      ((KLaunch.line G B D args allocs).env d th.1 th.2).start (runs th) s)
    {E : Type} {X : Exec (ids (Th G B D args allocs) Nat Nat Loc) E}
    (hx : ((KLaunch.line G B D args allocs).prog d).Executes runs X) (hadm : X.Admitted) : ¬X.Faulty := by
  obtain ⟨hlt, hwin, hinv, hleak⟩ := Lachesis.quiet hadm hx (runs_phased hd hℓ hdyn hrun)
  exact Exec.not_faulty (race_free hd hℓ hdyn hrun hx hadm hb) (no_leftover hd hℓ hdyn hrun hx hadm hb) hwin hinv
    (nc_written hd hℓ hdyn hrun hx hadm hb)
    (hx.noRetryCancel ((KDecoded.is_of decoded hd).noCancel (by simp [body])) hrun) hlt hleak

end Fault

section Witness

/-- The input: eight words, each zero, at 4096. -/
def Ain : Alloc := { base := 4096, size := 32, init := fun _ => some 0 }

/-- The output: two words at 8192, no contents. -/
def Aout : Alloc := { base := 8192, size := 8, init := fun _ => none }

/-- **`ends`' and `no_fault`'s launches exist**: two CTAs of four threads over eight inputs, with 16 bytes of dynamic
shared memory (`4 * 4`, a slot for each thread: `hdyn`); the contract admits the
launch (below the shared window, `sharedGeneric`, a generic address names no declared variable's byte,
`KDecoded.Is.locateIn_eq`) and its buffers are apart. -/
theorem launch_exists {d : KDecoded} (hd : decodeKernelText text = .ok d) :
    (KLaunch.line 2 4 16 [4096, 8192, 8] [Ain, Aout]).Admits d ∧ Buffers 2 4 [4096, 8192, 8] [Ain, Aout] := by
  have hD := KDecoded.is_of decoded hd
  have hdirs := KDecoded.dirs_of (by native_decide : (decodeKernelText text).toOption.map (·.dirs) = some []) hd
  refine ⟨⟨by simp [KLaunch.line], by simp [KLaunch.line], by simp [KLaunch.line, hD.params, params], fun q a h => ?_,
    by simp [KLaunch.line, Ain, Aout], fun k k' A A' hk hk' hne => ?_, fun A hA c' t' m h1 h2 => ?_,
    by simp [KLaunch.line], by simp [KLaunch.line], KLaunch.single rfl hD.peers (by rw [hdirs]; decide)⟩,
    ⟨4096, 8192, 8, Ain, Aout, rfl, by simp, by simp, by norm_num, by norm_num, by simp [Ain], by simp [Ain],
      fun _ _ _ => rfl, by simp [Aout], by simp [Aout], by norm_num, by norm_num⟩⟩
  · simp only [hD.params, params, KLaunch.line, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, Prod.mk.injEq,
      List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  · rcases k with _ | _ | k <;> rcases k' with _ | _ | k' <;> simp_all [KLaunch.line, Ain, Aout] <;>
      (obtain rfl := hk; obtain rfl := hk'; first | exact .inl (by decide) | exact .inr (by decide))
  · simp only [KLaunch.line, List.mem_cons, List.not_mem_nil, or_false] at hA
    rcases hA with rfl | rfl <;> simp only [Ain, Aout] at h1 h2 <;>
      rw [hD.locateIn_eq (.inl rfl) (by rfl), ite_eq_right (by simp only [sharedGeneric]; omega)]

end Witness

#print axioms launch_exists
