import Proofs.Small.K4.Theorem
import Proofs.Small.BarHandoff.Theorem
import Proofs.Kit.Counter

/-!
# The last arriver: many CTAs add to one global counter, the last reads what all wrote

Proved: the decode (`decoded`, one `native_decide`); the annotation (`annot`: every run's state and records meet
`ann` at its line), lines 18, 19, 21, 27, 29–31 by hand (`step_<line>`), the others by `kstep`; every launched thread's
(`th_annot`, through `line_th9`, `KLaunch.line_th` with `%nctaid.x`), and a complete run's records, one of three
(`th_end`); **`ends`**, a run's length bounded (`len_le`); **`defined`**, in `Defined.lean`, with what a
parameter's load returns in a launch where every CTA stores (`param_read`: no thread writes a parameter);
**`not_hangs`** (nothing blocks), **`no_fault`**, **`output`** and **`input_read`**, in `Exec.lean`, from
the counter as a `CountedFp` of an execution (`Proofs/Kit/Counter.lean`), and from them **`safe`** (`Prog.Safe`);
and the headline **`claim`**, in `Theorem.lean`, the kernel's claim (`KernelClaim`): `safe` and that an admitted
execution of complete runs exists (`Realizable.of_safe`), with **`sums`** beside it, the output of every such execution
(`Output`). Broken copies are
litmus programs (`litmus/memory/counter-kernel-*`, `Tests/KernelLitmus.lean`), decided, not proved for every launch.

The kernel (`text`, the counter of FlashInfer's multi-CTA radix top-k kernel, spelled as there): thread 0 of each CTA loads
its CTA's input `inp[%ctaid.x]`, stores it to `partial[%ctaid.x]`, then `fence.acq_rel.gpu`,
`atom.relaxed.gpu.global.add.s32` of 1 on the counter, `fence.acquire.gpu`; the thread whose atom returned
`%nctaid.x - 1` sums `partial[0 … %nctaid.x - 1]` in index order with `add.rn.f32`, from `+0`, and stores the sum to
`out`. Every other thread exits. The launch is one-dimensional (`launch`, `KLaunch.line G B D`: a grid of `G` CTAs
and blocks of `B` threads, `(G, 1, 1)` and `(B, 1, 1)`, and any `D` bytes of dynamic shared memory, which the kernel,
naming no `.extern .shared` array, never reads). Simplifications against the production kernels studied: one thread a CTA does the work (their
CTA-wide `bar.sync` and shared flag around the arrival are dropped), no `cvta.to.global` (the identity on the global
window, `cvta`), the partial is the input itself.

The counter is `Proofs/Kit/Counter.lean`'s (`Exec.CountedFp`): the kernel's own part is its decode, its annotation
(one invariant per line, `ann`), which of its records access what, and the launch's premises
(four pointers into four allocations, the counter's bytes zero: the host zeroes it).
-/

namespace Lachesis.LastArriver

open Lachesis Lachesis.Front Lachesis.Exec
open Lachesis.K1 (e stw ex)
open Lachesis.K4 (ge off addr add ge_zero loop_lt ofInt_addr addr_mod)

set_option linter.unusedSectionVars false

/-- The kernel's text. -/
def text : String := ".version 9.0
.target sm_90
.address_size 64

.visible .entry last_arriver(.param .u64 la_param_0, .param .u64 la_param_1, .param .u64 la_param_2, .param .u64 la_param_3)
{
	.reg .pred 	%p<4>;
	.reg .f32 	%f<4>;
	.reg .b32 	%r<7>;
	.reg .b64 	%rd<10>;

	mov.u32 	%r1, %tid.x;
	setp.ne.s32 	%p1, %r1, 0;
	@%p1 bra 	$L__BB0_4;
	ld.param.u64 	%rd1, [la_param_0];
	ld.param.u64 	%rd2, [la_param_1];
	ld.param.u64 	%rd3, [la_param_2];
	ld.param.u64 	%rd4, [la_param_3];
	mov.u32 	%r2, %ctaid.x;
	mul.wide.u32 	%rd5, %r2, 4;
	add.s64 	%rd6, %rd1, %rd5;
	ld.global.f32 	%f1, [%rd6];
	add.s64 	%rd7, %rd2, %rd5;
	st.global.f32 	[%rd7], %f1;
	fence.acq_rel.gpu;
	atom.relaxed.gpu.global.add.s32 	%r3, [%rd3], 1;
	fence.acquire.gpu;
	mov.u32 	%r4, %nctaid.x;
	add.s32 	%r5, %r4, -1;
	setp.ne.s32 	%p2, %r3, %r5;
	@%p2 bra 	$L__BB0_4;
	mov.f32 	%f2, 0f00000000;
	mov.u32 	%r6, 0;
$L__BB0_2:
	setp.ge.u32 	%p3, %r6, %r4;
	@%p3 bra 	$L__BB0_3;
	mul.wide.u32 	%rd8, %r6, 4;
	add.s64 	%rd9, %rd2, %rd8;
	ld.global.f32 	%f3, [%rd9];
	add.rn.f32 	%f2, %f2, %f3;
	add.s32 	%r6, %r6, 1;
	bra 	$L__BB0_2;
$L__BB0_3:
	st.global.f32 	[%rd4], %f2;
$L__BB0_4:
	ret;
}
"

/-- The code reads `%tid.x`, `%ctaid.x` and `%nctaid.x` from initial registers 0, 1 and 2. It keeps the pointers in registers 5–8, the atom's result in 14, `%nctaid.x` copied to 15, the sum in 18, the
loop's count in 19. -/
def body : List (Guard Reg × Instr Reg) :=
  [(none, .alu .mov 3 [.reg 0]), (none, .alu (.setp .ne 32 true) 4 [.reg 3, .imm 0]), (some (4, true), .bra 31),
   (none, .ld .weak (.sp .param) 8 [5] (.imm (2 ^ 18))),
   (none, .ld .weak (.sp .param) 8 [6] (.imm (2 ^ 18 * 2))),
   (none, .ld .weak (.sp .param) 8 [7] (.imm (2 ^ 18 * 3))),
   (none, .ld .weak (.sp .param) 8 [8] (.imm (2 ^ 18 * 4))),
   (none, .alu .mov 9 [.reg 1]), (none, .alu (.mulWide 32 false) 10 [.reg 9, .imm 4]),
   (none, .alu (.add 64) 11 [.reg 5, .reg 10]), (none, .ld .weak (.sp .global) 4 [12] (.disp 11 64 0)),
   (none, .alu (.add 64) 13 [.reg 6, .reg 10]), (none, .st .weak (.sp .global) 4 (.disp 13 64 0) [.reg 12]),
   (none, .fence (.thread .acqRel .gpu)),
   (none, .atom (.strong (.relaxed, .relaxed) .gpu) (.sp .global) 4 (.alu (.add 32)) 14 (.disp 7 64 0) [.imm 1]),
   (none, .fence (.thread .acquire .gpu)),
   (none, .alu .mov 15 [.reg 2]), (none, .alu (.add 32) 16 [.reg 15, .imm 4294967295]),
   (none, .alu (.setp .ne 32 true) 17 [.reg 14, .reg 16]), (some (17, true), .bra 31),
   (none, .alu .mov 18 [.imm 0]), (none, .alu .mov 19 [.imm 0]),
   (none, .alu (.setp .ge 32 false) 20 [.reg 19, .reg 15]), (some (20, true), .bra 30),
   (none, .alu (.mulWide 32 false) 21 [.reg 19, .imm 4]), (none, .alu (.add 64) 22 [.reg 6, .reg 21]),
   (none, .ld .weak (.sp .global) 4 [23] (.disp 22 64 0)), (none, .alu add 18 [.reg 18, .reg 23]),
   (none, .alu (.add 32) 19 [.reg 19, .imm 1]), (none, .bra 22),
   (none, .st .weak (.sp .global) 4 (.disp 8 64 0) [.reg 18]), (none, .exit), (none, .exit)]

/-- The parameters as the decode places them. -/
def params : List Var :=
  [{ name := "la_param_0", space := .param, base := 2 ^ 18, size := 8, align := 8 },
   { name := "la_param_1", space := .param, base := 2 ^ 18 * 2, size := 8, align := 8 },
   { name := "la_param_2", space := .param, base := 2 ^ 18 * 3, size := 8, align := 8 },
   { name := "la_param_3", space := .param, base := 2 ^ 18 * 4, size := 8, align := 8 }]

def p0 : List Loc := (List.range 8).map (.byte "la_param_0" none)
def p1 : List Loc := (List.range 8).map (.byte "la_param_1" none)
def p2 : List Loc := (List.range 8).map (.byte "la_param_2" none)
def p3 : List Loc := (List.range 8).map (.byte "la_param_3" none)

/-- The special registers initialized at entry: `%tid.x`, `%ctaid.x`, `%nctaid.x`. -/
def sregs : List PTX.SReg := [.tid .x, .ctaid .x, .nctaid .x]

/-- **The decode, from the text.** -/
theorem decoded : checkText text body sregs params = true := by native_decide

/-- The decode's variables have distinct names (`Warp.param_reads`' premise). -/
theorem names : (decodeKernelText text).toOption.map (fun d => decide (d.V.vars.map (·.name)).Nodup) = some true := by
  native_decide

/-! ## A thread -/

/-- A load's record: its bytes and the value it read. -/
def ldx (ls : List Loc) (x : Val) : StepOut Loc := ⟨[[.acc ⟨ls, .read .weak .ret x⟩]], []⟩
/-- The two fences. -/
def fa : StepOut Loc := ⟨[[.fence (.thread .acqRel .gpu)]], []⟩
def fq : StepOut Loc := ⟨[[.fence (.thread .acquire .gpu)]], []⟩
/-- The atom's record: its bytes and the value it read. -/
def atm (la : List Loc) (u : Val) : StepOut Loc :=
  ⟨[[.acc ⟨la, .rmw (.strong (.relaxed, .relaxed) .gpu) (.atom (.alu (.add 32)) [1] 4) (some .ret) u⟩]], []⟩

/-- Lines 0–6: the guard, the parameters' loads. -/
def pre (w0 w1 w2 w3 : Val) : List (StepOut Loc) := [e, e, e, ldx p0 w0, ldx p1 w1, ldx p2 w2, ldx p3 w3]

/-- Lines 0–15: to the arrival, the input's load, the partial's store, the fences around the atom. -/
def mid (w0 w1 w2 w3 : Val) (ls : List Loc) (x : Val) (ls' : List Loc) (m : Nat) (la : List Loc) (u : Val) :
    List (StepOut Loc) :=
  pre w0 w1 w2 w3 ++ [e, e, e, ldx ls x, e, stw ls' m, fa, atm la u, fq]

/-- The parameters loaded: each value and the number its register holds. -/
def Par (w0 w1 w2 w3 : Val) (n0 n1 n2 n3 : Nat) : Prop :=
  Loaded 8 w0 n0 ∧ Loaded 8 w1 n1 ∧ Loaded 8 w2 n2 ∧ Loaded 8 w3 n3

/-- The parameters' registers. -/
def Regs (s : TState Reg) (n0 n1 n2 n3 : Nat) : Prop :=
  s.regs 5 = some n0 ∧ s.regs 6 = some n1 ∧ s.regs 7 = some n2 ∧ s.regs 8 = some n3

/-- CTA `c`'s arrival: the input's bytes and the value read, the partial's bytes, the counter's bytes, what the atom
read and its register's number. -/
def Arr (env : Env Reg Loc) (c n0 n1 n2 : Nat) (ls : List Loc) (x : Val) (m : Nat) (ls' la : List Loc) : Prop :=
  env.bytes (.sp .global) 4 4 (addr n0 c) = some ls ∧ Loaded 4 x m ∧
    env.bytes (.sp .global) 4 4 (addr n1 c) = some ls' ∧ env.bytes (.sp .global) 4 4 (n2 % 2 ^ 64) = some la

/-- One iteration of the sum: the partial's bytes and the value read. -/
structure It where
  inp : List Loc
  x : Val

/-- An iteration's records: the test, the exit branch not taken, the offset, the address, the load, the
`add.rn.f32`, the count, the branch back. -/
def It.recs (it : It) : List (StepOut Loc) := [e, e, e, e, ldx it.inp it.x, e, e, e]

def loopR (xs : List It) : List (StepOut Loc) := xs.flatMap It.recs

/-- Iteration `j` loaded element `j` of the partials at `n1`. -/
def Its (env : Env Reg Loc) (n1 : Nat) (xs : List It) : Prop :=
  ∀ j it, xs[j]? = some it → env.bytes (.sp .global) 4 4 (addr n1 j) = some it.inp

/-- **The running sum**: `+0`, then each iteration's `add.rn.f32` of the sum so far and the word it loaded, a value
PTX gives (`AluOp.gives`). -/
inductive Folds : List It → Nat → Prop
  | nil : Folds [] 0
  | snoc {xs : List It} {f0 m f : Nat} (it : It) : Folds xs f0 → Loaded 4 it.x m → add.gives [f0, m] f = true →
      Folds (xs ++ [it]) f

/-- The comparison with `%nctaid.x - 1`: `setp.ne.s32` of the atom's number and `%nctaid.x + (2^32 - 1)`. -/
def last (k g : Nat) : Nat := AluOp.apply (.setp .ne 32 true) [k, AluOp.apply (.add 32) [g, 4294967295]]

/-- **The code's annotation**, line by line, for the thread whose `%ctaid.x` is `c`, `%tid.x` is `t` and `%nctaid.x`
is `g`. Lines 22–29 are the loop: after the iterations `xs`, `%r6` their count and `%f2` their running sum (`Folds`).
Line 33 is the exited state. -/
def ann (env : Env Reg Loc) (c t g : Nat) : Nat → TState Reg → List (StepOut Loc) → Prop
  | 0, s, rs => rs = [] ∧ s.regs 0 = some t ∧ s.regs 1 = some c ∧ s.regs 2 = some g
  | 1, s, rs => rs = [e] ∧ s.regs 1 = some c ∧ s.regs 2 = some g ∧ s.regs 3 = some t
  | 2, s, rs => rs = [e, e] ∧ s.regs 1 = some c ∧ s.regs 2 = some g ∧
      s.regs 4 = some (if t = 0 then 0 else 1)
  | 3, s, rs => t = 0 ∧ rs = [e, e, e] ∧ s.regs 1 = some c ∧ s.regs 2 = some g
  | 4, s, rs => t = 0 ∧ s.regs 1 = some c ∧ s.regs 2 = some g ∧ ∃ w0 n0, Loaded 8 w0 n0 ∧ s.regs 5 = some n0 ∧
      rs = [e, e, e, ldx p0 w0]
  | 5, s, rs => t = 0 ∧ s.regs 1 = some c ∧ s.regs 2 = some g ∧ ∃ w0 w1 n0 n1, Loaded 8 w0 n0 ∧ Loaded 8 w1 n1 ∧
      s.regs 5 = some n0 ∧ s.regs 6 = some n1 ∧ rs = [e, e, e, ldx p0 w0, ldx p1 w1]
  | 6, s, rs => t = 0 ∧ s.regs 1 = some c ∧ s.regs 2 = some g ∧ ∃ w0 w1 w2 n0 n1 n2, Loaded 8 w0 n0 ∧
      Loaded 8 w1 n1 ∧ Loaded 8 w2 n2 ∧ s.regs 5 = some n0 ∧ s.regs 6 = some n1 ∧ s.regs 7 = some n2 ∧
      rs = [e, e, e, ldx p0 w0, ldx p1 w1, ldx p2 w2]
  | 7, s, rs => t = 0 ∧ s.regs 1 = some c ∧ s.regs 2 = some g ∧ ∃ w0 w1 w2 w3 n0 n1 n2 n3,
      Par w0 w1 w2 w3 n0 n1 n2 n3 ∧ Regs s n0 n1 n2 n3 ∧ rs = pre w0 w1 w2 w3
  | 8, s, rs => t = 0 ∧ s.regs 2 = some g ∧ s.regs 9 = some c ∧ ∃ w0 w1 w2 w3 n0 n1 n2 n3,
      Par w0 w1 w2 w3 n0 n1 n2 n3 ∧ Regs s n0 n1 n2 n3 ∧ rs = pre w0 w1 w2 w3 ++ [e]
  | 9, s, rs => t = 0 ∧ s.regs 2 = some g ∧ s.regs 10 = some (off c) ∧ ∃ w0 w1 w2 w3 n0 n1 n2 n3,
      Par w0 w1 w2 w3 n0 n1 n2 n3 ∧ Regs s n0 n1 n2 n3 ∧ rs = pre w0 w1 w2 w3 ++ [e, e]
  | 10, s, rs => t = 0 ∧ s.regs 2 = some g ∧ s.regs 10 = some (off c) ∧ ∃ w0 w1 w2 w3 n0 n1 n2 n3,
      Par w0 w1 w2 w3 n0 n1 n2 n3 ∧ Regs s n0 n1 n2 n3 ∧ s.regs 11 = some (addr n0 c) ∧
      rs = pre w0 w1 w2 w3 ++ [e, e, e]
  | 11, s, rs => t = 0 ∧ s.regs 2 = some g ∧ s.regs 10 = some (off c) ∧ ∃ w0 w1 w2 w3 n0 n1 n2 n3 ls x m,
      Par w0 w1 w2 w3 n0 n1 n2 n3 ∧ Regs s n0 n1 n2 n3 ∧ env.bytes (.sp .global) 4 4 (addr n0 c) = some ls ∧
      Loaded 4 x m ∧ s.regs 12 = some m ∧ rs = pre w0 w1 w2 w3 ++ [e, e, e, ldx ls x]
  | 12, s, rs => t = 0 ∧ s.regs 2 = some g ∧ ∃ w0 w1 w2 w3 n0 n1 n2 n3 ls x m,
      Par w0 w1 w2 w3 n0 n1 n2 n3 ∧ Regs s n0 n1 n2 n3 ∧ env.bytes (.sp .global) 4 4 (addr n0 c) = some ls ∧
      Loaded 4 x m ∧ s.regs 12 = some m ∧ s.regs 13 = some (addr n1 c) ∧
      rs = pre w0 w1 w2 w3 ++ [e, e, e, ldx ls x, e]
  | 13, s, rs => t = 0 ∧ s.regs 2 = some g ∧ ∃ w0 w1 w2 w3 n0 n1 n2 n3 ls x m ls',
      Par w0 w1 w2 w3 n0 n1 n2 n3 ∧ Regs s n0 n1 n2 n3 ∧ env.bytes (.sp .global) 4 4 (addr n0 c) = some ls ∧
      Loaded 4 x m ∧ env.bytes (.sp .global) 4 4 (addr n1 c) = some ls' ∧
      rs = pre w0 w1 w2 w3 ++ [e, e, e, ldx ls x, e, stw ls' m]
  | 14, s, rs => t = 0 ∧ s.regs 2 = some g ∧ ∃ w0 w1 w2 w3 n0 n1 n2 n3 ls x m ls',
      Par w0 w1 w2 w3 n0 n1 n2 n3 ∧ Regs s n0 n1 n2 n3 ∧ env.bytes (.sp .global) 4 4 (addr n0 c) = some ls ∧
      Loaded 4 x m ∧ env.bytes (.sp .global) 4 4 (addr n1 c) = some ls' ∧
      rs = pre w0 w1 w2 w3 ++ [e, e, e, ldx ls x, e, stw ls' m, fa]
  | 15, s, rs => t = 0 ∧ s.regs 2 = some g ∧ ∃ w0 w1 w2 w3 n0 n1 n2 n3 ls x m ls' la u k,
      Par w0 w1 w2 w3 n0 n1 n2 n3 ∧ Regs s n0 n1 n2 n3 ∧ Arr env c n0 n1 n2 ls x m ls' la ∧ Loaded 4 u k ∧
      s.regs 14 = some k ∧ rs = pre w0 w1 w2 w3 ++ [e, e, e, ldx ls x, e, stw ls' m, fa, atm la u]
  | 16, s, rs => t = 0 ∧ s.regs 2 = some g ∧ ∃ w0 w1 w2 w3 n0 n1 n2 n3 ls x m ls' la u k,
      Par w0 w1 w2 w3 n0 n1 n2 n3 ∧ Regs s n0 n1 n2 n3 ∧ Arr env c n0 n1 n2 ls x m ls' la ∧ Loaded 4 u k ∧
      s.regs 14 = some k ∧ rs = mid w0 w1 w2 w3 ls x ls' m la u
  | 17, s, rs => t = 0 ∧ s.regs 15 = some g ∧ ∃ w0 w1 w2 w3 n0 n1 n2 n3 ls x m ls' la u k,
      Par w0 w1 w2 w3 n0 n1 n2 n3 ∧ Regs s n0 n1 n2 n3 ∧ Arr env c n0 n1 n2 ls x m ls' la ∧ Loaded 4 u k ∧
      s.regs 14 = some k ∧ rs = mid w0 w1 w2 w3 ls x ls' m la u ++ [e]
  | 18, s, rs => t = 0 ∧ s.regs 15 = some g ∧ ∃ w0 w1 w2 w3 n0 n1 n2 n3 ls x m ls' la u k,
      Par w0 w1 w2 w3 n0 n1 n2 n3 ∧ Regs s n0 n1 n2 n3 ∧ Arr env c n0 n1 n2 ls x m ls' la ∧ Loaded 4 u k ∧
      s.regs 14 = some k ∧ s.regs 16 = some (AluOp.apply (.add 32) [g, 4294967295]) ∧
      rs = mid w0 w1 w2 w3 ls x ls' m la u ++ [e, e]
  | 19, s, rs => t = 0 ∧ s.regs 15 = some g ∧ ∃ w0 w1 w2 w3 n0 n1 n2 n3 ls x m ls' la u k,
      Par w0 w1 w2 w3 n0 n1 n2 n3 ∧ Regs s n0 n1 n2 n3 ∧ Arr env c n0 n1 n2 ls x m ls' la ∧ Loaded 4 u k ∧
      s.regs 17 = some (last k g) ∧ rs = mid w0 w1 w2 w3 ls x ls' m la u ++ [e, e, e]
  | 20, s, rs => t = 0 ∧ s.regs 15 = some g ∧ ∃ w0 w1 w2 w3 n0 n1 n2 n3 ls x m ls' la u k,
      Par w0 w1 w2 w3 n0 n1 n2 n3 ∧ Regs s n0 n1 n2 n3 ∧ Arr env c n0 n1 n2 ls x m ls' la ∧ Loaded 4 u k ∧
      last k g = 0 ∧ rs = mid w0 w1 w2 w3 ls x ls' m la u ++ [e, e, e, e]
  | 21, s, rs => t = 0 ∧ s.regs 15 = some g ∧ s.regs 18 = some 0 ∧ ∃ w0 w1 w2 w3 n0 n1 n2 n3 ls x m ls' la u k,
      Par w0 w1 w2 w3 n0 n1 n2 n3 ∧ Regs s n0 n1 n2 n3 ∧ Arr env c n0 n1 n2 ls x m ls' la ∧ Loaded 4 u k ∧
      last k g = 0 ∧ rs = mid w0 w1 w2 w3 ls x ls' m la u ++ [e, e, e, e, e]
  | 22, s, rs => t = 0 ∧ s.regs 15 = some g ∧ ∃ w0 w1 w2 w3 n0 n1 n2 n3 ls x m ls' la u k f xs,
      Par w0 w1 w2 w3 n0 n1 n2 n3 ∧ Regs s n0 n1 n2 n3 ∧ Arr env c n0 n1 n2 ls x m ls' la ∧ Loaded 4 u k ∧
      last k g = 0 ∧ Folds xs f ∧ Its env n1 xs ∧ xs.length ≤ g % 2 ^ 32 ∧ s.regs 18 = some f ∧
      s.regs 19 = some xs.length ∧ rs = mid w0 w1 w2 w3 ls x ls' m la u ++ [e, e, e, e, e, e] ++ loopR xs
  | 23, s, rs => t = 0 ∧ s.regs 15 = some g ∧ ∃ w0 w1 w2 w3 n0 n1 n2 n3 ls x m ls' la u k f xs,
      Par w0 w1 w2 w3 n0 n1 n2 n3 ∧ Regs s n0 n1 n2 n3 ∧ Arr env c n0 n1 n2 ls x m ls' la ∧ Loaded 4 u k ∧
      last k g = 0 ∧ Folds xs f ∧ Its env n1 xs ∧ xs.length ≤ g % 2 ^ 32 ∧ s.regs 18 = some f ∧
      s.regs 19 = some xs.length ∧ s.regs 20 = some (ge xs.length g) ∧
      rs = mid w0 w1 w2 w3 ls x ls' m la u ++ [e, e, e, e, e, e] ++ loopR xs ++ [e]
  | 24, s, rs => t = 0 ∧ s.regs 15 = some g ∧ ∃ w0 w1 w2 w3 n0 n1 n2 n3 ls x m ls' la u k f xs,
      Par w0 w1 w2 w3 n0 n1 n2 n3 ∧ Regs s n0 n1 n2 n3 ∧ Arr env c n0 n1 n2 ls x m ls' la ∧ Loaded 4 u k ∧
      last k g = 0 ∧ Folds xs f ∧ Its env n1 xs ∧ xs.length ≤ g % 2 ^ 32 ∧ s.regs 18 = some f ∧
      s.regs 19 = some xs.length ∧ ge xs.length g = 0 ∧
      rs = mid w0 w1 w2 w3 ls x ls' m la u ++ [e, e, e, e, e, e] ++ loopR xs ++ [e, e]
  | 25, s, rs => t = 0 ∧ s.regs 15 = some g ∧ ∃ w0 w1 w2 w3 n0 n1 n2 n3 ls x m ls' la u k f xs,
      Par w0 w1 w2 w3 n0 n1 n2 n3 ∧ Regs s n0 n1 n2 n3 ∧ Arr env c n0 n1 n2 ls x m ls' la ∧ Loaded 4 u k ∧
      last k g = 0 ∧ Folds xs f ∧ Its env n1 xs ∧ xs.length ≤ g % 2 ^ 32 ∧ s.regs 18 = some f ∧
      s.regs 19 = some xs.length ∧ ge xs.length g = 0 ∧ s.regs 21 = some (off xs.length) ∧
      rs = mid w0 w1 w2 w3 ls x ls' m la u ++ [e, e, e, e, e, e] ++ loopR xs ++ [e, e, e]
  | 26, s, rs => t = 0 ∧ s.regs 15 = some g ∧ ∃ w0 w1 w2 w3 n0 n1 n2 n3 ls x m ls' la u k f xs,
      Par w0 w1 w2 w3 n0 n1 n2 n3 ∧ Regs s n0 n1 n2 n3 ∧ Arr env c n0 n1 n2 ls x m ls' la ∧ Loaded 4 u k ∧
      last k g = 0 ∧ Folds xs f ∧ Its env n1 xs ∧ xs.length ≤ g % 2 ^ 32 ∧ s.regs 18 = some f ∧
      s.regs 19 = some xs.length ∧ ge xs.length g = 0 ∧ s.regs 22 = some (addr n1 xs.length) ∧
      rs = mid w0 w1 w2 w3 ls x ls' m la u ++ [e, e, e, e, e, e] ++ loopR xs ++ [e, e, e, e]
  | 27, s, rs => t = 0 ∧ s.regs 15 = some g ∧ ∃ w0 w1 w2 w3 n0 n1 n2 n3 ls x m ls' la u k f xs ly y q,
      Par w0 w1 w2 w3 n0 n1 n2 n3 ∧ Regs s n0 n1 n2 n3 ∧ Arr env c n0 n1 n2 ls x m ls' la ∧ Loaded 4 u k ∧
      last k g = 0 ∧ Folds xs f ∧ Its env n1 xs ∧ xs.length ≤ g % 2 ^ 32 ∧ s.regs 18 = some f ∧
      s.regs 19 = some xs.length ∧ ge xs.length g = 0 ∧ env.bytes (.sp .global) 4 4 (addr n1 xs.length) = some ly ∧
      Loaded 4 y q ∧ s.regs 23 = some q ∧
      rs = mid w0 w1 w2 w3 ls x ls' m la u ++ [e, e, e, e, e, e] ++ loopR xs ++ [e, e, e, e, ldx ly y]
  | 28, s, rs => t = 0 ∧ s.regs 15 = some g ∧ ∃ w0 w1 w2 w3 n0 n1 n2 n3 ls x m ls' la u k f xs ly y,
      Par w0 w1 w2 w3 n0 n1 n2 n3 ∧ Regs s n0 n1 n2 n3 ∧ Arr env c n0 n1 n2 ls x m ls' la ∧ Loaded 4 u k ∧
      last k g = 0 ∧ Folds (xs ++ [⟨ly, y⟩]) f ∧ Its env n1 (xs ++ [⟨ly, y⟩]) ∧ xs.length < g % 2 ^ 32 ∧
      s.regs 18 = some f ∧ s.regs 19 = some xs.length ∧
      rs = mid w0 w1 w2 w3 ls x ls' m la u ++ [e, e, e, e, e, e] ++ loopR xs ++ [e, e, e, e, ldx ly y, e]
  | 29, s, rs => t = 0 ∧ s.regs 15 = some g ∧ ∃ w0 w1 w2 w3 n0 n1 n2 n3 ls x m ls' la u k f xs ly y,
      Par w0 w1 w2 w3 n0 n1 n2 n3 ∧ Regs s n0 n1 n2 n3 ∧ Arr env c n0 n1 n2 ls x m ls' la ∧ Loaded 4 u k ∧
      last k g = 0 ∧ Folds (xs ++ [⟨ly, y⟩]) f ∧ Its env n1 (xs ++ [⟨ly, y⟩]) ∧ xs.length < g % 2 ^ 32 ∧
      s.regs 18 = some f ∧ s.regs 19 = some (AluOp.apply (.add 32) [xs.length, 1]) ∧
      rs = mid w0 w1 w2 w3 ls x ls' m la u ++ [e, e, e, e, e, e] ++ loopR xs ++ [e, e, e, e, ldx ly y, e, e]
  | 30, s, rs => t = 0 ∧ ∃ w0 w1 w2 w3 n0 n1 n2 n3 ls x m ls' la u k f xs,
      Par w0 w1 w2 w3 n0 n1 n2 n3 ∧ Regs s n0 n1 n2 n3 ∧ Arr env c n0 n1 n2 ls x m ls' la ∧ Loaded 4 u k ∧
      last k g = 0 ∧ Folds xs f ∧ Its env n1 xs ∧ xs.length ≤ g % 2 ^ 32 ∧ ge xs.length g ≠ 0 ∧ s.regs 18 = some f ∧
      rs = mid w0 w1 w2 w3 ls x ls' m la u ++ [e, e, e, e, e, e] ++ loopR xs ++ [e, e]
  | 31, _, rs => (t ≠ 0 ∧ rs = [e, e, e]) ∨
      (t = 0 ∧ ∃ w0 w1 w2 w3 n0 n1 n2 n3 ls x m ls' la u k,
        Par w0 w1 w2 w3 n0 n1 n2 n3 ∧ Arr env c n0 n1 n2 ls x m ls' la ∧ Loaded 4 u k ∧ last k g ≠ 0 ∧
        rs = mid w0 w1 w2 w3 ls x ls' m la u ++ [e, e, e, e]) ∨
      (t = 0 ∧ ∃ w0 w1 w2 w3 n0 n1 n2 n3 ls x m ls' la u k f xs lo,
        Par w0 w1 w2 w3 n0 n1 n2 n3 ∧ Arr env c n0 n1 n2 ls x m ls' la ∧ Loaded 4 u k ∧ last k g = 0 ∧
        Folds xs f ∧ Its env n1 xs ∧ xs.length ≤ g % 2 ^ 32 ∧ ge xs.length g ≠ 0 ∧
        env.bytes (.sp .global) 4 4 (n3 % 2 ^ 64) = some lo ∧
        rs = mid w0 w1 w2 w3 ls x ls' m la u ++ [e, e, e, e, e, e] ++ loopR xs ++ [e, e, stw lo f])
  | 33, _, rs => (t ≠ 0 ∧ rs = [e, e, e, ex]) ∨
      (t = 0 ∧ ∃ w0 w1 w2 w3 n0 n1 n2 n3 ls x m ls' la u k,
        Par w0 w1 w2 w3 n0 n1 n2 n3 ∧ Arr env c n0 n1 n2 ls x m ls' la ∧ Loaded 4 u k ∧ last k g ≠ 0 ∧
        rs = mid w0 w1 w2 w3 ls x ls' m la u ++ [e, e, e, e, ex]) ∨
      (t = 0 ∧ ∃ w0 w1 w2 w3 n0 n1 n2 n3 ls x m ls' la u k f xs lo,
        Par w0 w1 w2 w3 n0 n1 n2 n3 ∧ Arr env c n0 n1 n2 ls x m ls' la ∧ Loaded 4 u k ∧ last k g = 0 ∧
        Folds xs f ∧ Its env n1 xs ∧ xs.length ≤ g % 2 ^ 32 ∧ ge xs.length g ≠ 0 ∧
        env.bytes (.sp .global) 4 4 (n3 % 2 ^ 64) = some lo ∧
        rs = mid w0 w1 w2 w3 ls x ls' m la u ++ [e, e, e, e, e, e] ++ loopR xs ++ [e, e, stw lo f, ex])
  | _, _, _ => False

theorem loopR_snoc (xs : List It) (it : It) : loopR (xs ++ [it]) = loopR xs ++ it.recs := by simp [loopR]

theorem its_snoc {env : Env Reg Loc} {n1 : Nat} {xs : List It} {it : It} (h : Its env n1 xs)
    (hi : env.bytes (.sp .global) 4 4 (addr n1 xs.length) = some it.inp) : Its env n1 (xs ++ [it]) := by
  intro j it' hj
  rcases Nat.lt_or_ge j xs.length with hlt | hge
  · rw [List.getElem?_append_left hlt] at hj; exact h j it' hj
  · rw [List.getElem?_append_right hge] at hj
    obtain ⟨hz, rfl⟩ : j - xs.length = 0 ∧ it = it' := by
      rcases hk : j - xs.length with _ | k <;> simp [hk] at hj; exact ⟨rfl, hj⟩
    obtain rfl : j = xs.length := by omega
    exact hi

@[simp] theorem its_nil {env : Env Reg Loc} {n1 : Nat} : Its env n1 [] := fun _ _ h => by simp at h

theorem loopR_length (xs : List It) : (loopR xs).length = 8 * xs.length := by
  induction xs with
  | nil => rfl
  | cons it xs ih => simp only [loopR, List.flatMap_cons, List.length_append] at ih ⊢; simp [It.recs, ih]; omega

/-- A run of the annotation has at most `29 + 8·2^32` records: the loop runs at most `%nctaid.x`'s low 32 bits times. -/
theorem len_le {env : Env Reg Loc} {c t g : Nat} {s : TState Reg} {rs : List (StepOut Loc)}
    (hA : KAnn 33 (ann env c t g) s rs) :
    rs.length ≤ 29 + 8 * 2 ^ 32 := by
  obtain ⟨-, hle, hA⟩ := hA
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle
  have hg : g % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
  interval_cases k
  all_goals simp only [ann] at hA
  all_goals ((try casesm* _ ∧ _, ∃ _, _, _ ∨ _) <;> subst_vars <;>
    simp only [List.length_append, loopR_length, mid, pre, List.length_cons, List.length_nil] <;> omega)

section Thread

variable {env : Env Reg Loc} {d : KDecoded} {vals : PTX.SReg → Nat} (hk : KEnv env d vals) (hD : d.Is body sregs params)
include hk hD

theorem bytes_p0 : env.bytes (.sp .param) 8 8 (2 ^ 18) = some p0 := hk.bytes_is hD (q := params[0]) (by simp [params])
theorem bytes_p1 : env.bytes (.sp .param) 8 8 (2 ^ 18 * 2) = some p1 :=
  hk.bytes_is hD (q := params[1]) (by simp [params])
theorem bytes_p2 : env.bytes (.sp .param) 8 8 (2 ^ 18 * 3) = some p2 :=
  hk.bytes_is hD (q := params[2]) (by simp [params])
theorem bytes_p3 : env.bytes (.sp .param) 8 8 (2 ^ 18 * 4) = some p3 :=
  hk.bytes_is hD (q := params[3]) (by simp [params])

/-- The annotation's lemmas for `kstep`. -/
macro "lstep" hcode:term:max hpc:term:max hv:term:max : tactic => `(tactic|
  kstep $hcode $hpc $hv [KAnn, ann, Par, Regs, Arr, TState.adv, TState.set, TState.num, TState.val, e, ldx, stw, ex,
    fa, fq, atm, AtomOp.arity, AluOp.arity, body, sregs, pre, mid])

set_option maxHeartbeats 1000000 in
/-- Line 18, `setp.ne.s32 %p2, %r3, %r5`: the comparison with `%nctaid.x - 1` (`last`). -/
theorem step_18 {s s' : TState Reg} {rs : List (StepOut Loc)} {r : StepOut Loc} (hf : s.fault = false) (hpc : s.pc = 18)
    (hA : ann env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.nctaid .x)) 18 s rs) (hv : Valid env s r s') :
    KAnn 33 (ann env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.nctaid .x))) s' (rs ++ [r]) := by
  have hcode := hk.code_is hD
  obtain ⟨rfl, -, rfl⟩ := valid_alu (by rw [hcode, hpc]; rfl) hv
  simp only [ann] at hA
  obtain ⟨h0, h15, w0, w1, w2, w3, n0, n1, n2, n3, ls, x, m, ls', la, u, k, hP, ⟨h5, h6, h7, h8⟩, hR, hu, h14, h16,
    rfl⟩ := hA
  refine ⟨hf, by simp [TState.adv, TState.set, hpc], ?_⟩
  simp only [TState.adv, TState.set, hpc, ann, Regs]
  refine ⟨h0, by simp [h15], w0, w1, w2, w3, n0, n1, n2, n3, ls, x, m, ls', la, u, k, hP,
    ⟨by simp [h5], by simp [h6], by simp [h7], by simp [h8]⟩, hR, hu, ?_, by simp [e]⟩
  simp only [List.map_cons, List.map_nil, num_reg h14, num_reg h16, ↓reduceIte]
  rfl

set_option maxHeartbeats 1000000 in
/-- Line 19, `@%p2 bra`: taken (to the exit) where the atom did not return `%nctaid.x - 1`. -/
theorem step_19 {s s' : TState Reg} {rs : List (StepOut Loc)} {r : StepOut Loc} (hf : s.fault = false) (hpc : s.pc = 19)
    (hA : ann env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.nctaid .x)) 19 s rs) (hv : Valid env s r s') :
    KAnn 33 (ann env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.nctaid .x))) s' (rs ++ [r]) := by
  have hcode := hk.code_is hD
  unfold Valid at hv
  simp only [hcode, hpc, body, sregs] at hv
  simp only [ann] at hA
  obtain ⟨h0, h15, w0, w1, w2, w3, n0, n1, n2, n3, ls, x, m, ls', la, u, k, hP, hRg, hR, hu, h17, rfl⟩ := hA
  rcases post_of_step hv with ⟨hh, c, hb⟩ | ⟨hh, rfl, rfl⟩
  · simp only [Instr.step, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp [Guard.eval, TState.val, h17] at hh
    refine ⟨hf, by simp, ?_⟩
    exact .inr (.inl ⟨h0, w0, w1, w2, w3, n0, n1, n2, n3, ls, x, m, ls', la, u, k, hP, hR, hu, hh, by simp [e]⟩)
  · simp [Guard.eval, TState.val, h17] at hh
    refine ⟨hf, by simp [TState.adv, hpc], ?_⟩
    simp only [TState.adv, hpc, ann]
    exact ⟨h0, h15, w0, w1, w2, w3, n0, n1, n2, n3, ls, x, m, ls', la, u, k, hP, hRg, hR, hu, hh, by simp [e]⟩

set_option maxHeartbeats 1000000 in
/-- Line 21, `mov.u32 %r6, 0`: the loop's start, no iteration done. -/
theorem step_21 {s s' : TState Reg} {rs : List (StepOut Loc)} {r : StepOut Loc} (hf : s.fault = false) (hpc : s.pc = 21)
    (hA : ann env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.nctaid .x)) 21 s rs) (hv : Valid env s r s') :
    KAnn 33 (ann env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.nctaid .x))) s' (rs ++ [r]) := by
  have hcode := hk.code_is hD
  obtain ⟨rfl, -, rfl⟩ := valid_alu (by rw [hcode, hpc]; rfl) hv
  simp only [ann] at hA
  obtain ⟨h0, h15, h18, w0, w1, w2, w3, n0, n1, n2, n3, ls, x, m, ls', la, u, k, hP, ⟨h5, h6, h7, h8⟩, hR, hu, hl,
    rfl⟩ := hA
  refine ⟨hf, by simp [TState.adv, TState.set, hpc], ?_⟩
  simp only [TState.adv, TState.set, hpc, ann, Regs]
  exact ⟨h0, by simp [h15], w0, w1, w2, w3, n0, n1, n2, n3, ls, x, m, ls', la, u, k, 0, [], hP,
    ⟨by simp [h5], by simp [h6], by simp [h7], by simp [h8]⟩, hR, hu, hl, .nil, its_nil, by simp, by simp [h18],
    by simp [TState.num, TState.val], by simp [loopR, e]⟩

set_option maxHeartbeats 1000000 in
/-- Line 27, `add.rn.f32 %f2, %f2, %f3`: a value PTX gives, one more step of the running sum. -/
theorem step_27 {s s' : TState Reg} {rs : List (StepOut Loc)} {r : StepOut Loc} (hf : s.fault = false) (hpc : s.pc = 27)
    (hA : ann env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.nctaid .x)) 27 s rs) (hv : Valid env s r s') :
    KAnn 33 (ann env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.nctaid .x))) s' (rs ++ [r]) := by
  have hcode := hk.code_is hD
  obtain ⟨rfl, f', hf', rfl⟩ := valid_alu_gives (by rw [hcode, hpc]; rfl) hv
  simp only [ann] at hA
  obtain ⟨h0, h15, w0, w1, w2, w3, n0, n1, n2, n3, ls, x, m, ls', la, u, k, f, xs, ly, y, q, hP, ⟨h5, h6, h7, h8⟩,
    hR, hu, hl, hF, hI, hlen, h18, h19, hge, hb, hyq, h23, rfl⟩ := hA
  simp only [List.map, num_reg h18, num_reg h23] at hf'
  have hm : xs.length < 2 ^ 32 := by have := Nat.mod_lt (vals (.nctaid .x)) (show 2 ^ 32 > 0 by decide); omega
  refine ⟨hf, by simp [TState.adv, TState.set, hpc], ?_⟩
  simp only [TState.adv, TState.set, hpc, ann, Regs]
  exact ⟨h0, by simp [h15], w0, w1, w2, w3, n0, n1, n2, n3, ls, x, m, ls', la, u, k, f', xs, ly, y, hP,
    ⟨by simp [h5], by simp [h6], by simp [h7], by simp [h8]⟩, hR, hu, hl, .snoc ⟨ly, y⟩ hF hyq hf',
    its_snoc (it := ⟨ly, y⟩) hI hb, (ge_zero hm).1 hge, by simp, by simp [h19], by simp [e]⟩

set_option maxHeartbeats 1000000 in
/-- Line 29, `bra $L__BB0_2`: back to the test, one more iteration. -/
theorem step_29 {s s' : TState Reg} {rs : List (StepOut Loc)} {r : StepOut Loc} (hf : s.fault = false) (hpc : s.pc = 29)
    (hA : ann env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.nctaid .x)) 29 s rs) (hv : Valid env s r s') :
    KAnn 33 (ann env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.nctaid .x))) s' (rs ++ [r]) := by
  have hcode := hk.code_is hD
  obtain ⟨⟨⟩, hb⟩ := valid_line (by rw [hcode, hpc]; rfl) hv
  simp only [Instr.step, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  simp only [ann] at hA
  obtain ⟨h0, h15, w0, w1, w2, w3, n0, n1, n2, n3, ls, x, m, ls', la, u, k, f, xs, ly, y, hP, hRg, hR, hu, hl, hF,
    hI, hlt, h18, h19, rfl⟩ := hA
  have hm := Nat.mod_lt (vals (.nctaid .x)) (show 2 ^ 32 > 0 by decide)
  have h1 : AluOp.apply (.add 32) [xs.length, 1] = (xs ++ [It.mk ly y]).length := by simp [AluOp.apply]; omega
  exact ⟨hf, by simp, h0, h15, w0, w1, w2, w3, n0, n1, n2, n3, ls, x, m, ls', la, u, k, f, xs ++ [It.mk ly y], hP, hRg,
    hR, hu, hl, hF, hI, by simp; omega, h18, by rw [h19, h1], by simp [loopR_snoc, It.recs, e]⟩

set_option maxHeartbeats 1000000 in
/-- Line 30, `st.global.f32 [%rd4], %f2`: the sum's store to `out`. -/
theorem step_30 {s s' : TState Reg} {rs : List (StepOut Loc)} {r : StepOut Loc} (hf : s.fault = false) (hpc : s.pc = 30)
    (hA : ann env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.nctaid .x)) 30 s rs) (hv : Valid env s r s') :
    KAnn 33 (ann env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.nctaid .x))) s' (rs ++ [r]) := by
  have hcode := hk.code_is hD
  obtain ⟨lo, rfl, hlo, rfl⟩ := valid_st (by rw [hcode, hpc]; rfl) hv
  simp only [ann] at hA
  obtain ⟨h0, w0, w1, w2, w3, n0, n1, n2, n3, ls, x, m, ls', la, u, k, f, xs, hP, ⟨h5, h6, h7, h8⟩, hR, hu, hl, hF,
    hI, hlen, hge, h18, rfl⟩ := hA
  rw [num_disp h8] at hlo
  refine ⟨hf, by simp [TState.adv, hpc], ?_⟩
  simp only [TState.adv, hpc, ann]
  exact .inr (.inr ⟨h0, w0, w1, w2, w3, n0, n1, n2, n3, ls, x, m, ls', la, u, k, f, xs, lo, hP, hR, hu, hl, hF, hI,
    hlen, hge, hlo, by simp [stw, num_reg h18]⟩)

set_option maxHeartbeats 1000000 in
/-- Line 31, `ret`: the exited line. -/
theorem step_31 {s s' : TState Reg} {rs : List (StepOut Loc)} {r : StepOut Loc} (hf : s.fault = false) (hpc : s.pc = 31)
    (hA : ann env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.nctaid .x)) 31 s rs) (hv : Valid env s r s') :
    KAnn 33 (ann env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.nctaid .x))) s' (rs ++ [r]) := by
  have hcode := hk.code_is hD
  obtain ⟨⟨⟩, hb⟩ := valid_line (by rw [hcode, hpc]; rfl) hv
  simp only [Instr.step, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hb
  obtain ⟨rfl, rfl⟩ := hb
  have hlen : env.code.length = 33 := by simp [hcode, body, sregs]
  refine ⟨hf, by simp [hlen], ?_⟩
  simp only [hlen, ann] at hA ⊢
  rcases hA with ⟨h1, rfl⟩ | ⟨h1, w0, w1, w2, w3, n0, n1, n2, n3, ls, x, m, ls', la, u, k, h2, h3, h4, h5, rfl⟩ |
    ⟨h1, w0, w1, w2, w3, n0, n1, n2, n3, ls, x, m, ls', la, u, k, f, xs, lo, h2, h3, h4, h5, h6, h7, h8, h9, h10, rfl⟩
  · exact .inl ⟨h1, rfl⟩
  · exact .inr (.inl ⟨h1, w0, w1, w2, w3, n0, n1, n2, n3, ls, x, m, ls', la, u, k, h2, h3, h4, h5, by simp [ex]⟩)
  · exact .inr (.inr ⟨h1, w0, w1, w2, w3, n0, n1, n2, n3, ls, x, m, ls', la, u, k, f, xs, lo, h2, h3, h4, h5, h6, h7,
      h8, h9, h10, by simp [ex]⟩)

set_option maxHeartbeats 4000000 in
theorem annot_a (ht : vals (.tid .x) < 2 ^ 32) {s s' : TState Reg} {rs : List (StepOut Loc)} {r : StepOut Loc}
    (hf : s.fault = false) (hlo : 0 ≤ s.pc) (hhi : s.pc < 9)
    (hA : ann env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.nctaid .x)) s.pc s rs) (hv : Valid env s r s') :
    KAnn 33 (ann env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.nctaid .x))) s' (rs ++ [r]) := by
  have hcode := hk.code_is hD
  have hp0 := bytes_p0 hk hD
  have hp1 := bytes_p1 hk hD
  have hp2 := bytes_p2 hk hD
  have hp3 := bytes_p3 hk hD
  have hfl := BarHandoff.flag (b := 0) ht (by decide)
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hlo hhi
  interval_cases k
  all_goals first
    | (lstep hcode hpc hv; done)

set_option maxHeartbeats 4000000 in
theorem annot_b {s s' : TState Reg} {rs : List (StepOut Loc)} {r : StepOut Loc}
    (hf : s.fault = false) (hlo : 9 ≤ s.pc) (hhi : s.pc < 15)
    (hA : ann env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.nctaid .x)) s.pc s rs) (hv : Valid env s r s') :
    KAnn 33 (ann env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.nctaid .x))) s' (rs ++ [r]) := by
  have hcode := hk.code_is hD
  have hp0 := bytes_p0 hk hD
  have hp1 := bytes_p1 hk hD
  have hp2 := bytes_p2 hk hD
  have hp3 := bytes_p3 hk hD
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hlo hhi
  interval_cases k
  all_goals first
    | (lstep hcode hpc hv; done)

set_option maxHeartbeats 4000000 in
theorem annot_c {s s' : TState Reg} {rs : List (StepOut Loc)} {r : StepOut Loc}
    (hf : s.fault = false) (hlo : 15 ≤ s.pc) (hhi : s.pc < 21)
    (hA : ann env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.nctaid .x)) s.pc s rs) (hv : Valid env s r s') :
    KAnn 33 (ann env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.nctaid .x))) s' (rs ++ [r]) := by
  have hcode := hk.code_is hD
  have hp0 := bytes_p0 hk hD
  have hp1 := bytes_p1 hk hD
  have hp2 := bytes_p2 hk hD
  have hp3 := bytes_p3 hk hD
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hlo hhi
  interval_cases k
  all_goals first
    | exact step_18 hk hD hf hpc hA hv
    | exact step_19 hk hD hf hpc hA hv
    | (lstep hcode hpc hv; done)

set_option maxHeartbeats 4000000 in
theorem annot_e {s s' : TState Reg} {rs : List (StepOut Loc)} {r : StepOut Loc}
    (hf : s.fault = false) (hlo : 21 ≤ s.pc) (hhi : s.pc < 27)
    (hA : ann env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.nctaid .x)) s.pc s rs) (hv : Valid env s r s') :
    KAnn 33 (ann env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.nctaid .x))) s' (rs ++ [r]) := by
  have hcode := hk.code_is hD
  have hp0 := bytes_p0 hk hD
  have hp1 := bytes_p1 hk hD
  have hp2 := bytes_p2 hk hD
  have hp3 := bytes_p3 hk hD
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hlo hhi
  interval_cases k
  all_goals first
    | exact step_21 hk hD hf hpc hA hv
    | (lstep hcode hpc hv; done)

set_option maxHeartbeats 4000000 in
theorem annot_f {s s' : TState Reg} {rs : List (StepOut Loc)} {r : StepOut Loc}
    (hf : s.fault = false) (hlo : 27 ≤ s.pc) (hhi : s.pc < 34)
    (hA : ann env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.nctaid .x)) s.pc s rs) (hv : Valid env s r s') :
    KAnn 33 (ann env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.nctaid .x))) s' (rs ++ [r]) := by
  have hcode := hk.code_is hD
  have hp0 := bytes_p0 hk hD
  have hp1 := bytes_p1 hk hD
  have hp2 := bytes_p2 hk hD
  have hp3 := bytes_p3 hk hD
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hlo hhi
  interval_cases k
  all_goals first
    | (simp [ann] at hA; done)
    | exact step_27 hk hD hf hpc hA hv
    | exact step_29 hk hD hf hpc hA hv
    | exact step_30 hk hD hf hpc hA hv
    | exact step_31 hk hD hf hpc hA hv
    | (lstep hcode hpc hv; done)

/-- **The annotation holds of every run** (the loop's lines are its history). -/
theorem annot (ht : vals (.tid .x) < 2 ^ 32) : Inv env (KAnn 33 (ann env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.nctaid .x)))) := by
  refine ⟨⟨rfl, by simp [Env.start, hk.entry], by simp [Env.start, hk.entry, ann, sregs, hk.initial_is hD]⟩, ?_⟩
  rintro s rs r s' ⟨hf, hle, hA⟩ hv
  by_cases h1 : s.pc < 9
  · exact annot_a hk hD ht hf (by omega) h1 hA hv
  by_cases h2 : s.pc < 15
  · exact annot_b hk hD hf (by omega) h2 hA hv
  by_cases h3 : s.pc < 21
  · exact annot_c hk hD hf (by omega) h3 hA hv
  by_cases h4 : s.pc < 27
  · exact annot_e hk hD hf (by omega) h4 hA hv
  exact annot_f hk hD hf (by omega) (by omega) hA hv

end Thread



/-! ## The launch -/

/-- **Every thread of a 1-D launch of `G` CTAs** has a property every thread environment of the kernel has at its
`%ctaid.x` and `%tid.x` (both below `2^32`) where its `%nctaid.x` is `G` (`KLaunch.line_th`, with `%nctaid.x`). -/
theorem line_th9 {d : KDecoded} {G B D : Nat} {args : List Nat} {allocs : List Alloc}
    {Q : Env Reg Loc → Nat → Nat → Prop}
    (h : ∀ env vals, KEnv env d vals → vals (.ctaid .x) < 2 ^ 32 → vals (.tid .x) < 2 ^ 32 → vals (.nctaid .x) = G → Q env (vals (.ctaid .x)) (vals (.tid .x)))
    (hG : G < 2 ^ 31) (hB : B ≤ 1024)
    (th : Fin (KLaunch.line G B D args allocs).nctas × Fin (KLaunch.line G B D args allocs).nthreads) :
    Q ((KLaunch.line G B D args allocs).env d th.1 th.2) th.1 th.2 := by
  have h1 : th.1.val < G := by have := th.1.isLt; simpa [KLaunch.nctas, KLaunch.line] using this
  have h2 : th.2.val < B := by have := th.2.isLt; simpa [KLaunch.nthreads, KLaunch.line] using this
  let ℓ := KLaunch.line G B D args allocs
  let env := ℓ.env d th.1 th.2
  let vals := sregOf (ℓ.clusters) ℓ.block ℓ.gridid th.1 env
  have hc : vals (.ctaid .x) = th.1 := Nat.mod_eq_of_lt h1
  have ht : vals (.tid .x) = th.2 := Nat.mod_eq_of_lt h2
  simpa [hc, ht] using h env vals (KLaunch.kenv ℓ d th.1 th.2) (by rw [hc]; omega) (by rw [ht]; omega) rfl

/-- The launches: `G` CTAs of `B` threads, `D` bytes of dynamic shared memory; the input, partials', counter's and
output's pointers. -/
abbrev launch (G B D pin ppart pctr pout : Nat) (allocs : List Alloc) : KLaunch :=
  KLaunch.line G B D [pin, ppart, pctr, pout] allocs

/-- A launch's thread. -/
abbrev Th (G B D pin ppart pctr pout : Nat) (allocs : List Alloc) :=
  Fin (launch G B D pin ppart pctr pout allocs).nctas × Fin (launch G B D pin ppart pctr pout allocs).nthreads

section Launch

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {G B D pin ppart pctr pout : Nat} {allocs : List Alloc}
include hd

/-- **Every thread's annotation**, at its `%ctaid.x`, `%tid.x` and the grid's `G`. -/
theorem th_annot (hG : G < 2 ^ 31) (hB : B ≤ 1024) (th : Th G B D pin ppart pctr pout allocs) :
    Inv ((launch G B D pin ppart pctr pout allocs).env d th.1 th.2)
      (KAnn 33 (ann ((launch G B D pin ppart pctr pout allocs).env d th.1 th.2) th.1 th.2 G)) :=
  line_th9 (Q := fun env c t => Inv env (KAnn 33 (ann env c t G)))
    (fun _ _ hk _ ht h9 => by rw [← h9]; exact annot hk (KDecoded.is_of decoded hd) ht) hG hB th

/-- **A complete run ends at the exited line, 33**, its records one of `ann`'s three at line 33: a thread other than
thread 0 exits; thread 0 of a CTA whose atom did not return `%nctaid.x - 1` exits after it; the last one sums the
partials and stores the sum to `out`. -/
theorem th_end (hG : G < 2 ^ 31) (hB : B ≤ 1024) (th : Th G B D pin ppart pctr pout allocs) {rs : List (StepOut Loc)}
    {s : TState Reg}
    (g : Run ((launch G B D pin ppart pctr pout allocs).env d th.1 th.2)
      ((launch G B D pin ppart pctr pout allocs).env d th.1 th.2).start rs s)
    (hxs : Exited ((launch G B D pin ppart pctr pout allocs).env d th.1 th.2) s) :
    ann ((launch G B D pin ppart pctr pout allocs).env d th.1 th.2) th.1 th.2 G 33 s rs := by
  obtain ⟨-, hle, h⟩ := (th_annot hd hG hB th).run g
  have hlen := line_th9 (G := G) (Q := fun env _ _ => env.code.length = 33)
    (fun _ _ hk _ _ _ => by rw [hk.code_is (KDecoded.is_of decoded hd)]; simp [body, sregs]) hG hB th
  have := List.getElem?_eq_none_iff.1 hxs
  have h36 : s.pc = 33 := by simp only [hlen] at this; omega
  rwa [h36] at h

/-- **No thread's run is longer than `29 + 8·2^32` records**, for every launch of `G < 2^31` CTAs of at most 1024
threads, in every run of the thread stopped anywhere: the loop runs at most `%nctaid.x`'s low 32 bits times. -/
theorem ends (hG : G < 2 ^ 31) (hB : B ≤ 1024) (th : Th G B D pin ppart pctr pout allocs) {rs : List (StepOut Loc)}
    {s : TState Reg}
    (g : Run ((launch G B D pin ppart pctr pout allocs).env d th.1 th.2)
      ((launch G B D pin ppart pctr pout allocs).env d th.1 th.2).start rs s) :
    rs.length ≤ 29 + 8 * 2 ^ 32 :=
  len_le ((th_annot hd hG hB th).run g)

end Launch

#print axioms decoded
#print axioms annot
#print axioms th_end

end Lachesis.LastArriver
