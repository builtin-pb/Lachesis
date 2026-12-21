import Proofs.Kit.Kit
import Proofs.Kit.Phase

/-!
# A two-slot mbarrier ring, proved from its text for every launch of a one-dimensional block of one CTA of 2 to 1024 threads whose output pointer names a word per thread inside an allocation, and every number of rounds

The kernel (`text`): thread 0 initializes `full[0..1]` (count 1) and
`empty[0..1]` (count `%ntid.x - 1`); all meet at `bar.sync 0`. Round `r < n` uses slot `r % 2`: thread 0 waits
`empty[r % 2]` at parity `(~(r >> 1)) & 1`, stores `r` to `slot[r % 2]` and arrives on `full[r % 2]`; every other
thread waits `full[r % 2]` at parity `(r >> 1) & 1`, loads the slot, adds it to its sum and arrives on `empty[r % 2]`;
at the end each reader stores its sum through the first argument at its `%tid.x`. Each wait is a retry loop, one step
(`Instr.waitLoop`). Round `r` is use `r / 2` of slot `r % 2`'s `Ring` (`Proofs/Kit/Phase.lean`).

The theorems are about `launch`, `KLaunch.line 1 B 0 [p, n] allocs`: one CTA, a one-dimensional block of `B` threads,
`2 ≤ B ≤ 1024`; `defined`, `no_fault`, `realizable` and `output` also take the output pointer `p` 4-byte aligned with
the `B` words from it inside an allocation (`not_hangs` and `ends` do not). A two-dimensional block is outside them:
each thread whose `%tid.x` is 0 would initialize the mbarriers again (S:29153–29155). The launch's architecture is
`KLaunch`'s default, 103 (`Front/Kernel.lean`), which only `mma` steps read.

The proof uses D-FP (`Model/Event.lean`, `Cond.eval`): for `n ≥ 1`, thread 0's first wait on each slot it uses tests
parity 1 on a fresh mbarrier, which the model answers as complete, where PTX's parity names only the current or the
preceding phase (S:29895–29914); evidence T1411, T772.
-/

namespace Lachesis.RingKernel

open Lachesis Lachesis.Front Lachesis.Exec

set_option linter.unusedSectionVars false

/-- The kernel's text. -/
def text : String := ".version 9.0
.target sm_90
.address_size 64

.visible .entry ring(
	.param .u64 ring_param_0,
	.param .u32 ring_param_1
)
{
	.reg .pred 	%p<4>;
	.reg .b32 	%r<16>;
	.reg .b64 	%rd<5>;
	.shared .align 8 .b8 full[16];
	.shared .align 8 .b8 empty[16];
	.shared .align 8 .b8 slot[16];

	ld.param.u64 	%rd1, [ring_param_0];
	ld.param.u32 	%r1, [ring_param_1];
	mov.u32 	%r2, %ntid.x;
	add.s32 	%r3, %r2, -1;
	mov.u32 	%r4, %tid.x;
	setp.ne.s32 	%p1, %r4, 0;
	@%p1 bra 	$L__BB0_2;
	mbarrier.init.shared.b64 	[full], 1;
	mbarrier.init.shared.b64 	[full+8], 1;
	mbarrier.init.shared.b64 	[empty], %r3;
	mbarrier.init.shared.b64 	[empty+8], %r3;
$L__BB0_2:
	bar.sync 	0;
	mov.u32 	%r5, 0;
	mov.u32 	%r6, 0;
	@%p1 bra 	$L__BB0_6;
$L__BB0_3:
	setp.ge.u32 	%p2, %r5, %r1;
	@%p2 bra 	$L__BB0_9;
	shr.u32 	%r7, %r5, 1;
	not.b32 	%r8, %r7;
	and.b32 	%r9, %r8, 1;
	and.b32 	%r10, %r5, 1;
	shl.b32 	%r11, %r10, 3;
	mov.u32 	%r12, empty;
	add.s32 	%r13, %r12, %r11;
$L__BB0_4:
	mbarrier.try_wait.parity.shared::cta.b64 	%p3, [%r13], %r9;
	@!%p3 bra 	$L__BB0_4;
	mov.u32 	%r12, slot;
	add.s32 	%r14, %r12, %r11;
	st.shared.u32 	[%r14], %r5;
	mov.u32 	%r12, full;
	add.s32 	%r14, %r12, %r11;
	mbarrier.arrive.shared.b64 	%rd2, [%r14];
	add.s32 	%r5, %r5, 1;
	bra 	$L__BB0_3;
$L__BB0_6:
	setp.ge.u32 	%p2, %r5, %r1;
	@%p2 bra 	$L__BB0_8;
	shr.u32 	%r7, %r5, 1;
	and.b32 	%r9, %r7, 1;
	and.b32 	%r10, %r5, 1;
	shl.b32 	%r11, %r10, 3;
	mov.u32 	%r12, full;
	add.s32 	%r13, %r12, %r11;
$L__BB0_7:
	mbarrier.try_wait.parity.shared::cta.b64 	%p3, [%r13], %r9;
	@!%p3 bra 	$L__BB0_7;
	mov.u32 	%r12, slot;
	add.s32 	%r14, %r12, %r11;
	ld.shared.u32 	%r15, [%r14];
	add.s32 	%r6, %r6, %r15;
	mov.u32 	%r12, empty;
	add.s32 	%r14, %r12, %r11;
	mbarrier.arrive.shared.b64 	%rd2, [%r14];
	add.s32 	%r5, %r5, 1;
	bra 	$L__BB0_6;
$L__BB0_8:
	cvta.to.global.u64 	%rd3, %rd1;
	mul.wide.u32 	%rd4, %r4, 4;
	add.s64 	%rd3, %rd3, %rd4;
	st.global.u32 	[%rd3], %r6;
$L__BB0_9:
	ret;
}
"

/-- The code (`%ntid.x` in register 0, `%tid.x` in 1): lines 9–12 thread 0's `mbarrier.init`s,
line 13 the `bar.sync`; the producer's loop at lines 17–34 (its wait 26, store 29, arrive 32), the readers' at 35–52
(wait 43, load 46, arrive 50); the readers' store at 56. -/
def body : List (Guard Reg × Instr Reg) :=
  [(none, .ld .weak (.sp .param) 8 [2] (.imm 262144)), (none, .ld .weak (.sp .param) 4 [3] (.imm 524288)),
   (none, .alu .mov 4 [.reg 0]), (none, .alu (.add 32) 5 [.reg 4, .imm 4294967295]), (none, .alu .mov 6 [.reg 1]),
   (none, .alu (.setp .ne 32 true) 7 [.reg 6, .imm 0]), (some (7, true), .bra 11),
   (none, .mbInit (.shared 1024) (.imm 1)), (none, .mbInit (.shared 1032) (.imm 1)),
   (none, .mbInit (.shared 1040) (.reg 5)), (none, .mbInit (.shared 1048) (.reg 5)), (none, .bar (.imm 0) (.imm 0) .sync),
   (none, .alu .mov 8 [.imm 0]), (none, .alu .mov 9 [.imm 0]), (some (7, true), .bra 33),
   (none, .alu (.setp .ge 32 false) 10 [.reg 8, .reg 3]), (some (10, true), .bra 55),
   (none, .alu (.shr 32 false) 11 [.reg 8, .imm 1]), (none, .alu (.not 32) 12 [.reg 11]),
   (none, .alu (.and 32) 13 [.reg 12, .imm 1]), (none, .alu (.and 32) 14 [.reg 8, .imm 1]),
   (none, .alu (.shl 32) 15 [.reg 14, .imm 3]), (none, .alu .mov 16 [.shared 1040]),
   (none, .alu (.add 32) 17 [.reg 16, .reg 15]),
   (none, .waitLoop .acquire .cta 18 (.disp 17 32 0) .parity (.reg 13) [] 18 false none),
   (none, .alu .mov 16 [.shared 1056]), (none, .alu (.add 32) 19 [.reg 16, .reg 15]),
   (none, .st .weak (.sp .shared) 4 (.disp 19 32 0) [.reg 8]), (none, .alu .mov 16 [.shared 1024]),
   (none, .alu (.add 32) 19 [.reg 16, .reg 15]),
   (none, .arrive (.strong (.relaxed, .release) .cta) (.sp .shared) 20 (.disp 19 32 0) (.imm 1) (.imm 0)),
   (none, .alu (.add 32) 8 [.reg 8, .imm 1]), (none, .bra 15),
   (none, .alu (.setp .ge 32 false) 10 [.reg 8, .reg 3]), (some (10, true), .bra 51),
   (none, .alu (.shr 32 false) 11 [.reg 8, .imm 1]), (none, .alu (.and 32) 13 [.reg 11, .imm 1]),
   (none, .alu (.and 32) 14 [.reg 8, .imm 1]), (none, .alu (.shl 32) 15 [.reg 14, .imm 3]),
   (none, .alu .mov 16 [.shared 1024]), (none, .alu (.add 32) 17 [.reg 16, .reg 15]),
   (none, .waitLoop .acquire .cta 18 (.disp 17 32 0) .parity (.reg 13) [] 18 false none),
   (none, .alu .mov 16 [.shared 1056]), (none, .alu (.add 32) 19 [.reg 16, .reg 15]),
   (none, .ld .weak (.sp .shared) 4 [21] (.disp 19 32 0)), (none, .alu (.add 32) 9 [.reg 9, .reg 21]),
   (none, .alu .mov 16 [.shared 1040]), (none, .alu (.add 32) 19 [.reg 16, .reg 15]),
   (none, .arrive (.strong (.relaxed, .release) .cta) (.sp .shared) 20 (.disp 19 32 0) (.imm 1) (.imm 0)),
   (none, .alu (.add 32) 8 [.reg 8, .imm 1]), (none, .bra 33), (none, .alu .mov 22 [.reg 2]),
   (none, .alu (.mulWide 32 false) 23 [.reg 6, .imm 4]), (none, .alu (.add 64) 22 [.reg 22, .reg 23]),
   (none, .st .weak (.sp .global) 4 (.disp 22 64 0) [.reg 9]), (none, .exit), (none, .exit)]

/-- The parameters: the output pointer and the number of rounds. -/
def params : List Var :=
  [{ name := "ring_param_0", space := .param, base := 262144, size := 8, align := 8 },
   { name := "ring_param_1", space := .param, base := 524288, size := 4, align := 4 }]

/-- The parameters' bytes; word `w` of a shared array (8 bytes from byte `8w`); slot `w`'s four bytes. -/
def p0 : List Loc := (List.range 8).map (.byte "ring_param_0" none)
def p1 : List Loc := (List.range 4).map (.byte "ring_param_1" none)
def mb (nm : String) (w : Nat) : List Loc := (List.range 8).map fun j => .byte nm (some (0, none)) (8 * w + j)
def sl (w : Nat) : List Loc := (List.range 4).map fun j => .byte "slot" (some (0, none)) (8 * w + j)

/-- **The decode, from the text**: the body, the initial `%ntid.x` and `%tid.x`, the parameters and their bytes
(`KDecoded.Is`); and the shared words' bytes in CTA 0. -/
theorem decoded : checkText text body [.ntid .x, .tid .x] params = true := by native_decide
theorem decoded_s : (decodeKernelText text).toOption.map (fun d => [0, 1].map fun w =>
    ([(1024, 8), (1040, 8), (1056, 4)].map fun (a, k) => ((d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .shared) k (a + 8 * w)).isSome,
      (List.range k).mapM fun j => d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .shared) 1 (a + 8 * w + j)))) =
    some ([0, 1].map fun w => [(true, some (mb "full" w)), (true, some (mb "empty" w)), (true, some (sl w))]) := by
  native_decide

/-- It names no `.extern .shared` array, so it reads no dynamic shared memory (`KDecoded.vars_none`). -/
theorem decoded_ext : (decodeKernelText text).toOption.map (·.ext) = some none := by native_decide

/-- The decode's variables have distinct names (`Warp.param_reads`' premise). -/
theorem names : (decodeKernelText text).toOption.map (fun d => decide (d.V.vars.map (·.name)).Nodup) = some true := by
  native_decide

/-! ## A thread -/

/-- The mbarriers' count: `full`'s and every arrive's 1. -/
def c1 : MbCount := ⟨1, by decide⟩

/-- The records: a register-only line's, a parameter's load, an `mbarrier.init`, the `bar.sync`'s (as `MbHandoff`'s, at
line 13) and its failed meeting's, a wait loop (its relaxed first attempt, then its acquiring wait), a slot's store and
load, an arrive, the readers' store, the exit. -/
def e : StepOut Loc := ⟨[], []⟩
def ldP (fp : List Loc) (v : Val) : StepOut Loc := ⟨[[.acc ⟨fp, .read .weak .ret v⟩]], []⟩
def ini (fp : List Loc) (c : MbCount) : StepOut Loc := ⟨[[.acc ⟨fp, .fresh c⟩]], []⟩
def wl (env : Env Reg Loc) : Loc := env.meet 0
def rl (env : Env Reg Loc) : Loc := env.bar 0
def bar (env : Env Reg Loc) (i : Offers) (u0 w0 u w : Val) : StepOut Loc :=
  ⟨[[.meet (wl env) { site := 11, arg := 0 } i, .acc ⟨[wl env], .rmw .weak .rendezvousArrive none u0⟩],
    [.acc ⟨[wl env], .read .weak (.wait (.reached (env.peers))) w0⟩],
    [.acc ⟨[rl env], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 env.ctaSize (weight env)) none u⟩],
    [.acc ⟨[rl env], .read (.strong .acquire .cta) (.wait (.past u.phase)) w⟩]], []⟩
def bad (env : Env Reg Loc) (i : Offers) : StepOut Loc := ⟨[[.meet (wl env) { site := 11, arg := 0 } i]], []⟩
def wt (fp : List Loc) (odd : Bool) (v w : Val) : StepOut Loc :=
  ⟨[[.acc ⟨fp, .read (.strong .relaxed .cta) (.test (.parity odd)) v⟩],
    [.acc ⟨fp, .read (.strong .acquire .cta) (.wait (.parity odd)) w⟩]], []⟩
def stS (fp : List Loc) (n : Nat) : StepOut Loc := ⟨[[.acc ⟨fp, .write .weak n⟩]], []⟩
def arr (fp : List Loc) (v : Val) : StepOut Loc :=
  ⟨[[.acc ⟨fp, .rmw (.strong (.relaxed, .release) .cta) (.mb 1 0) (some .ret) v⟩]], []⟩
def ex : StepOut Loc := ⟨[[.exit]], []⟩

/-- **What a step's record reads, as picked** (`progress`): a load what `f` picks for its bytes, a wait loop's attempt
and wait `vw`, an arrive `va`, the barrier's record `ins`, `u0`, `w0`, `u`, `w`; no failed meeting. -/
def Picks (env : Env Reg Loc) (f : List Loc → Val) (vw : Val × Val) (va : Val) (ins : Offers) (u0 w0 u w : Val)
    (r : StepOut Loc) : Prop :=
  ReadsBy f r ∧ (∀ fp odd v w', r = wt fp odd v w' → v = vw.1 ∧ w' = vw.2) ∧ (∀ fp v, r = arr fp v → v = va) ∧
    (∀ i a b c x, r = bar env i a b c x → i = ins ∧ a = u0 ∧ b = w0 ∧ c = u ∧ x = w) ∧ ∀ i, r ≠ bad env i

/-- The records before the barrier: thread 0's with its four `mbarrier.init`s (`empty`'s of count `c`). -/
def pre (t : Nat) (v0 v1 : Val) (c : MbCount) : List (StepOut Loc) :=
  [ldP p0 v0, ldP p1 v1, e, e, e, e, e] ++
    if t = 0 then [ini (mb "full" 0) c1, ini (mb "full" 1) c1, ini (mb "empty" 0) c, ini (mb "empty" 1) c] else []

/-- **The producer's round `r`** (18 records, lines 17–34): its wait on `empty[r % 2]` for parity `(r / 2) % 2 == 0`
(`x.1`, `x.2.1` its values), its store of `r` to `slot[r % 2]`, its arrive on `full[r % 2]` (returning `x.2.2`). -/
def pR (r : Nat) (x : Val × Val × Val) : List (StepOut Loc) :=
  [e, e, e, e, e, e, e, e, e, wt (mb "empty" (r % 2)) (r / 2 % 2 == 0) x.1 x.2.1, e, e, stS (sl (r % 2)) (r % 2 ^ 32),
   e, e, arr (mb "full" (r % 2)) x.2.2, e, e]

/-- **A reader's round `r`** (18 records, lines 35–52): its wait on `full[r % 2]` for parity `(r / 2) % 2 == 1`, its
load of `slot[r % 2]` (returning `x.2.2.1`, read as the number `x.2.2.2.1`), its arrive on `empty[r % 2]`. -/
def cR (r : Nat) (x : Val × Val × Val × Nat × Val) : List (StepOut Loc) :=
  [e, e, e, e, e, e, e, e, wt (mb "full" (r % 2)) (r / 2 % 2 == 1) x.1 x.2.1, e, e, ldP (sl (r % 2)) x.2.2.1, e, e, e,
   arr (mb "empty" (r % 2)) x.2.2.2.2, e, e]

/-- The rounds so far, round `r` the `r`-th item's. -/
def rounds {α : Type} (f : Nat → α → List (StepOut Loc)) (xs : List α) : List (StepOut Loc) :=
  xs.zipIdx.flatMap fun p => f p.2 p.1

/-- A reader's sum: the numbers its loads read. -/
def sum (ys : List (Val × Val × Val × Nat × Val)) : Nat := (ys.map fun y => y.2.2.2.1).sum

/-- The records up to the loops: before the barrier, the barrier's, lines 14–16. -/
def base (t : Nat) (v0 v1 : Val) (c : MbCount) (env : Env Reg Loc) (i : Offers) (u0 w0 u w : Val) : List (StepOut Loc) :=
  pre t v0 v1 c ++ [bar env i u0 w0 u w, e, e, e]

/-- The registers a producer's line `17 + j` of round `r` reads later (`n` the rounds). -/
def pRegs (n r : Nat) : Nat → TState Reg → Prop
  | 0, s => s.regs 8 = some r
  | 1, s => s.regs 8 = some r ∧ s.regs 10 = some (if n ≤ r then 1 else 0)
  | 2, s => s.regs 8 = some r
  | 3, s => s.regs 8 = some r ∧ s.regs 11 = some (r / 2)
  | 4, s => s.regs 8 = some r ∧ s.regs 12 = some (AluOp.apply (.not 32) [r / 2])
  | 5, s => s.regs 8 = some r ∧ s.regs 13 = some (1 - r / 2 % 2)
  | 6, s => s.regs 8 = some r ∧ s.regs 13 = some (1 - r / 2 % 2) ∧ s.regs 14 = some (r % 2)
  | 7, s => s.regs 8 = some r ∧ s.regs 13 = some (1 - r / 2 % 2) ∧ s.regs 15 = some (8 * (r % 2))
  | 8, s => s.regs 8 = some r ∧ s.regs 13 = some (1 - r / 2 % 2) ∧ s.regs 15 = some (8 * (r % 2)) ∧
      s.regs 16 = some 1040
  | 9, s => s.regs 8 = some r ∧ s.regs 13 = some (1 - r / 2 % 2) ∧ s.regs 15 = some (8 * (r % 2)) ∧
      s.regs 17 = some (1040 + 8 * (r % 2))
  | 10, s => s.regs 8 = some r ∧ s.regs 15 = some (8 * (r % 2))
  | 11, s => s.regs 8 = some r ∧ s.regs 15 = some (8 * (r % 2)) ∧ s.regs 16 = some 1056
  | 12, s => s.regs 8 = some r ∧ s.regs 15 = some (8 * (r % 2)) ∧ s.regs 19 = some (1056 + 8 * (r % 2))
  | 13, s => s.regs 8 = some r ∧ s.regs 15 = some (8 * (r % 2))
  | 14, s => s.regs 8 = some r ∧ s.regs 15 = some (8 * (r % 2)) ∧ s.regs 16 = some 1024
  | 15, s => s.regs 8 = some r ∧ s.regs 19 = some (1024 + 8 * (r % 2))
  | 16, s => s.regs 8 = some r
  | _, s => s.regs 8 = some (r + 1)

/-- The registers a reader's line `35 + j` of round `r` reads later, its sum `m` (before its load's `y` is added). -/
def cRegs (n r m y : Nat) : Nat → TState Reg → Prop
  | 0, s => s.regs 8 = some r ∧ s.regs 9 = some m
  | 1, s => s.regs 8 = some r ∧ s.regs 9 = some m ∧ s.regs 10 = some (if n ≤ r then 1 else 0)
  | 2, s => s.regs 8 = some r ∧ s.regs 9 = some m
  | 3, s => s.regs 8 = some r ∧ s.regs 9 = some m ∧ s.regs 11 = some (r / 2)
  | 4, s => s.regs 8 = some r ∧ s.regs 9 = some m ∧ s.regs 13 = some (r / 2 % 2)
  | 5, s => s.regs 8 = some r ∧ s.regs 9 = some m ∧ s.regs 13 = some (r / 2 % 2) ∧ s.regs 14 = some (r % 2)
  | 6, s => s.regs 8 = some r ∧ s.regs 9 = some m ∧ s.regs 13 = some (r / 2 % 2) ∧
      s.regs 15 = some (8 * (r % 2))
  | 7, s => s.regs 8 = some r ∧ s.regs 9 = some m ∧ s.regs 13 = some (r / 2 % 2) ∧
      s.regs 15 = some (8 * (r % 2)) ∧ s.regs 16 = some 1024
  | 8, s => s.regs 8 = some r ∧ s.regs 9 = some m ∧ s.regs 13 = some (r / 2 % 2) ∧
      s.regs 15 = some (8 * (r % 2)) ∧ s.regs 17 = some (1024 + 8 * (r % 2))
  | 9, s => s.regs 8 = some r ∧ s.regs 9 = some m ∧ s.regs 15 = some (8 * (r % 2))
  | 10, s => s.regs 8 = some r ∧ s.regs 9 = some m ∧ s.regs 15 = some (8 * (r % 2)) ∧ s.regs 16 = some 1056
  | 11, s => s.regs 8 = some r ∧ s.regs 9 = some m ∧ s.regs 15 = some (8 * (r % 2)) ∧
      s.regs 19 = some (1056 + 8 * (r % 2))
  | 12, s => s.regs 8 = some r ∧ s.regs 9 = some m ∧ s.regs 15 = some (8 * (r % 2)) ∧ s.regs 21 = some y
  | 13, s => s.regs 8 = some r ∧ s.regs 9 = some ((m + y) % 2 ^ 32) ∧ s.regs 15 = some (8 * (r % 2)) ∧
      s.regs 21 = some y
  | 14, s => s.regs 8 = some r ∧ s.regs 9 = some ((m + y) % 2 ^ 32) ∧ s.regs 15 = some (8 * (r % 2)) ∧
      s.regs 16 = some 1040 ∧ s.regs 21 = some y
  | 15, s => s.regs 8 = some r ∧ s.regs 9 = some ((m + y) % 2 ^ 32) ∧ s.regs 19 = some (1040 + 8 * (r % 2)) ∧
      s.regs 21 = some y
  | 16, s => s.regs 8 = some r ∧ s.regs 9 = some ((m + y) % 2 ^ 32) ∧ s.regs 21 = some y
  | _, s => s.regs 8 = some (r + 1) ∧ s.regs 9 = some ((m + y) % 2 ^ 32) ∧ s.regs 21 = some y

/-- **A producer's loop line** `17 + j`: the rounds made (`xs`, their number `r` in register 8, no more than `N % 2^32`,
fewer past the test) and round `r`'s first `j` records. -/
def prodL (N : Nat) (bs : List (StepOut Loc)) (xs : List (Val × Val × Val)) (j : Nat) (s : TState Reg)
    (rs : List (StepOut Loc)) : Prop :=
  s.fault = false ∧ s.regs 3 = some N ∧ (if j < 2 then xs.length ≤ N % 2 ^ 32 else xs.length < N % 2 ^ 32) ∧
    pRegs (N % 2 ^ 32) xs.length j s ∧ ∃ x, rs = bs ++ rounds pR xs ++ (pR xs.length x).take j

/-- **A reader's loop line** `35 + j`: the rounds made (`ys`), their loads' numbers read as `Loaded` gives them, its sum
in register 9, and round `r`'s first `j` records (its load's number past line 46). -/
def consL (t q N : Nat) (bs : List (StepOut Loc)) (ys : List (Val × Val × Val × Nat × Val)) (j : Nat) (s : TState Reg)
    (rs : List (StepOut Loc)) : Prop :=
  s.fault = false ∧ t ≠ 0 ∧ s.regs 3 = some N ∧ s.regs 6 = some t ∧ s.regs 2 = some q ∧
    (∀ y ∈ ys, Loaded 4 y.2.2.1 y.2.2.2.1) ∧ (if j < 2 then ys.length ≤ N % 2 ^ 32 else ys.length < N % 2 ^ 32) ∧
    ∃ y, (12 ≤ j → Loaded 4 y.2.2.1 y.2.2.2.1) ∧ cRegs (N % 2 ^ 32) ys.length (sum ys % 2 ^ 32) y.2.2.2.1 j s ∧
      rs = bs ++ rounds cR ys ++ (cR ys.length y).take j

/-- **The code's annotation**, line by line, for the thread whose `%tid.x` is `t` in a CTA of `B` threads, given what
its parameter loads returned (`v0`, `v1`, as numbers `q`, `N`), `empty`'s count `c` and its barrier record's values:
the records so far and the registers later lines read. At the barrier's line the thread is before its meeting or after
a failed one, where it stays. A loop's line `j` of round `r` (`xs`, `ys` the rounds made, `r` their number, below
`N % 2^32` past the test) has round `r`'s first `j` records (`x`, `y` the values of its records); a reader's carries
its sum. Line 59 is the exited state. -/
def ann (t B : Nat) (v0 v1 : Val) (q N : Nat) (c : MbCount) (env : Env Reg Loc) (i : Offers) (u0 w0 u w : Val)
    (xs : List (Val × Val × Val)) (ys : List (Val × Val × Val × Nat × Val)) : Nat → TState Reg → List (StepOut Loc) → Prop
  | 0, s, rs => s.fault = false ∧ s.meets = 0 ∧ rs = [] ∧ s.regs 0 = some B ∧ s.regs 1 = some t
  | 1, s, rs => s.fault = false ∧ s.meets = 0 ∧ rs = [ldP p0 v0] ∧ s.regs 0 = some B ∧
      s.regs 1 = some t ∧ s.regs 2 = some q
  | 2, s, rs => s.fault = false ∧ s.meets = 0 ∧ rs = [ldP p0 v0, ldP p1 v1] ∧
      s.regs 0 = some B ∧ s.regs 1 = some t ∧ s.regs 2 = some q ∧ s.regs 3 = some N
  | 3, s, rs => s.fault = false ∧ s.meets = 0 ∧ rs = [ldP p0 v0, ldP p1 v1, e] ∧
      s.regs 4 = some B ∧ s.regs 1 = some t ∧ s.regs 2 = some q ∧ s.regs 3 = some N
  | 4, s, rs => s.fault = false ∧ s.meets = 0 ∧ rs = [ldP p0 v0, ldP p1 v1, e, e] ∧
      s.regs 5 = some (B - 1) ∧ s.regs 1 = some t ∧ s.regs 2 = some q ∧ s.regs 3 = some N
  | 5, s, rs => s.fault = false ∧ s.meets = 0 ∧ rs = [ldP p0 v0, ldP p1 v1, e, e, e] ∧
      s.regs 5 = some (B - 1) ∧ s.regs 6 = some t ∧ s.regs 2 = some q ∧ s.regs 3 = some N
  | 6, s, rs => s.fault = false ∧ s.meets = 0 ∧ rs = [ldP p0 v0, ldP p1 v1, e, e, e, e] ∧
      s.regs 5 = some (B - 1) ∧ s.regs 6 = some t ∧ s.regs 2 = some q ∧ s.regs 3 = some N ∧
      s.regs 7 = some (if t = 0 then 0 else 1)
  | 7, s, rs => s.fault = false ∧ s.meets = 0 ∧ t = 0 ∧
      rs = [ldP p0 v0, ldP p1 v1, e, e, e, e, e] ∧ s.regs 5 = some (B - 1) ∧ s.regs 6 = some t ∧
      s.regs 2 = some q ∧ s.regs 3 = some N ∧ s.regs 7 = some 0
  | 8, s, rs => s.fault = false ∧ s.meets = 0 ∧ t = 0 ∧
      rs = [ldP p0 v0, ldP p1 v1, e, e, e, e, e, ini (mb "full" 0) c1] ∧ s.regs 5 = some (B - 1) ∧
      s.regs 6 = some t ∧ s.regs 2 = some q ∧ s.regs 3 = some N ∧ s.regs 7 = some 0
  | 9, s, rs => s.fault = false ∧ s.meets = 0 ∧ t = 0 ∧
      rs = [ldP p0 v0, ldP p1 v1, e, e, e, e, e, ini (mb "full" 0) c1, ini (mb "full" 1) c1] ∧
      s.regs 5 = some (B - 1) ∧ s.regs 6 = some t ∧ s.regs 2 = some q ∧ s.regs 3 = some N ∧ s.regs 7 = some 0
  | 10, s, rs => s.fault = false ∧ s.meets = 0 ∧ t = 0 ∧
      rs = [ldP p0 v0, ldP p1 v1, e, e, e, e, e, ini (mb "full" 0) c1, ini (mb "full" 1) c1,
        ini (mb "empty" 0) c] ∧
      s.regs 5 = some (B - 1) ∧ s.regs 6 = some t ∧ s.regs 2 = some q ∧ s.regs 3 = some N ∧ s.regs 7 = some 0
  | 11, s, rs => s.meets = 0 ∧ s.regs 6 = some t ∧ s.regs 2 = some q ∧ s.regs 3 = some N ∧
      s.regs 7 = some (if t = 0 then 0 else 1) ∧
      ((s.fault = false ∧ rs = pre t v0 v1 c) ∨
        (s.fault = true ∧ ∃ i, (i.all (·.site == 11) && i.all (·.arg == 0)) = false ∧ rs = pre t v0 v1 c ++ [bad env i]))
  | 12, s, rs => s.fault = false ∧ s.regs 6 = some t ∧ s.regs 2 = some q ∧ s.regs 3 = some N ∧
      s.regs 7 = some (if t = 0 then 0 else 1) ∧ rs = pre t v0 v1 c ++ [bar env i u0 w0 u w]
  | 13, s, rs => s.fault = false ∧ s.regs 6 = some t ∧ s.regs 2 = some q ∧ s.regs 3 = some N ∧
      s.regs 7 = some (if t = 0 then 0 else 1) ∧ s.regs 8 = some 0 ∧ rs = pre t v0 v1 c ++ [bar env i u0 w0 u w, e]
  | 14, s, rs => s.fault = false ∧ s.regs 6 = some t ∧ s.regs 2 = some q ∧ s.regs 3 = some N ∧
      s.regs 7 = some (if t = 0 then 0 else 1) ∧ s.regs 8 = some 0 ∧ s.regs 9 = some 0 ∧
      rs = pre t v0 v1 c ++ [bar env i u0 w0 u w, e, e]
  | 51, s, rs => s.fault = false ∧ t ≠ 0 ∧ s.regs 6 = some t ∧ s.regs 2 = some q ∧
      ys.length = N % 2 ^ 32 ∧ (∀ y ∈ ys, Loaded 4 y.2.2.1 y.2.2.2.1) ∧ s.regs 9 = some (sum ys % 2 ^ 32) ∧
      rs = base t v0 v1 c env i u0 w0 u w ++ rounds cR ys ++ [e, e]
  | 52, s, rs => s.fault = false ∧ t ≠ 0 ∧ s.regs 6 = some t ∧ s.regs 22 = some q ∧
      ys.length = N % 2 ^ 32 ∧ (∀ y ∈ ys, Loaded 4 y.2.2.1 y.2.2.2.1) ∧ s.regs 9 = some (sum ys % 2 ^ 32) ∧
      rs = base t v0 v1 c env i u0 w0 u w ++ rounds cR ys ++ [e, e, e]
  | 53, s, rs => s.fault = false ∧ t ≠ 0 ∧ s.regs 23 = some (4 * t) ∧ s.regs 22 = some q ∧
      ys.length = N % 2 ^ 32 ∧ (∀ y ∈ ys, Loaded 4 y.2.2.1 y.2.2.2.1) ∧ s.regs 9 = some (sum ys % 2 ^ 32) ∧
      rs = base t v0 v1 c env i u0 w0 u w ++ rounds cR ys ++ [e, e, e, e]
  | 54, s, rs => s.fault = false ∧ t ≠ 0 ∧ s.regs 22 = some ((q + 4 * t) % 2 ^ 64) ∧
      ys.length = N % 2 ^ 32 ∧ (∀ y ∈ ys, Loaded 4 y.2.2.1 y.2.2.2.1) ∧ s.regs 9 = some (sum ys % 2 ^ 32) ∧
      rs = base t v0 v1 c env i u0 w0 u w ++ rounds cR ys ++ [e, e, e, e, e]
  | 55, s, rs => s.fault = false ∧
      ((t = 0 ∧ xs.length = N % 2 ^ 32 ∧ rs = base t v0 v1 c env i u0 w0 u w ++ rounds pR xs ++ [e, e]) ∨
       (t ≠ 0 ∧ ∃ ls, ys.length = N % 2 ^ 32 ∧ (∀ y ∈ ys, Loaded 4 y.2.2.1 y.2.2.2.1) ∧
        env.bytes (.sp .global) 4 4 ((q + 4 * t) % 2 ^ 64) = some ls ∧
        rs = base t v0 v1 c env i u0 w0 u w ++ rounds cR ys ++ [e, e, e, e, e, stS ls (sum ys % 2 ^ 32)]))
  | 57, s, rs => s.fault = false ∧
      ((t = 0 ∧ xs.length = N % 2 ^ 32 ∧ rs = base t v0 v1 c env i u0 w0 u w ++ rounds pR xs ++ [e, e, ex]) ∨
       (t ≠ 0 ∧ ∃ ls, ys.length = N % 2 ^ 32 ∧ (∀ y ∈ ys, Loaded 4 y.2.2.1 y.2.2.2.1) ∧
        env.bytes (.sp .global) 4 4 ((q + 4 * t) % 2 ^ 64) = some ls ∧
        rs = base t v0 v1 c env i u0 w0 u w ++ rounds cR ys ++ [e, e, e, e, e, stS ls (sum ys % 2 ^ 32), ex]))
  | 15, s, rs => prodL N (base t v0 v1 c env i u0 w0 u w) xs 0 s rs ∧ t = 0
  | 16, s, rs => prodL N (base t v0 v1 c env i u0 w0 u w) xs 1 s rs ∧ t = 0
  | 17, s, rs => prodL N (base t v0 v1 c env i u0 w0 u w) xs 2 s rs ∧ t = 0
  | 18, s, rs => prodL N (base t v0 v1 c env i u0 w0 u w) xs 3 s rs ∧ t = 0
  | 19, s, rs => prodL N (base t v0 v1 c env i u0 w0 u w) xs 4 s rs ∧ t = 0
  | 20, s, rs => prodL N (base t v0 v1 c env i u0 w0 u w) xs 5 s rs ∧ t = 0
  | 21, s, rs => prodL N (base t v0 v1 c env i u0 w0 u w) xs 6 s rs ∧ t = 0
  | 22, s, rs => prodL N (base t v0 v1 c env i u0 w0 u w) xs 7 s rs ∧ t = 0
  | 23, s, rs => prodL N (base t v0 v1 c env i u0 w0 u w) xs 8 s rs ∧ t = 0
  | 24, s, rs => prodL N (base t v0 v1 c env i u0 w0 u w) xs 9 s rs ∧ t = 0
  | 25, s, rs => prodL N (base t v0 v1 c env i u0 w0 u w) xs 10 s rs ∧ t = 0
  | 26, s, rs => prodL N (base t v0 v1 c env i u0 w0 u w) xs 11 s rs ∧ t = 0
  | 27, s, rs => prodL N (base t v0 v1 c env i u0 w0 u w) xs 12 s rs ∧ t = 0
  | 28, s, rs => prodL N (base t v0 v1 c env i u0 w0 u w) xs 13 s rs ∧ t = 0
  | 29, s, rs => prodL N (base t v0 v1 c env i u0 w0 u w) xs 14 s rs ∧ t = 0
  | 30, s, rs => prodL N (base t v0 v1 c env i u0 w0 u w) xs 15 s rs ∧ t = 0
  | 31, s, rs => prodL N (base t v0 v1 c env i u0 w0 u w) xs 16 s rs ∧ t = 0
  | 32, s, rs => prodL N (base t v0 v1 c env i u0 w0 u w) xs 17 s rs ∧ t = 0
  | 33, s, rs => consL t q N (base t v0 v1 c env i u0 w0 u w) ys 0 s rs
  | 34, s, rs => consL t q N (base t v0 v1 c env i u0 w0 u w) ys 1 s rs
  | 35, s, rs => consL t q N (base t v0 v1 c env i u0 w0 u w) ys 2 s rs
  | 36, s, rs => consL t q N (base t v0 v1 c env i u0 w0 u w) ys 3 s rs
  | 37, s, rs => consL t q N (base t v0 v1 c env i u0 w0 u w) ys 4 s rs
  | 38, s, rs => consL t q N (base t v0 v1 c env i u0 w0 u w) ys 5 s rs
  | 39, s, rs => consL t q N (base t v0 v1 c env i u0 w0 u w) ys 6 s rs
  | 40, s, rs => consL t q N (base t v0 v1 c env i u0 w0 u w) ys 7 s rs
  | 41, s, rs => consL t q N (base t v0 v1 c env i u0 w0 u w) ys 8 s rs
  | 42, s, rs => consL t q N (base t v0 v1 c env i u0 w0 u w) ys 9 s rs
  | 43, s, rs => consL t q N (base t v0 v1 c env i u0 w0 u w) ys 10 s rs
  | 44, s, rs => consL t q N (base t v0 v1 c env i u0 w0 u w) ys 11 s rs
  | 45, s, rs => consL t q N (base t v0 v1 c env i u0 w0 u w) ys 12 s rs
  | 46, s, rs => consL t q N (base t v0 v1 c env i u0 w0 u w) ys 13 s rs
  | 47, s, rs => consL t q N (base t v0 v1 c env i u0 w0 u w) ys 14 s rs
  | 48, s, rs => consL t q N (base t v0 v1 c env i u0 w0 u w) ys 15 s rs
  | 49, s, rs => consL t q N (base t v0 v1 c env i u0 w0 u w) ys 16 s rs
  | 50, s, rs => consL t q N (base t v0 v1 c env i u0 w0 u w) ys 17 s rs
  | _, _, _ => False

/-- The annotation at the state's line, no line past the exited one, for some values of what the thread reads. -/
def A (t B : Nat) (env : Env Reg Loc) (s : TState Reg) (rs : List (StepOut Loc)) : Prop :=
  s.pc ≤ 57 ∧ ∃ v0 v1 q N c i u0 w0 u w xs ys, Loaded 8 v0 q ∧ Loaded 4 v1 N ∧ mbCount (B - 1) = some c ∧
    ann t B v0 v1 q N c env i u0 w0 u w xs ys s.pc s rs

/-- The measure: before the loops, more than any loop line; in a loop, forty lines a round left and the lines left in
this one (a branch back, its round already counted, above its loop's first line); after, the lines left; less one after
a failed meeting. -/
def μ (s : TState Reg) : Nat :=
  2 * (if s.pc < 15 then 40 * 2 ^ 32 + 100 - s.pc else if s.pc < 51 then
      40 * (2 ^ 32 - (s.regs 8).getD 0) + (if s.pc = 32 then 44 else if s.pc = 50 then 26 else 58 - s.pc)
    else 58 - s.pc) + if s.fault then 0 else 1

/-! ### The lines' arithmetic -/

theorem ap_ne {a : Nat} (ha : a < 2 ^ 32) : AluOp.apply (.setp .ne 32 true) [a, 0] = if a = 0 then 0 else 1 := by
  simp only [AluOp.apply, Nat.mod_eq_of_lt ha, Cmp.on, Cmp.test, toInt, ite_true]
  by_cases h : a = 0
  · subst h; simp
  · rw [ite_eq_right_iff.2 (fun h' => absurd h' h)]; split_ifs <;> simp_all <;> omega

theorem ap_pred {B : Nat} (h1 : 1 ≤ B) (h2 : B < 2 ^ 32) : AluOp.apply (.add 32) [B, 4294967295] = B - 1 := by
  simp only [AluOp.apply]; omega

theorem ap_ge {r N : Nat} (h : r ≤ N % 2 ^ 32) :
    AluOp.apply (.setp .ge 32 false) [r, N] = if N % 2 ^ 32 ≤ r then 1 else 0 := by
  have : r < 2 ^ 32 := lt_of_le_of_lt h (Nat.mod_lt _ (by decide))
  have h4 : r % 4294967296 = r := Nat.mod_eq_of_lt this
  simp only [AluOp.apply, Cmp.on, Cmp.test, h4, Bool.false_eq_true, ite_false]
  by_cases hc : N % 4294967296 ≤ r <;> simp [hc] <;> omega

theorem ap_shr {r N : Nat} (h : r < N % 2 ^ 32) : AluOp.apply (.shr 32 false) [r, 1] = r / 2 := by
  have : r < 2 ^ 32 := lt_trans h (Nat.mod_lt _ (by decide))
  have h4 : r % 4294967296 = r := Nat.mod_eq_of_lt this
  simp [AluOp.apply, h4, Nat.shiftRight_eq_div_pow]

theorem ap_par0 (x : Nat) : AluOp.apply (.and 32) [AluOp.apply (.not 32) [x], 1] = 1 - x % 2 := by
  simp only [AluOp.apply, Nat.and_one_is_mod]
  have h1 := Nat.mod_lt x (show 0 < 2 ^ 32 by decide)
  have h2 : x % 2 ^ 32 % 2 = x % 2 := Nat.mod_mod_of_dvd x (by decide)
  omega

theorem ap_not2 (x : Nat) : AluOp.apply (.not 32) [x] % 2 = 1 - x % 2 := by
  simp only [AluOp.apply]
  have h1 := Nat.mod_lt x (show 0 < 2 ^ 32 by decide)
  have h2 : x % 2 ^ 32 % 2 = x % 2 := Nat.mod_mod_of_dvd x (by decide)
  omega

theorem ap_sum (m y : Nat) : AluOp.apply (.add 32) [m % 4294967296, y] = (m + y) % 4294967296 := by
  simp only [AluOp.apply]; omega

theorem ap_par1 (x : Nat) : AluOp.apply (.and 32) [x, 1] = x % 2 := by
  simp only [AluOp.apply, Nat.and_one_is_mod]; omega

theorem ap_off (x : Nat) : AluOp.apply (.shl 32) [x % 2, 3] = 8 * (x % 2) := by
  have : (3 % 2 ^ 32).min 32 = 3 := by decide
  simp only [AluOp.apply, Nat.shiftLeft_eq, this]; omega

theorem ap_addr {a x : Nat} (h : a ≤ 1056) : AluOp.apply (.add 32) [a, 8 * (x % 2)] = a + 8 * (x % 2) := by
  simp only [AluOp.apply]; omega

/-- A register address `[r+0]` at width `w`: the register's value modulo `2^w` (`Src.disp`), read before a cast is
pushed into the register's value. -/
theorem val_disp (env : Env Reg Loc) (s : TState Reg) (r w : Nat) :
    s.val env (.disp r w 0) = (s.regs r).map (· % 2 ^ w) := by
  simp only [TState.val]; cases s.regs r <;> simp

theorem ap_mod {a x : Nat} (h : a ≤ 1056) : (a + 8 * (x % 2)) % 4294967296 = a + 8 * (x % 2) :=
  Nat.mod_eq_of_lt (by omega)

theorem ap_inc {r N : Nat} (h : r < N % 2 ^ 32) : AluOp.apply (.add 32) [r, 1] = r + 1 := by
  have := Nat.mod_lt N (show 0 < 2 ^ 32 by decide)
  simp only [AluOp.apply]; omega

theorem ap_wide {t : Nat} (ht : t < 2 ^ 32) : AluOp.apply (.mulWide 32 false) [t, 4] = 4 * t := by
  have h4 : t % 4294967296 = t := Nat.mod_eq_of_lt ht
  simp [AluOp.apply, product, ofInt, h4]; omega

theorem odd0 (x : Nat) : Phase.odd .parity (1 - x % 2) = (x % 2 == 0) := by
  simp only [Phase.odd]; rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]

theorem odd1 (x : Nat) : Phase.odd .parity (x % 2) = (x % 2 == 1) := by simp [Phase.odd]

/-- An arbitrary round's word: `w`'s, `w` the round's slot. -/
theorem at_slot {P : Nat → Prop} (h0 : P 0) (h1 : P 1) (r : Nat) : P (r % 2) := by
  rcases Nat.mod_two_eq_zero_or_one r with h | h <;> rw [h] <;> assumption

/-- The rounds so far, one more. -/
theorem rounds_snoc {α : Type} (f : Nat → α → List (StepOut Loc)) (xs : List α) (x : α) :
    rounds f (xs ++ [x]) = rounds f xs ++ f xs.length x := by
  simp [rounds, List.zipIdx_append]

theorem sum_snoc (ys : List (Val × Val × Val × Nat × Val)) (y : Val × Val × Val × Nat × Val) :
    sum (ys ++ [y]) = sum ys + y.2.2.2.1 := by
  simp [sum]

theorem body_length : body.length = 57 := rfl

set_option hygiene false in
/-- **A line's step** (in `annot`'s context, the goal the annotation at the next state): `kstep`'s steps, with the
annotation's definitions and the lines' arithmetic. -/
macro "rcore" : tactic => `(tactic| (
    unfold Valid at hv
    simp only [hcode, hpc, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.getElem?_cons_succ,
      List.getElem?_cons_zero, List.getElem?_nil, body] at hv
    all_goals have hp := post_of_step hv
    all_goals clear hv
    all_goals try simp only [ann, prodL, consL, pRegs, cRegs, TState.adv, TState.set, TState.num, TState.val, iter,
      Exits, runBody, hAlu, ↓val_disp] at hA
    all_goals try casesm* _ ∧ _, ∃ _, _
    all_goals try simp [Guard.eval, TState.val, Instr.step, loadStep, Env.elems_one, List.length_eq_one_iff,
      Option.bind_eq_some_iff, Option.map_eq_some_iff, AluOp.gives, AluOp.unspec, AluOp.arity, ↓val_disp, *] at hp
    all_goals try simp only [ann, prodL, consL, pRegs, cRegs, TState.adv, TState.set, TState.num, TState.val, iter,
      Exits, runBody, hAlu, ↓val_disp] at hp
    all_goals casesm* _ ∨ _, _ ∧ _, ∃ _, _
    all_goals (subst_vars; try simp_all (config := { maxSteps := 4000000 }) [AluOp.apply_mov, ann,
      prodL, consL, pRegs, cRegs, List.take_succ_cons, List.take_zero, μ, TState.adv, TState.set, TState.num,
      TState.val, e, ldP, ini, wt, stS, arr, ex, pre, base, pR, cR, c1, mbCount, iter, Exits, runBody, ap_ge,
      ap_par0, ap_par1, ap_off, ap_addr, ↓val_disp, ap_mod, ap_wide, ap_not2, ap_sum, odd0, odd1, rounds_snoc,
      sum_snoc, hAlu,
      body_length, ap_pred (B := vals (.ntid .x)) (by omega) (by omega)])
    all_goals try aesop
    all_goals try solve_by_elim
    all_goals try omega))

set_option hygiene false in
/-- **A line's step** keeping the values read and the barrier's, with the rounds `xs`, `ys`. -/
macro "rstep " xs:term:max ys:term:max : tactic => `(tactic| (
    suffices hS : s'.pc ≤ 57 ∧ ann (vals (.tid .x)) (vals (.ntid .x)) v0 v1 q N c env i u0 w0 u w $xs $ys s'.pc s' (rs ++ [r]) ∧
        μ s' < μ s from ⟨⟨hS.1, v0, v1, q, N, c, i, u0, w0, u, w, $xs, $ys, hl0, hl1, hc, hS.2.1⟩, hS.2.2⟩
    rcore))

set_option hygiene false in
/-- **A parameter load's step**: the values read are the step's. -/
macro "rstepP" : tactic => `(tactic| (
    suffices hS : s'.pc ≤ 57 ∧ (∃ v0 v1 q N, Loaded 8 v0 q ∧ Loaded 4 v1 N ∧
        ann (vals (.tid .x)) (vals (.ntid .x)) v0 v1 q N c env i u0 w0 u w [] [] s'.pc s' (rs ++ [r])) ∧ μ s' < μ s by
      obtain ⟨h1, ⟨a0, a1, a2, a3, h2, h3, h4⟩, h5⟩ := hS
      exact ⟨⟨h1, a0, a1, a2, a3, c, i, u0, w0, u, w, [], [], h2, h3, hc, h4⟩, h5⟩
    rcore))

section Thread

variable {env : Env Reg Loc} {d : KDecoded} {vals : PTX.SReg → Nat} (hk : KEnv env d vals)
  (hD : d.Is body [.ntid .x, .tid .x] params) (hw : env.window = 0)
  (hF0 : env.bytes (.sp .shared) 8 8 1024 = some (mb "full" 0))
  (hF1 : env.bytes (.sp .shared) 8 8 1032 = some (mb "full" 1))
  (hE0 : env.bytes (.sp .shared) 8 8 1040 = some (mb "empty" 0))
  (hE1 : env.bytes (.sp .shared) 8 8 1048 = some (mb "empty" 1))
  (hS0 : env.bytes (.sp .shared) 4 4 1056 = some (sl 0)) (hS1 : env.bytes (.sp .shared) 4 4 1064 = some (sl 1))
include hk hD hw hF0 hF1 hE0 hE1 hS0 hS1

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
/-- **The annotation holds of every run**, each step lowering the measure. -/
theorem annot (ht : vals (.tid .x) < 2 ^ 32) (hB2 : 2 ≤ vals (.ntid .x)) (hB : vals (.ntid .x) ≤ 1024) :
    Annot env (A (vals (.tid .x)) (vals (.ntid .x)) env) μ := by
  have hcode := hk.code_is hD
  have hp0 : env.bytes (.sp .param) 8 8 262144 = some p0 := hk.bytes_is hD (q := params[0]) (by simp [params])
  have hp1 : env.bytes (.sp .param) 4 4 524288 = some p1 := hk.bytes_is hD (q := params[1]) (by simp [params])
  have hF := at_slot (P := fun w => env.bytes (.sp .shared) 8 8 (1024 + 8 * w) = some (mb "full" w)) hF0 hF1
  have hE := at_slot (P := fun w => env.bytes (.sp .shared) 8 8 (1040 + 8 * w) = some (mb "empty" w)) hE0 hE1
  have hS := at_slot (P := fun w => env.bytes (.sp .shared) 4 4 (1056 + 8 * w) = some (sl w)) hS0 hS1
  have hB1 : (vals (.ntid .x) - 1) % 2 ^ 32 = vals (.ntid .x) - 1 := Nat.mod_eq_of_lt (by omega)
  obtain ⟨c0, hc0⟩ : ∃ c, mbCount (vals (.ntid .x) - 1) = some c := ⟨⟨vals (.ntid .x) - 1, by omega⟩, by simp [mbCount]; omega⟩
  refine ⟨⟨by simp [Env.start, hk.entry], .leftover, .leftover, 0, 0, c0, fun _ => none, .leftover, .leftover,
    .leftover, .leftover, [], [], trivial, trivial, hc0, by simp [Env.start, hk.entry, ann, hk.initial_is hD]⟩, ?_⟩
  clear hc0
  rintro s rs r s' ⟨hle, v0, v1, q, N, c, i, u0, w0, u, w, xs, ys, hl0, hl1, hc, hA⟩ hv
  have hf := Valid.fault hv
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle
  have hAlu := ap_ne ht
  have hinc : ∀ r, r < N % 2 ^ 32 → AluOp.apply (.add 32) [r, 1] = r + 1 := fun r h => ap_inc h
  have hshr : ∀ r, r < N % 2 ^ 32 → AluOp.apply (.shr 32 false) [r, 1] = r / 2 := fun r h => ap_shr h
  clear hD
  by_cases h13 : k = 11
  · subst h13
    simp only [ann] at hA
    obtain ⟨hm, hr6, hr2, hr3, hr7, hA⟩ := hA
    have hrs : rs = pre (vals (.tid .x)) v0 v1 c := by
      rcases hA with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · simp [hf] at h
    subst hrs
    unfold Valid at hv
    simp only [hcode, hpc, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.getElem?_cons_succ,
      List.getElem?_cons_zero, body] at hv
    have hp := post_of_step hv
    clear hv
    have hb : full.testBit env.lane.val = true := by
      simp only [full, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]; exact env.lane.isLt
    have hid : s.barId env (.imm 0) = some 0 := by simp [TState.barId, TState.num, TState.val]
    simp [Guard.eval, Instr.step, hid, Env.barCount, TState.num, TState.val, meetStep, Instr.mask, full, MeetOk, ArgOk, hb] at hp
    obtain ⟨i', u0', w0', u', w', hp⟩ := hp
    split_ifs at hp with hok
    · simp only [Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      refine ⟨⟨by simp [TState.adv, hpc], v0, v1, q, N, c, i', u0', w0', u', w', xs, ys, hl0, hl1, hc,
        ?_⟩, by simp [μ, TState.adv, hpc, hf]⟩
      simp only [ann, TState.adv, hpc, hf, hr6, hr2, hr3, hr7, true_and]
      simp [bar, syncEvs, barEvs, meetEv, wl, rl, hm, hpc]
    · simp only [Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      refine ⟨⟨by simp [hpc], v0, v1, q, N, c, i, u0, w0, u, w, xs, ys, hl0, hl1, hc, ?_⟩, by simp [μ, hpc, hf]⟩
      simp only [ann, hpc, hm, hr6, hr2, hr3, hr7, true_and]
      exact .inr ⟨i', by simpa [hpc] using hok, by simp [bad, meetEv, wl, hm, hpc]⟩
  by_cases h34 : k = 32
  · subst h34
    simp only [ann, prodL] at hA
    obtain ⟨x, hx⟩ := hA.1.2.2.2.2
    rstep (xs ++ [x]) ys
  by_cases h52 : k = 50
  · subst h52
    simp only [ann, consL] at hA
    obtain ⟨y, hy⟩ := hA.2.2.2.2.2.2.2
    rstep xs (ys ++ [y])
  by_cases h16 : k = 14
  · subst h16
    rstep [] []
  by_cases h23 : k = 0 ∨ k = 1
  · rcases h23 with rfl | rfl <;> rstepP
  interval_cases k
  all_goals try (simp [ann] at hA; done)
  all_goals try (first | exact absurd rfl h13 | exact absurd rfl h34 | exact absurd rfl h52 | exact absurd rfl h16 |
    exact absurd (.inl rfl) h23 | exact absurd (.inr rfl) h23)
  all_goals rstep xs ys

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 200000 in
/-- **Progress**: at every annotated state not exited a step is valid, its record reading what is picked (`Picks`):
at the barrier's line, where no meeting failed, the meeting of an instance `ins` offering line 13 everywhere
(`MeetOk`); at the store, where its address names bytes. -/
theorem progress (ht : vals (.tid .x) < 2 ^ 32) (hB2 : 2 ≤ vals (.ntid .x)) (hB : vals (.ntid .x) ≤ 1024) (f : List Loc → Val) (vw : Val × Val)
    (va : Val) (ins : Offers) (hins : (ins.all (·.site == 11) = true ∧ ins.all (·.arg == 0) = true)) (u0 w0 u w : Val) {s : TState Reg}
    {rs : List (StepOut Loc)} (hA : A (vals (.tid .x)) (vals (.ntid .x)) env s rs) (hx : ¬Exited env s) (h13 : s.pc = 11 → s.fault = false)
    (hst : s.pc = 54 → (env.bytes (.sp .global) 4 4 (s.num env (.disp 22 64 0))).isSome) :
    ∃ r s', Valid env s r s' ∧ Picks env f vw va ins u0 w0 u w r := by
  have hcode := hk.code_is hD
  have hp0 : env.bytes (.sp .param) 8 8 262144 = some p0 := hk.bytes_is hD (q := params[0]) (by simp [params])
  have hp1 : env.bytes (.sp .param) 4 4 524288 = some p1 := hk.bytes_is hD (q := params[1]) (by simp [params])
  have hF := at_slot (P := fun w => env.bytes (.sp .shared) 8 8 (1024 + 8 * w) = some (mb "full" w)) hF0 hF1
  have hE := at_slot (P := fun w => env.bytes (.sp .shared) 8 8 (1040 + 8 * w) = some (mb "empty" w)) hE0 hE1
  have hS := at_slot (P := fun w => env.bytes (.sp .shared) 4 4 (1056 + 8 * w) = some (sl w)) hS0 hS1
  have hB1 : (vals (.ntid .x) - 1) % 2 ^ 32 = vals (.ntid .x) - 1 := Nat.mod_eq_of_lt (by omega)
  obtain ⟨hle, v0, v1, q, N, c, i, u0', w0', u', w', xs, ys, hl0, hl1, hc, hA⟩ := hA
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle h13 hst
  have hAlu := ap_ne ht
  have hinc : ∀ r, r < N % 2 ^ 32 → AluOp.apply (.add 32) [r, 1] = r + 1 := fun r h => ap_inc h
  have hshr : ∀ r, r < N % 2 ^ 32 → AluOp.apply (.shr 32 false) [r, 1] = r / 2 := fun r h => ap_shr h
  clear hD
  by_cases hk13 : k = 11
  · subst hk13
    have hf := h13 rfl
    simp only [ann] at hA
    obtain ⟨hm, -⟩ := hA
    have hb : full.testBit env.lane.val = true := by
      simp only [full, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]; exact env.lane.isLt
    refine ⟨bar env ins u0 w0 u w, { s with meets := s.meets + 1 }.adv, ?_, ?_⟩
    swap
    · refine ⟨by simp [ReadsBy, bar], fun fp odd v w' h => by simp [bar, wt] at h, fun fp v h => by simp [bar, arr] at h,
        fun i a b c x h => ?_, fun i h => by simp [bar, bad] at h⟩
      simp only [bar, StepOut.mk.injEq, List.cons.injEq, Ev.meet.injEq, Ev.acc.injEq, Access.mk.injEq, Op.rmw.injEq,
        Op.read.injEq] at h
      tauto
    unfold Valid
    simp only [hcode, hpc, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.getElem?_cons_succ,
      List.getElem?_cons_zero, body]
    refine ⟨((ins, u0, w0), u, w), ?_⟩
    simp [step, hf, Guard.eval, TState.num, TState.val, Instr.step, meetStep,
      Instr.mask, full, MeetOk, ArgOk, hb, hins, hpc, bar, syncEvs, barEvs, meetEv, wl, rl, hm, TState.barId, Env.barCount]
  · interval_cases k
    all_goals try (simp [ann] at hA; done)
    all_goals try (exact absurd rfl hk13)
    all_goals kprog hcode hpc (Picks env f vw va ins u0 w0 u w) [Picks, wt, arr, bad, bar, ann, prodL, consL, pRegs, cRegs,
      Exited, body, pre, base, c1, mbCount,
      iter, Exits, runBody, TState.set, hAlu, ap_ge, ap_par0, ap_par1, ap_off, ap_addr, ↓val_disp, ap_mod, ap_wide,
      odd0, odd1,
      body_length, ap_pred (B := vals (.ntid .x)) (by omega) (by omega)]
    all_goals first
      | omega
      | exact ⟨vw.1, vw.2, fun _ => ⟨fun _ _ _ _ h1 h2 => ⟨h1.symm, h2.symm⟩, fun _ _ _ _ h1 h2 => ⟨h1.symm, h2.symm⟩⟩⟩
      | exact ⟨vw.1, vw.2, fun _ => ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => ⟨rfl, rfl⟩⟩⟩
      | done

end Thread

/-! ## The launch -/

/-- The shared words' bytes, in a thread environment of CTA 0: `full[w]`, `empty[w]`, `slot[w]`. -/
theorem bytes_sh {d : KDecoded} (hd : decodeKernelText text = .ok d) (ℓ : KLaunch) (t w : Nat) (hw : w < 2) :
    (ℓ.env d 0 t).bytes (.sp .shared) 8 8 (1024 + 8 * w) = some (mb "full" w) ∧
    (ℓ.env d 0 t).bytes (.sp .shared) 8 8 (1040 + 8 * w) = some (mb "empty" w) ∧
    (ℓ.env d 0 t).bytes (.sp .shared) 4 4 (1056 + 8 * w) = some (sl w) := by
  have h := decoded_s
  have he := decoded_ext
  rw [hd] at h he
  simp only [Except.toOption, Option.map_some, Option.some.injEq, List.map_cons, List.map_nil, List.cons.injEq,
    Prod.mk.injEq] at h he
  have ht : ∀ (K : Clusters) al n, d.V.locateIn K 0 t (.sp .shared) al n = d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .shared) al n := fun K al n => by
    simp only [Vars.locateIn, Clusters.rank_zero, Vars.locate_shared_tid d.V 0 t 0]
  simp only [Env.bytes, KLaunch.env, Front.threadEnv, KLaunch.locate, KDecoded.vars_none he, ht]
  interval_cases w <;> simp_all

/-- The launches: one CTA of `B` threads, the output pointer `p` and the rounds `n`. -/
abbrev launch (B p n : Nat) (allocs : List Alloc) : KLaunch := KLaunch.line 1 B 0 [p, n] allocs

/-- A launch's thread. -/
abbrev Th (B p n : Nat) (allocs : List Alloc) := Fin (launch B p n allocs).nctas × Fin (launch B p n allocs).nthreads

section Launch

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {B p n : Nat} {allocs : List Alloc}
include hd

omit hd in
/-- A launch's thread is CTA 0's. -/
theorem th_cta (th : Th B p n allocs) : (th.1 : Nat) = 0 := by
  have := th.1.isLt; simp [KLaunch.nctas, KLaunch.line] at this; omega

omit hd in
/-- A launch thread's `%tid.x` and `%ntid.x`. -/
theorem th_vals (th : Th B p n allocs) :
    let ℓ := launch B p n allocs
    let vals := sregOf (ℓ.clusters) ℓ.block ℓ.gridid th.1 (ℓ.env d th.1 th.2)
    vals (.tid .x) = th.2 ∧ vals (.ntid .x) = B := by
  have ht : (th.2 : Nat) < B := by have := th.2.isLt; simpa [KLaunch.nthreads, KLaunch.line] using this
  exact ⟨Nat.mod_eq_of_lt ht, rfl⟩

/-- **Every thread's annotation**, at its `%tid.x`, for every block size from 2 to 1024 and every argument. -/
theorem th_annot (hB2 : 2 ≤ B) (hB : B ≤ 1024) (th : Th B p n allocs) :
    Annot ((launch B p n allocs).env d th.1 th.2) (A th.2 B ((launch B p n allocs).env d th.1 th.2)) μ := by
  rw [th_cta th]
  obtain ⟨h0, h3⟩ := th_vals (d := d) th
  rw [th_cta th] at h0 h3
  have h2 : (th.2 : Nat) < B := by have := th.2.isLt; simpa [KLaunch.nthreads, KLaunch.line] using this
  have hs := bytes_sh hd (launch B p n allocs) th.2
  have := annot (KLaunch.kenv (launch B p n allocs) d 0 th.2) (KDecoded.is_of decoded hd) (by simp [KLaunch.env, Front.threadEnv])
    (by simpa using (hs 0 (by decide)).1) (by simpa using (hs 1 (by decide)).1)
    (by simpa using (hs 0 (by decide)).2.1) (by simpa using (hs 1 (by decide)).2.1)
    (by simpa using (hs 0 (by decide)).2.2) (by simpa using (hs 1 (by decide)).2.2)
    (by rw [h0]; omega) (by rw [h3]; omega) (by rw [h3]; omega)
  rwa [h0, h3] at this

/-- **Every thread's progress**, at its `%tid.x` (`progress`). -/
theorem th_progress (hB2 : 2 ≤ B) (hB : B ≤ 1024) (th : Th B p n allocs) (f : List Loc → Val) (vw : Val × Val)
    (va : Val) (ins : Offers) (hins : (ins.all (·.site == 11) = true ∧ ins.all (·.arg == 0) = true)) (u0 w0 u w : Val) {s : TState Reg}
    {rs : List (StepOut Loc)}
    (hA : A th.2 B ((launch B p n allocs).env d th.1 th.2) s rs)
    (hx : ¬Exited ((launch B p n allocs).env d th.1 th.2) s) (h13 : s.pc = 11 → s.fault = false)
    (hst : s.pc = 54 → (((launch B p n allocs).env d th.1 th.2).bytes (.sp .global) 4 4
      (s.num ((launch B p n allocs).env d th.1 th.2) (.disp 22 64 0))).isSome) :
    ∃ r s', Valid ((launch B p n allocs).env d th.1 th.2) s r s' ∧
      Picks ((launch B p n allocs).env d th.1 th.2) f vw va ins u0 w0 u w r := by
  rw [th_cta th] at hA hx hst ⊢
  obtain ⟨h0, h3⟩ := th_vals (d := d) th
  rw [th_cta th] at h0 h3
  have h2 : (th.2 : Nat) < B := by have := th.2.isLt; simpa [KLaunch.nthreads, KLaunch.line] using this
  have hs := bytes_sh hd (launch B p n allocs) th.2
  exact progress (KLaunch.kenv (launch B p n allocs) d 0 th.2) (KDecoded.is_of decoded hd) (by simp [KLaunch.env, Front.threadEnv])
    (by simpa using (hs 0 (by decide)).1) (by simpa using (hs 1 (by decide)).1)
    (by simpa using (hs 0 (by decide)).2.1) (by simpa using (hs 1 (by decide)).2.1)
    (by simpa using (hs 0 (by decide)).2.2) (by simpa using (hs 1 (by decide)).2.2)
    (by rw [h0]; omega) (by rw [h3]; omega) (by rw [h3]; omega) f vw va ins hins u0 w0 u w (by rwa [h0, h3]) hx h13 hst

/-- **No thread's run is longer than `μ` at the start**, for every launch of a one-dimensional block of one CTA of 2 to 1024 threads and every
argument: a bound on length (that a thread not exited can step is `progress`'s). -/
theorem ends (hB2 : 2 ≤ B) (hB : B ≤ 1024) (th : Th B p n allocs) {rs : List (StepOut Loc)} {s : TState Reg}
    (g : Run ((launch B p n allocs).env d th.1 th.2) ((launch B p n allocs).env d th.1 th.2).start rs s) :
    rs.length ≤ 2 * (40 * 2 ^ 32 + 100) + 1 := by
  have := (th_annot hd hB2 hB th).bound g
  have h0 : ((launch B p n allocs).env d th.1 th.2).start.fault = false := rfl
  simp only [μ, KLaunch.start_pc, h0, Bool.false_eq_true, ite_false] at this
  simpa using this

end Launch

end Lachesis.RingKernel
