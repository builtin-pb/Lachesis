import Proofs.Small.MbHandoff.Kernel
import Proofs.Kit.Copy

/-!
# An asynchronous bulk copy handed over through an mbarrier, proved from the text for every launch of one CTA with a one-dimensional block of 1 to 1024 threads

The kernel (`text`, `.target sm_90`; `%tid.x` read once, into `%r0`: ptxas reads a special register only in `mov` and
`cvt`, S:46520–46521): thread 0 initializes a shared mbarrier `flag` of count 1; every thread meets at `bar.sync 0`;
thread 0 arrives on `flag` expecting 16 transaction bytes (`mbarrier.arrive.expect_tx`, `.release.cta` by default) and
issues `cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes [slot], [src], 16, [flag]`, the order of
`expect_tx` and the copy `K:fa4-1cta:365-376` has; every thread waits for `flag`'s phase 0 in a
`try_wait.parity` retry loop (`.acquire.cta` by default; one step, `Instr.waitLoop`), loads the word of the 16-byte
`slot` at `4 * (tid % 4)` and stores it to its own word of the output (`dst + 4 * tid`).

**Fences.** Some kernels put `fence.mbarrier_init.release.cluster` after the init (`K:fa4-1cta:185`), some none
(PyTorch's TMA scatter-add kernel, among those studied); the model asks for none here. Every other access of `flag` follows the init
through `bar.sync` (`LemSync.bar_publish`). The copy's completion signal follows it only by D-INIT (`Exec.MbarInitSignal`:
thread 0's init reaches its own issue in program order), a departure looser than PTX, which orders that signal after the
copy's own accesses alone (S:7240–7244); it rests on tests of compiled code on one machine (T1407, T1418, T1462) and is
provisional. Nor does the model ask for a proxy fence between the copy's write and the generic loads: a bulk copy's completion is followed by an implicit
generic-async proxy fence (S:20841–20843, `Exec.Cross`'s bulk arm).

**Proved:** `defined`, `output`, `bounded` (`Facts.lean`), `no_fault` (`Fault.lean`), `no_hang` and
`safe` (`Ends.lean`), and realizability (`Realizable.of_safe`, from `safe`): for every launch `no_fault`
covers, complete runs meeting their instances have an admitted execution, so `output` does not hold of nothing. The
headline is `claim` (`Theorem.lean`, the kernel's claim, `KernelClaim`): `safe` and realizability at every launch the
contract admits; `copies` beside it states `output`.

**On a machine:** the text ran as written on one B300, every checked word the input's (T1505).

This file holds the thread level: the text, its decode (one `native_decide`), the records, one invariant per line
(`ann`, `annot`) and progress (`progress`), for every thread environment of the decode.
-/

namespace Lachesis.CopyHandoff

open Lachesis Lachesis.Front Lachesis.Exec

set_option linter.unusedSectionVars false

/-- The kernel's text. -/
def text : String := ".version 9.0
.target sm_90
.address_size 64

.visible .entry bulk_handoff(.param .u64 src, .param .u64 dst)
{
    .reg .pred %p<3>;
    .reg .b32 %r<6>;
    .reg .b64 %rd<6>;
    .shared .align 8 .b64 flag;
    .shared .align 16 .b8 slot[16];

    ld.param.u64 %rd1, [src];
    ld.param.u64 %rd2, [dst];
    mov.u32 %r0, %tid.x;
    setp.ne.u32 %p1, %r0, 0;
    @!%p1 mbarrier.init.shared::cta.b64 [flag], 1;
    bar.sync 0;
    @%p1 bra WAIT;
    mbarrier.arrive.expect_tx.shared::cta.b64 %rd3, [flag], 16;
    cp.async.bulk.shared::cta.global.mbarrier::complete_tx::bytes [slot], [%rd1], 16, [flag];
WAIT:
    mbarrier.try_wait.parity.shared::cta.b64 %p2, [flag], 0;
    @!%p2 bra WAIT;
    and.b32 %r1, %r0, 3;
    shl.b32 %r2, %r1, 2;
    mov.u32 %r3, slot;
    add.u32 %r4, %r3, %r2;
    ld.shared.u32 %r5, [%r4];
    mul.wide.u32 %rd4, %r0, 4;
    add.s64 %rd5, %rd2, %rd4;
    st.global.u32 [%rd5], %r5;
    ret;
}
"

/-- The code (`%tid.x` in register 0): lines 0 and 1 the parameters' loads (`%rd1`, `%rd2`: registers
1 and 2), line 2 `%tid.x`'s copy (`%r0`: register 3), line 4 thread 0's `mbarrier.init`, line 5 the `bar.sync`, lines 7
and 8 thread 0's arrive and copy, line 9 the wait loop, lines 10–13 the slot word's address (register 10), line 14 its
load (register 11), lines 15–16 the output word's address (register 13), line 17 its store. -/
def body : List (Guard Reg × Instr Reg) :=
  [(none, .ld .weak (.sp .param) 8 [1] (.imm (2 ^ 18))),
   (none, .ld .weak (.sp .param) 8 [2] (.imm (2 ^ 19))),
   (none, .alu .mov 3 [.reg 0]),
   (none, .alu (.setp .ne 32 false) 4 [.reg 3, .imm 0]), (some (4, false), .mbInit (.shared 1024) (.imm 1)),
   (none, .bar (.imm 0) (.imm 0) .sync), (some (4, true), .bra 9),
   (none, .arrive (.strong (.relaxed, .release) .cta) (.sp .shared) 5 (.shared 1024) (.imm 1) (.imm 16)),
   (none, .cpBulk (.sp .shared) (.sp .global) (.shared 1040) (.disp 1 64 0) (.bytes (.imm 16)) (some (.shared 1024)) none false),
   (none, .waitLoop .acquire .cta 6 (.shared 1024) .parity (.imm 0) [] 6 false none),
   (none, .alu (.and 32) 7 [.reg 3, .imm 3]), (none, .alu (.shl 32) 8 [.reg 7, .imm 2]),
   (none, .alu .mov 9 [.shared 1040]), (none, .alu (.add 32) 10 [.reg 9, .reg 8]),
   (none, .ld .weak (.sp .shared) 4 [11] (.disp 10 32 0)),
   (none, .alu (.mulWide 32 false) 12 [.reg 3, .imm 4]), (none, .alu (.add 64) 13 [.reg 2, .reg 12]),
   (none, .st .weak (.sp .global) 4 (.disp 13 64 0) [.reg 11]), (none, .exit), (none, .exit)]

/-- The parameters as the decode places them. -/
def params : List Var :=
  [{ name := "src", space := .param, base := 2 ^ 18, size := 8, align := 8 },
   { name := "dst", space := .param, base := 2 ^ 19, size := 8, align := 8 }]

/-- The parameters' bytes, the mbarrier's, the slot's, and the slot's word `u`, in CTA 0. -/
def p0 : List Loc := (List.range 8).map (.byte "src" none)
def p1 : List Loc := (List.range 8).map (.byte "dst" none)
def f8 : List Loc := (List.range 8).map (.byte "flag" (some (0, none)))
def s16 : List Loc := (List.range 16).map (.byte "slot" (some (0, none)))
def sw (u : Nat) : List Loc := (List.range 4).map fun j => .byte "slot" (some (0, none)) (4 * u + j)

theorem decoded : checkText text body [.tid .x] params = true := by native_decide

/-- The shared variables' bytes, as the decode places them: `flag` 8 bytes at 1024, `slot` 16 at 1040. -/
theorem decoded_s : (decodeKernelText text).toOption.map (fun d =>
    ((d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .shared) 8 1024).isSome,
      (List.range 8).mapM fun j => d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .shared) 1 (1024 + j),
      (d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .shared) 16 1040).isSome,
      (List.range 16).mapM fun j => d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .shared) 1 (1040 + j))) =
    some (true, some f8, true, some s16) := by
  native_decide

/-- Each word of `slot`, at `1040 + 4u`. -/
theorem decoded_w : (decodeKernelText text).toOption.map (fun d =>
    (List.range 4).map fun u => ((d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .shared) 4 (1040 + 4 * u)).isSome,
        (List.range 4).mapM fun j => d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .shared) 1 (1040 + 4 * u + j))) =
    some ((List.range 4).map fun u => (true, some (sw u))) := by
  native_decide

/-- It names no `.extern .shared` array, so it reads no dynamic shared memory (`KDecoded.vars_none`). -/
theorem decoded_ext : (decodeKernelText text).toOption.map (·.ext) = some none := by native_decide

/-- The decode's variables have distinct names (`Warp.param_reads`' premise). -/
theorem names : (decodeKernelText text).toOption.map (fun d => decide (d.V.vars.map (·.name)).Nodup) = some true := by
  native_decide

/-! ## A thread -/

/-- The mbarrier's count. -/
def c1 : MbCount := ⟨1, by decide⟩

/-- The slot word's address, thread `t`'s register 10 in a shared window at `w` (lines 11–14). -/
def saddr (w t : Nat) : Nat :=
  AluOp.apply (.add 32) [w + 1040, AluOp.apply (.shl 32) [AluOp.apply (.and 32) [t, 3], 2]]

/-- The output word's address, thread `t`'s register 13 from the output pointer `q` (lines 16–17). -/
def gaddr (q t : Nat) : Nat := AluOp.apply (.add 64) [q, AluOp.apply (.mulWide 32 false) [t, 4]]

/-- The records: a register-only line's; a load of bytes `ls` (the parameters', the slot word's); thread 0's
`mbarrier.init`; thread 0's arrive expecting 16 bytes; thread 0's copy (its issue, and its unit: the read of the source bytes `ls`, the copy to the slot, the
complete-tx of 16 bytes on `flag`); the wait loop (its relaxed first attempt, then its acquiring wait); the store of
`n` to bytes `ls`; the exit. The `bar.sync`'s at line 5 are `barRec env 0 5` and, its meeting failed, `badRec env 0 5`
(`Phased`). -/
def e : StepOut Loc := ⟨[], []⟩
def ld (ls : List Loc) (v : Val) : StepOut Loc := ⟨[[.acc ⟨ls, .read .weak .ret v⟩]], []⟩
def ini : StepOut Loc := ⟨[[.acc ⟨f8, .fresh c1⟩]], []⟩
def arr (v : Val) : StepOut Loc := ⟨[[.acc ⟨f8, .rmw (.strong (.relaxed, .release) .cta) (.mb 1 16) (some .ret) v⟩]], []⟩
def cp (ls : List Loc) (v w : Val) : StepOut Loc := tileRec ls s16 f8 [] 16 v w
def wt (v w : Val) : StepOut Loc :=
  ⟨[[.acc ⟨f8, .read (.strong .relaxed .cta) (.test (.parity false)) v⟩],
    [.acc ⟨f8, .read (.strong .acquire .cta) (.wait (.parity false)) w⟩]], []⟩
def st (ls : List Loc) (n : Nat) : StepOut Loc := ⟨[[.acc ⟨ls, .write .weak n⟩]], []⟩
def ex : StepOut Loc := ⟨[[.exit]], []⟩

/-- The records before the barrier: the parameters' loads, thread 0's `mbarrier.init`. -/
def pre (t : Nat) (w0 w1 : Val) : List (StepOut Loc) := [ld p0 w0, ld p1 w1, e, e, if t = 0 then ini else e]

/-- Thread 0's records between the barrier and the wait loop: the branch not taken, its arrive and its copy, whose
source is the 16 bytes at the input pointer `q`; another thread's, the branch taken. -/
def Mid (env : Env Reg Loc) (t q : Nat) (M : List (StepOut Loc)) : Prop :=
  (t = 0 ∧ ∃ v ls v' w', env.bytes (.sp .global) 16 16 q = some ls ∧ M = [e, arr v, cp ls v' w']) ∨ (t ≠ 0 ∧ M = [e])

/-- The registers lines 5 on read: `%tid.x`, the two pointers, `%tid.x`'s copy, the predicate. -/
def Regs (s : TState Reg) (t q0 q1 : Nat) : Prop :=
  s.regs 0 = some t ∧ s.regs 1 = some q0 ∧ s.regs 2 = some q1 ∧ s.regs 3 = some t ∧
    s.regs 4 = some (if t = 0 then 0 else 1)

/-- **The code's annotation**, line by line, for the thread whose `%tid.x` is `t`: the records so far and the registers
later lines read. At the barrier's line the thread is before its meeting or after a meeting whose checks failed, where it
stays. Line 21 is the exited state. -/
def ann (env : Env Reg Loc) (t : Nat) : Nat → TState Reg → List (StepOut Loc) → Prop
  | 0, s, rs => s.fault = false ∧ s.meets = 0 ∧ rs = [] ∧ s.regs 0 = some t
  | 1, s, rs => s.fault = false ∧ s.meets = 0 ∧ s.regs 0 = some t ∧
      ∃ w0 q0, Loaded 8 w0 q0 ∧ s.regs 1 = some q0 ∧ rs = [ld p0 w0]
  | 2, s, rs => s.fault = false ∧ s.meets = 0 ∧ s.regs 0 = some t ∧
      ∃ w0 q0 w1 q1, Loaded 8 w0 q0 ∧ Loaded 8 w1 q1 ∧ s.regs 1 = some q0 ∧ s.regs 2 = some q1 ∧
        rs = [ld p0 w0, ld p1 w1]
  | 3, s, rs => s.fault = false ∧ s.meets = 0 ∧ s.regs 0 = some t ∧ s.regs 3 = some t ∧
      ∃ w0 q0 w1 q1, Loaded 8 w0 q0 ∧ Loaded 8 w1 q1 ∧ s.regs 1 = some q0 ∧ s.regs 2 = some q1 ∧
        rs = [ld p0 w0, ld p1 w1, e]
  | 4, s, rs => s.fault = false ∧ s.meets = 0 ∧
      ∃ w0 q0 w1 q1, Loaded 8 w0 q0 ∧ Loaded 8 w1 q1 ∧ Regs s t q0 q1 ∧ rs = [ld p0 w0, ld p1 w1, e, e]
  | 5, s, rs => s.meets = 0 ∧ ∃ w0 q0 w1 q1, Loaded 8 w0 q0 ∧ Loaded 8 w1 q1 ∧ Regs s t q0 q1 ∧
      ((s.fault = false ∧ rs = pre t w0 w1) ∨
       (s.fault = true ∧ ∃ i, (i.all (·.site == 5) && i.all (·.arg == 0)) = false ∧ rs = pre t w0 w1 ++ [badRec env 0 5 i]))
  | 6, s, rs => s.fault = false ∧ ∃ w0 q0 w1 q1, Loaded 8 w0 q0 ∧ Loaded 8 w1 q1 ∧ Regs s t q0 q1 ∧
      ∃ i u0 w0' u w, rs = pre t w0 w1 ++ [barRec env 0 5 i u0 w0' u w]
  | 7, s, rs => s.fault = false ∧ t = 0 ∧ ∃ w0 q0 w1 q1, Loaded 8 w0 q0 ∧ Loaded 8 w1 q1 ∧ Regs s t q0 q1 ∧
      ∃ i u0 w0' u w, rs = pre t w0 w1 ++ [barRec env 0 5 i u0 w0' u w, e]
  | 8, s, rs => s.fault = false ∧ t = 0 ∧ ∃ w0 q0 w1 q1, Loaded 8 w0 q0 ∧ Loaded 8 w1 q1 ∧ Regs s t q0 q1 ∧
      ∃ i u0 w0' u w v, rs = pre t w0 w1 ++ [barRec env 0 5 i u0 w0' u w, e, arr v]
  | 9, s, rs => s.fault = false ∧ ∃ w0 q0 w1 q1, Loaded 8 w0 q0 ∧ Loaded 8 w1 q1 ∧ Regs s t q0 q1 ∧
      ∃ i u0 w0' u w M, Mid env t (q0 % 2 ^ 64) M ∧ rs = pre t w0 w1 ++ barRec env 0 5 i u0 w0' u w :: M
  | 10, s, rs => s.fault = false ∧ ∃ w0 q0 w1 q1, Loaded 8 w0 q0 ∧ Loaded 8 w1 q1 ∧ Regs s t q0 q1 ∧
      ∃ i u0 w0' u w M v w', Mid env t (q0 % 2 ^ 64) M ∧ rs = pre t w0 w1 ++ barRec env 0 5 i u0 w0' u w :: M ++ [wt v w']
  | 11, s, rs => s.fault = false ∧ ∃ w0 q0 w1 q1, Loaded 8 w0 q0 ∧ Loaded 8 w1 q1 ∧ Regs s t q0 q1 ∧
      s.regs 7 = some (AluOp.apply (.and 32) [t, 3]) ∧
      ∃ i u0 w0' u w M v w', Mid env t (q0 % 2 ^ 64) M ∧ rs = pre t w0 w1 ++ barRec env 0 5 i u0 w0' u w :: M ++ [wt v w', e]
  | 12, s, rs => s.fault = false ∧ ∃ w0 q0 w1 q1, Loaded 8 w0 q0 ∧ Loaded 8 w1 q1 ∧ Regs s t q0 q1 ∧
      s.regs 8 = some (AluOp.apply (.shl 32) [AluOp.apply (.and 32) [t, 3], 2]) ∧
      ∃ i u0 w0' u w M v w', Mid env t (q0 % 2 ^ 64) M ∧ rs = pre t w0 w1 ++ barRec env 0 5 i u0 w0' u w :: M ++ [wt v w', e, e]
  | 13, s, rs => s.fault = false ∧ ∃ w0 q0 w1 q1, Loaded 8 w0 q0 ∧ Loaded 8 w1 q1 ∧ Regs s t q0 q1 ∧
      s.regs 8 = some (AluOp.apply (.shl 32) [AluOp.apply (.and 32) [t, 3], 2]) ∧ s.regs 9 = some (env.window + 1040) ∧
      ∃ i u0 w0' u w M v w', Mid env t (q0 % 2 ^ 64) M ∧ rs = pre t w0 w1 ++ barRec env 0 5 i u0 w0' u w :: M ++ [wt v w', e, e, e]
  | 14, s, rs => s.fault = false ∧ ∃ w0 q0 w1 q1, Loaded 8 w0 q0 ∧ Loaded 8 w1 q1 ∧ Regs s t q0 q1 ∧
      s.regs 10 = some (saddr env.window t) ∧
      ∃ i u0 w0' u w M v w', Mid env t (q0 % 2 ^ 64) M ∧ rs = pre t w0 w1 ++ barRec env 0 5 i u0 w0' u w :: M ++ [wt v w', e, e, e, e]
  | 15, s, rs => s.fault = false ∧ ∃ w0 q0 w1 q1, Loaded 8 w0 q0 ∧ Loaded 8 w1 q1 ∧ Regs s t q0 q1 ∧
      ∃ i u0 w0' u w M v w' x n, Mid env t (q0 % 2 ^ 64) M ∧ Loaded 4 x n ∧ s.regs 11 = some n ∧
        rs = pre t w0 w1 ++ barRec env 0 5 i u0 w0' u w :: M ++ [wt v w', e, e, e, e, ld (sw (t % 4)) x]
  | 16, s, rs => s.fault = false ∧ ∃ w0 q0 w1 q1, Loaded 8 w0 q0 ∧ Loaded 8 w1 q1 ∧ Regs s t q0 q1 ∧
      s.regs 12 = some (AluOp.apply (.mulWide 32 false) [t, 4]) ∧
      ∃ i u0 w0' u w M v w' x n, Mid env t (q0 % 2 ^ 64) M ∧ Loaded 4 x n ∧ s.regs 11 = some n ∧
        rs = pre t w0 w1 ++ barRec env 0 5 i u0 w0' u w :: M ++ [wt v w', e, e, e, e, ld (sw (t % 4)) x, e]
  | 17, s, rs => s.fault = false ∧ ∃ w0 q0 w1 q1, Loaded 8 w0 q0 ∧ Loaded 8 w1 q1 ∧ Regs s t q0 q1 ∧
      s.regs 13 = some (gaddr q1 t) ∧
      ∃ i u0 w0' u w M v w' x n, Mid env t (q0 % 2 ^ 64) M ∧ Loaded 4 x n ∧ s.regs 11 = some n ∧
        rs = pre t w0 w1 ++ barRec env 0 5 i u0 w0' u w :: M ++ [wt v w', e, e, e, e, ld (sw (t % 4)) x, e, e]
  | 18, s, rs => s.fault = false ∧ ∃ w0 q0 w1 q1, Loaded 8 w0 q0 ∧ Loaded 8 w1 q1 ∧ Regs s t q0 q1 ∧
      ∃ i u0 w0' u w M v w' x n ls, Mid env t (q0 % 2 ^ 64) M ∧ Loaded 4 x n ∧
        env.bytes (.sp .global) 4 4 (gaddr q1 t % 2 ^ 64) = some ls ∧
        rs = pre t w0 w1 ++ barRec env 0 5 i u0 w0' u w :: M ++ [wt v w', e, e, e, e, ld (sw (t % 4)) x, e, e, st ls (n % 2 ^ 32)]
  | 20, s, rs => s.fault = false ∧ ∃ w0 q0 w1 q1, Loaded 8 w0 q0 ∧ Loaded 8 w1 q1 ∧
      ∃ i u0 w0' u w M v w' x n ls, Mid env t (q0 % 2 ^ 64) M ∧ Loaded 4 x n ∧
        env.bytes (.sp .global) 4 4 (gaddr q1 t % 2 ^ 64) = some ls ∧
        rs = pre t w0 w1 ++ barRec env 0 5 i u0 w0' u w :: M ++
          [wt v w', e, e, e, e, ld (sw (t % 4)) x, e, e, st ls (n % 2 ^ 32), ex]
  | _, _, _ => False

/-- The annotation at the state's line, no line past the exited one. -/
def A (env : Env Reg Loc) (t : Nat) (s : TState Reg) (rs : List (StepOut Loc)) : Prop :=
  s.pc ≤ 20 ∧ ann env t s.pc s rs

/-- Twice the lines left, less one after a failed meeting. -/
def μ (s : TState Reg) : Nat := 2 * (20 - s.pc) + (if s.fault then 0 else 1)

/-- The guard: unsigned `setp.ne` of two numbers below `2^32` is zero exactly where they are equal. -/
theorem flag {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    AluOp.apply (.setp .ne 32 false) [a, b] = if a = b then 0 else 1 := MbHandoff.flag ha hb

/-- An mbarrier count operand's count (`mbCount`, for `mbarrier.init` and `mbarrier.arrive`): the count whose number is
the operand's, stated number first so that the stepping tactics substitute it. -/
theorem mbCount_some {n w : Nat} {h : 0 < w ∧ w < 2 ^ 20} : mbCount n = some ⟨w, h⟩ ↔ w = n := by
  unfold mbCount
  split_ifs with hn
  · simp only [Option.some.injEq, Subtype.mk.injEq]; exact eq_comm
  · simp only [false_iff]; rintro rfl; exact hn h

/-- The arrive's count operand 1 as its update takes it (`Upd.mb`), its number: stated number first, as `mbCount_some`. -/
theorem mbCount_one_val {w : Nat} : (mbCount 1).unattach = some w ↔ w = 1 := by
  rw [show mbCount 1 = some c1 by simp [mbCount, c1]]; simp [c1, eq_comm]

section Thread

variable {env : Env Reg Loc} {d : KDecoded} {vals : PTX.SReg → Nat} (hk : KEnv env d vals)
  (hD : d.Is body [.tid .x] params) (hf8 : env.bytes (.sp .shared) 8 8 (env.window + 1024) = some f8)
  (hs16 : env.bytes (.sp .shared) 16 16 (env.window + 1040) = some s16)
  (hsw : env.bytes (.sp .shared) 4 4 (saddr env.window (vals (.tid .x)) % 2 ^ 32) = some (sw (vals (.tid .x) % 4)))
include hk hD hf8 hs16 hsw

/-- The parameters' bytes. -/
theorem bytes_p : env.bytes (.sp .param) 8 8 (2 ^ 18) = some p0 ∧ env.bytes (.sp .param) 8 8 (2 ^ 19) = some p1 :=
  ⟨hk.bytes_is hD (q := params[0]) (by simp [params]), hk.bytes_is hD (q := params[1]) (by simp [params])⟩

set_option maxHeartbeats 2000000 in
/-- **The annotation holds of every run**, each step lowering the measure. -/
theorem annot (ht : vals (.tid .x) < 2 ^ 32) : Annot env (A env (vals (.tid .x))) μ := by
  have hcode := hk.code_is hD
  obtain ⟨hp0, hp1⟩ := bytes_p hk hD hf8 hs16 hsw
  norm_num at hp0 hp1
  simp only [saddr] at hsw
  refine ⟨⟨by simp [Env.start, hk.entry], by simp [Env.start, hk.entry, ann, hk.initial_is hD]⟩, ?_⟩
  rintro s rs r s' ⟨hle, hA⟩ hv
  have hf := Valid.fault hv
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle
  by_cases h6 : k = 5
  · subst h6
    simp only [ann] at hA
    obtain ⟨hm, w0, q0, w1, q1, hl0, hl1, hR, hA⟩ := hA
    have hrs : rs = pre (vals (.tid .x)) w0 w1 := by
      rcases hA with ⟨-, h⟩ | ⟨h, -⟩
      · exact h
      · simp [hf] at h
    subst hrs
    unfold Valid at hv
    simp only [hcode, hpc] at hv
    have hp := post_of_step hv
    clear hv
    have hb : full.testBit env.lane.val = true := by
      simp only [full, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]; exact env.lane.isLt
    have hid : s.barId env (.imm 0) = some 0 := by simp [TState.barId, TState.num, TState.val]
    simp [Guard.eval, Instr.step, hid, Env.barCount, TState.num, TState.val, meetStep, Instr.mask, full, MeetOk, ArgOk, hb] at hp
    obtain ⟨i, u0, w0', u, w, hp⟩ := hp
    split_ifs at hp with hok
    · simp only [Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      refine ⟨⟨by simp [TState.adv, hpc], ?_⟩, by simp [μ, TState.adv, hpc, hf]⟩
      simp only [ann, TState.adv, hpc, hf, true_and]
      refine ⟨w0, q0, w1, q1, hl0, hl1, by simpa [Regs] using hR, i, u0, w0', u, w, ?_⟩
      simp [barRec, syncEvs, barEvs, meetEv, hm, hpc]
    · simp only [Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      refine ⟨⟨by simp [hpc], ?_⟩, by simp [μ, hpc, hf]⟩
      simp only [ann, hpc, hm, true_and]
      exact ⟨w0, q0, w1, q1, hl0, hl1, hR, .inr ⟨i, by simpa [hpc] using hok, by simp [badRec, meetEv, hm, hpc]⟩⟩
  by_cases h9 : k = 8
  · subst h9
    simp only [ann] at hA
    obtain ⟨-, ht0, w0, q0, w1, q1, hl0, hl1, hR, i, u0, w0', u, w, v, rfl⟩ := hA
    obtain ⟨hr0, hr1, hr2, hr3, hr4⟩ := hR
    unfold Valid at hv
    simp only [hcode, hpc, body, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
      List.getElem?_cons_succ, List.getElem?_cons_zero] at hv
    rcases post_of_step hv with ⟨-, c, hc⟩ | ⟨hg, -, -⟩
    · obtain ⟨ls, ld, lm, v', w', hls, hld, hlm, rfl, rfl⟩ := step_cpBulk hc
      have hq : s.num env (.disp 1 64 0) = q0 % 2 ^ 64 := num_disp hr1
      have h16 : s.num env (.imm 16) % 2 ^ 32 = 16 := by simp [TState.num, TState.val]
      have hs : s.num env (.shared 1040) = env.window + 1040 := by simp [TState.num, TState.val]
      have hm : s.num env (.shared 1024) = env.window + 1024 := by simp [TState.num, TState.val]
      rw [h16, hq] at hls
      rw [h16, hs, hs16] at hld
      rw [hm, hf8] at hlm
      cases hld; cases hlm
      refine ⟨⟨by simp [TState.adv, hpc], ?_⟩, by simp [μ, TState.adv, hpc, hf]⟩
      simp only [ann, TState.adv, hpc, hf, true_and]
      refine ⟨w0, q0, w1, q1, hl0, hl1, ⟨hr0, hr1, hr2, hr3, hr4⟩, i, u0, w0', u, w, [e, arr v, cp ls v' w'],
        .inl ⟨ht0, v, ls, v', w', hls, rfl⟩, ?_⟩
      simp [cp, tileRec, TState.num, TState.val]
    · simp [Guard.eval] at hg
  by_cases h10 : k = 9
  · -- `Mid` kept folded: the wait loop's next state is known only once its step's state is substituted
    subst h10
    kstep hcode hpc hv [A, ann, μ, Regs, TState.adv, TState.set, TState.num, TState.val, e, ld, ini, arr, cp, tileRec,
      wt, st, ex, pre, body, hf, flag ht, c1, mbCount_some, mbCount_one_val, iter, Exits, runBody, saddr, gaddr, Env.dests, Access.signal]
  interval_cases k
  all_goals try (simp [ann] at hA; done)
  all_goals kstep hcode hpc hv [A, ann, μ, Regs, Mid, TState.adv, TState.set, TState.num, TState.val, e, ld, ini, arr,
    cp, tileRec, wt, st, ex, pre, body, hf, flag ht, c1, mbCount_some, mbCount_one_val, iter, Exits, runBody, saddr, gaddr, Env.dests, Access.signal]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 2000 in
/-- **Progress**: at every annotated state not exited a step is valid, its loads reading what `f` picks: at the
barrier's line, where no meeting failed, the meeting of an instance `ins` offering line 5 everywhere (`MeetOk`); at the
copy's line, where the input pointer names 16 bytes, the copy's unit reading `v` and `w`; at the store's line, where
the output word's address names 4 bytes. -/
theorem progress (ht : vals (.tid .x) < 2 ^ 32) (f : List Loc → Val) (ins : Offers) (hins : (ins.all (·.site == 5) = true ∧ ins.all (·.arg == 0) = true))
    (u0 w0 u w v' w' : Val) {s : TState Reg} {rs : List (StepOut Loc)} (hA : A env (vals (.tid .x)) s rs) (hx : ¬Exited env s)
    (h6 : s.pc = 5 → s.fault = false)
    (h9 : s.pc = 8 → (env.bytes (.sp .global) 16 16 (s.num env (.disp 1 64 0))).isSome)
    (h18 : s.pc = 17 → (env.bytes (.sp .global) 4 4 (s.num env (.disp 13 64 0))).isSome) :
    ∃ r s', Valid env s r s' ∧ ReadsBy f r ∧ (s.pc = 5 → r = barRec env 0 5 ins u0 w0 u w) ∧
      (s.pc = 8 → ∃ ls, r = cp ls v' w') := by
  have hcode := hk.code_is hD
  obtain ⟨hp0, hp1⟩ := bytes_p hk hD hf8 hs16 hsw
  norm_num at hp0 hp1
  simp only [saddr] at hsw
  obtain ⟨hle, hA⟩ := hA
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle h6 h9 h18
  by_cases hk6 : k = 5
  · subst hk6
    have hf := h6 rfl
    simp only [ann] at hA
    obtain ⟨hm, -⟩ := hA
    have hb : full.testBit env.lane.val = true := by
      simp only [full, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]; exact env.lane.isLt
    refine ⟨barRec env 0 5 ins u0 w0 u w, { s with meets := s.meets + 1 }.adv, ?_, by simp [ReadsBy, barRec], fun _ => rfl,
      fun h => absurd h (by omega)⟩
    unfold Valid
    simp only [hcode, hpc, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.getElem?_cons_succ,
      List.getElem?_cons_zero, body]
    refine ⟨((ins, u0, w0), u, w), ?_⟩
    simp [step, hf, Guard.eval, TState.num, TState.val, Instr.step, meetStep,
      Instr.mask, full, MeetOk, ArgOk, hb, hins, hpc, barRec, syncEvs, barEvs, meetEv, hm, TState.barId, Env.barCount]
  by_cases hk9 : k = 8
  · subst hk9
    simp only [ann] at hA
    obtain ⟨hf, -, w0, q0, w1, q1, -, -, ⟨-, hr1, -, -, -⟩, -⟩ := hA
    obtain ⟨ls, hls⟩ := Option.isSome_iff_exists.1 (h9 rfl)
    have h16 : s.num env (.imm 16) % 2 ^ 32 = 16 := by simp [TState.num, TState.val]
    have hs : s.num env (.shared 1040) = env.window + 1040 := by simp [TState.num, TState.val]
    have hm : s.num env (.shared 1024) = env.window + 1024 := by simp [TState.num, TState.val]
    have hst := step_cpBulk_some (env := env) (s := s) (dw := .sp .shared) (sw := .sp .global) (dst := .shared 1040)
      (src := .disp 1 64 0) (k := .imm 16)
      (mb := .shared 1024) v' w' (by rw [h16]) (by simp) (by rw [h16]; exact hls) (by rw [h16, hs]; exact hs16)
      (by rw [hm]; exact hf8) (by simp [TState.val, hr1])
    rw [h16] at hst
    refine ⟨cp ls v' w', s.adv, ?_, by simp [ReadsBy, cp, tileRec], fun h => absurd h (by omega), fun _ => ⟨ls, rfl⟩⟩
    unfold Valid
    simp only [hcode, hpc, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.getElem?_cons_succ,
      List.getElem?_cons_zero, body]
    refine ⟨(none, [(v', w')]), ?_⟩
    rw [step_unguarded hf, hst]; rfl
  · interval_cases k
    all_goals try (simp [ann] at hA; done)
    all_goals kprog hcode hpc (fun r => ReadsBy f r ∧ (s.pc = 5 → r = barRec env 0 5 ins u0 w0 u w) ∧
        (s.pc = 8 → ∃ ls, r = cp ls v' w'))
      [A, ann, Exited, Regs, Mid, body, pre, flag ht, c1, mbCount_some, mbCount_one_val, iter, Exits, runBody, TState.set, saddr, gaddr]

end Thread

end Lachesis.CopyHandoff
