import Proofs.Kit.Phased
import Proofs.Kit.Commit

/-!
# A Blackwell matrix multiply handed over through `tcgen05.commit`, from its text

The kernel (`text`, `.target sm_103a`, the B300's: code for `sm_100a` does not run there, S:47985–47989; two warps,
one CTA of 64 threads): warp 0 allocates 32 columns of Tensor Memory (`tcgen05.alloc`, the address to the shared word
`taddr`), each of its lanes stores the fill word, the kernel's second parameter, to its word of a 128-byte shared block
`tile` and passes `fence.proxy.async.shared::cta`, and lane 0 initializes the mbarrier `full` of count 1; the CTA meets
at `bar.sync 0` and every thread reads the address. Thread 32 passes `tcgen05.fence::after_thread_sync`, issues one
`tcgen05.mma` of M = 128, N = 8, K = 16, `.kind::f16` with an `.f32` accumulator, whose two shared-memory descriptors
(start `tile`, leading and stride offsets 0, no swizzle) read row `r` of A and column `r` of B from the block's bytes
`16·(r mod 8)` to `16·(r mod 8) + 15`, each twice (elements `k` and `k + 8` the same bytes), so every element is a half
of the fill word, and commits it onto `full`. Warp 0 waits for `full`'s phase 0 in a `try_wait.parity` loop (default
`.acquire`), passes the after-fence, loads its lane's row of D, column 0 (`tcgen05.ld.32x32b.x1`, `tcgen05.wait::ld`),
stores it to word `lane` of the kernel's first parameter's array, passes `tcgen05.fence::before_thread_sync`, meets the
CTA at `bar.sync 0` again (warp 1 meets it there), passes the after-fence and frees the columns.

This file holds the thread level: the text, its decode (one `native_decide`), the records, one invariant per line
(`ann`, `annot`) for every thread environment of the decode, and the launch (`th_annot`).
-/

namespace Lachesis.MmaHandoff

open Lachesis Lachesis.Front Lachesis.Exec

set_option linter.unusedSectionVars false

/-- The kernel's text. -/
def text : String := ".version 9.0
.target sm_103a
.address_size 64

.visible .entry mma_handoff(.param .u64 mma_handoff_param_0, .param .u32 mma_handoff_param_1)
{
	.reg .pred 	%p<5>;
	.reg .b32 	%r<10>;
	.reg .b64 	%rd<6>;
	.shared .align 1024 .b8 tile[128];
	.shared .align 8 .b64 full;
	.shared .align 4 .u32 taddr;

	mov.u32 	%r1, %tid.x;
	setp.gt.u32 	%p1, %r1, 31;
	@%p1 bra 	$L__BAR;
	tcgen05.alloc.cta_group::1.sync.aligned.shared::cta.b32 	[taddr], 32;
	ld.param.u32 	%r2, [mma_handoff_param_1];
	shl.b32 	%r3, %r1, 2;
	mov.u32 	%r4, tile;
	add.s32 	%r4, %r4, %r3;
	st.shared.u32 	[%r4], %r2;
	fence.proxy.async.shared::cta;
	setp.ne.u32 	%p2, %r1, 0;
	@%p2 bra 	$L__BAR;
	mbarrier.init.shared::cta.b64 	[full], 1;
$L__BAR:
	bar.sync 	0;
	ld.shared.u32 	%r5, [taddr];
	@%p1 bra 	$L__MMA;
$L__WAIT:
	mbarrier.try_wait.parity.shared::cta.b64 	%p3, [full], 0;
	@!%p3 bra 	$L__WAIT;
	tcgen05.fence::after_thread_sync;
	tcgen05.ld.sync.aligned.32x32b.x1.b32 	{%r6}, [%r5];
	tcgen05.wait::ld.sync.aligned;
	ld.param.u64 	%rd1, [mma_handoff_param_0];
	cvta.to.global.u64 	%rd2, %rd1;
	mul.wide.u32 	%rd3, %r1, 4;
	add.s64 	%rd4, %rd2, %rd3;
	st.global.u32 	[%rd4], %r6;
	tcgen05.fence::before_thread_sync;
	bar.sync 	0;
	tcgen05.fence::after_thread_sync;
	tcgen05.dealloc.cta_group::1.sync.aligned.b32 	%r5, 32;
	ret;
$L__MMA:
	setp.ne.u32 	%p2, %r1, 32;
	@%p2 bra 	$L__END;
	tcgen05.fence::after_thread_sync;
	mov.u32 	%r7, tile;
	shr.u32 	%r7, %r7, 4;
	cvt.u64.u32 	%rd5, %r7;
	or.b64 	%rd5, %rd5, 70368744177664;
	mov.b32 	%r8, 134348816;
	setp.ne.u32 	%p4, 0, 0;
	tcgen05.mma.cta_group::1.kind::f16 	[%r5], %rd5, %rd5, %r8, %p4;
	tcgen05.commit.cta_group::1.mbarrier::arrive::one.shared::cluster.b64 	[full];
$L__END:
	bar.sync 	0;
	ret;
}
"

/-- The body reads the launch's `%tid.x` from register 0. -/
def body : List (Guard Reg × Instr Reg) :=
  [(none, .alu .mov 1 [.reg 0]),
   (none, .alu (.setp .gt 32 false) 2 [.reg 1, .imm 31]),
   (some (2, true), .bra 13),
   (none, .alloc (.shared 1160) (.imm 32)),
   (none, .ld .weak (.sp .param) 4 [3] (.imm 524288)),
   (none, .alu (.shl 32) 4 [.reg 1, .imm 2]),
   (none, .alu .mov 5 [.shared 1024]),
   (none, .alu (.add 32) 5 [.reg 5, .reg 4]),
   (none, .st .weak (.sp .shared) 4 (.disp 5 32 0) [.reg 3]),
   (none, .fence (.proxy (.sp .shared))),
   (none, .alu (.setp .ne 32 false) 6 [.reg 1, .imm 0]),
   (some (6, true), .bra 13),
   (none, .mbInit (.shared 1152) (.imm 1)),
   (none, .bar (.imm 0) (.imm 0) .sync),
   (none, .ld .weak (.sp .shared) 4 [7] (.shared 1160)),
   (some (2, true), .bra 30),
   (none, .waitLoop .acquire .cta 8 (.shared 1152) .parity (.imm 0) [] 8 false none),
   (none, .fence .tcAfter),
   (none, .tcLd .s32x32b false [9] (.reg 7) 0 0),
   (none, .tcWait false),
   (none, .ld .weak (.sp .param) 8 [10] (.imm 262144)),
   (none, .alu .mov 11 [.reg 10]),
   (none, .alu (.mulWide 32 false) 12 [.reg 1, .imm 4]),
   (none, .alu (.add 64) 13 [.reg 11, .reg 12]),
   (none, .st .weak (.sp .global) 4 (.disp 13 64 0) [.reg 9]),
   (none, .fence .tcBefore),
   (none, .bar (.imm 0) (.imm 0) .sync),
   (none, .fence .tcAfter),
   (none, .dealloc (.reg 7) (.imm 32)),
   (none, .exit),
   (none, .alu (.setp .ne 32 false) 6 [.reg 1, .imm 32]),
   (some (6, true), .bra 41),
   (none, .fence .tcAfter),
   (none, .alu .mov 14 [.shared 1024]),
   (none, .alu (.shr 32 false) 14 [.reg 14, .imm 4]),
   (none, .alu (.cvt 64 32 false) 15 [.reg 14]),
   (none, .alu (.or 64) 15 [.reg 15, .imm 70368744177664]),
   (none, .alu .mov 16 [.imm 134348816]),
   (none, .alu (.setp .ne 32 false) 17 [.imm 0, .imm 0]),
   (none, .mma .f16 (.reg 7) 0 (.reg 15) none (.reg 15) (.reg 16) [] none (.reg 17)),
   (none, .commit (.shared 1152) none),
   (none, .bar (.imm 0) (.imm 0) .sync),
   (none, .exit),
   (none, .exit)]

/-- The parameters: the output pointer and the fill word. -/
def params : List Var :=
  [{ name := "mma_handoff_param_0", space := .param, base := 262144, size := 8, align := 8 },
   { name := "mma_handoff_param_1", space := .param, base := 524288, size := 4, align := 4 }]

/-- **The decode, from the text**: the body, the initial `%tid.x`, the two parameters, no declared global, the
parameters' bytes (`KDecoded.Is`). -/
theorem decoded : checkText text body [.tid .x] params = true := by native_decide

/-! ## Locations and the multiply's operands -/

/-- The shared block's byte `j`, lane `t`'s word of it, the mbarrier's bytes, the address word's, the parameters'. -/
def tileB (j : Nat) : Loc := .byte "tile" (some (0, none)) j

def tile4 (t : Nat) : List Loc := (List.range 4).map fun j => tileB (4 * t + j)

def full8 : List Loc := (List.range 8).map (.byte "full" (some (0, none)))

def ta4 : List Loc := (List.range 4).map (.byte "taddr" (some (0, none)))

def p8 : List Loc := (List.range 8).map (.byte "mma_handoff_param_0" none)

def q4 : List Loc := (List.range 4).map (.byte "mma_handoff_param_1" none)

/-- The descriptor both operands use: start `tile` (1024, in units of 16), leading and stride offsets 0, no swizzle,
bit 46 set (S:39864–39968). -/
def desc : Nat := 2 ^ 46 + 64

/-- The instruction descriptor: `.f32` accumulator (bits 4–5), `.f16` A and B (bits 7–12 zero), N = 8 (bits 17–22:
1), M = 128 (bits 24–28: 8) (S:40011–40035). -/
def idesc : Nat := 134348816

/-- The MMA thread 32 issues with `a` read from `taddr`: D at `a`, both descriptors `desc`, no accumulation. -/
def xOf (a : Nat) : Mma :=
  { kind := .f16, aTmem := false, d := a % 2 ^ 32, a := desc, b := desc, toIDesc := (IDesc.of idesc).get rfl,
    accumulate := false, masks := [] }

/-! ## The records -/

/-- A register-only line's record. -/
def e : StepOut Loc := ⟨[], []⟩

/-- A `tcgen05` rendezvous at the lane's `m`-th meeting, at line `c`, offering `x` (`syncEvs`, weak); `met1`, the record
of its failed meeting (`meetStep`). A `bar.sync 0`'s are `barRec` and `badRec` (`Phased`). -/
def sync (env : Env Reg Loc) (m c x : Nat) (i : Offers) (u0 w0 : Val) : List (List (Ev Loc)) :=
  [[.meet (env.meet m) { site := c, arg := x } i, .acc ⟨[env.meet m], .rmw .weak .rendezvousArrive none u0⟩],
   [.acc ⟨[env.meet m], .read .weak (.wait (.reached env.peers)) w0⟩]]

def met1 (env : Env Reg Loc) (m c x : Nat) (i : Offers) : StepOut Loc :=
  ⟨[[.meet (env.meet m) { site := c, arg := x } i]], []⟩

/-- The allocation: warp 0's rendezvous (its meeting 0); lane 0 (`Env.leads`) also performs it: it reads the allocator
`v`, takes unit `b`, grants the unit's cells `cs` (having read `u`), stores the address `32·b` to `taddr` and arrives
again at the warp's word (having read `w`); then every lane waits for that arrival (having read `w'`). -/
def grant (env : Env Reg Loc) (b : Nat) (v u : Val) (cs : List Loc) (w : Val) : List (List (Ev Loc)) :=
  [[.acc ⟨[.alloc 0], .rmw .weak (.alloc b 1) (some (.wait (.room 1))) v⟩], [.acc ⟨cs, .rmw .weak (.alloc b 1) none u⟩],
   [.acc ⟨ta4, .write .weak (32 * b)⟩], [.acc ⟨[env.meet 0], .rmw .weak .rendezvousArrive none w⟩]]

def alloc (env : Env Reg Loc) (t : Nat) (i : Offers) (u0 w0 : Val) (b : Nat) (v u : Val) (cs : List Loc) (w w' : Val) :
    StepOut Loc :=
  ⟨sync env 0 3 (Nat.pair 32 1160) i u0 w0 ++ ((if t = 0 then grant env b v u cs w else []) ++
    [[.acc ⟨[env.meet 0], .read .weak (.wait (.reached (env.peers + 1))) w'⟩]]), []⟩

/-- The free: warp 0's rendezvous (its meeting 5), offering `nCols` 32 with the address `a` (`Step.tcStep`); lane 0 also
frees the allocator's unit at `a` and the cells `cs`. -/
def dealloc (env : Env Reg Loc) (t : Nat) (i : Offers) (u0 w0 : Val) (a : Nat) (cs : List Loc) (v u : Val) : StepOut Loc :=
  ⟨sync env 5 28 (Nat.pair 32 a) i u0 w0 ++
    if t = 0 then [[.acc ⟨[.alloc 0], .rmw .weak (.dealloc a 1) none v⟩, .acc ⟨cs, .rmw .weak (.dealloc a 1) none u⟩]]
    else [], []⟩

/-- Loads (weak, returning `v`), stores, fences, the mbarrier's initialization. -/
def ld (fp : List Loc) (v : Val) : StepOut Loc := ⟨[[.acc ⟨fp, .read .weak .ret v⟩]], []⟩

def st (fp : List Loc) (n : Nat) : StepOut Loc := ⟨[[.acc ⟨fp, .write .weak n⟩]], []⟩

def fn (f : Fence) : StepOut Loc := ⟨[[.fence f]], []⟩

def c1 : MbCount := ⟨1, by decide⟩

def ini : StepOut Loc := ⟨[[.acc ⟨full8, .fresh c1⟩]], []⟩

/-- The wait loop: its relaxed attempt, then its acquiring wait for phase 0's completion. -/
def wt (v w : Val) : StepOut Loc :=
  ⟨[[.acc ⟨full8, .read (.strong .relaxed .cta) (.test (.parity false)) v⟩],
    [.acc ⟨full8, .read (.strong .acquire .cta) (.wait (.parity false)) w⟩]], []⟩

/-- `tcgen05.ld` at address `a` (the lane's meeting 2): the issue and the rendezvous (offering `a`), its unit's read of
the cells `ls`, the value `x` read (the register `m`); its failed meeting; `tcgen05.wait::ld` (meeting 3): the
rendezvous and the completion wait. -/
def tldU (ls : List Loc) (x : Val) (m : Nat) : List (Access Loc Nat .unit) :=
  (ls.zip [(x, m)]).map fun (l, v, _) => ⟨[l], .read .weak (.feed .tmem) v⟩

def tld (env : Env Reg Loc) (a : Nat) (i : Offers) (u0 w0 : Val) (ls : List Loc) (x : Val) (m : Nat) : StepOut Loc :=
  ⟨[.issue .tcLd] :: sync env 2 18 a i u0 w0, [tldU ls x m]⟩

def tldBad (env : Env Reg Loc) (a : Nat) (i : Offers) (ls : List Loc) (x : Val) (m : Nat) : StepOut Loc :=
  ⟨[[.issue .tcLd], [.meet (env.meet 2) { site := 18, arg := a } i]], [tldU ls x m]⟩

def twt (env : Env Reg Loc) (i : Offers) (u0 w0 : Val) : StepOut Loc := ⟨sync env 3 19 0 i u0 w0 ++ [[.asyncWait (.tc false)]], []⟩

/-- The commit: its issue, its unit's arrive-on of `full`, having read `w`. -/
def commit (w : Val) : StepOut Loc := ⟨[[.issue .commit]], [[.signal full8 (.mb 1 0) w]]⟩

def ex : StepOut Loc := ⟨[[.exit]], []⟩

/-! ## The annotation -/

/-- The two flags the code tests of `%tid.x`: past warp 0 (line 1), not lane 0 or 32 (lines 10 and 30). -/
def gt (t : Nat) : Nat := if 31 < t then 1 else 0

def ne (t c : Nat) : Nat := if t = c then 0 else 1

/-- The first `bar.sync 0`'s meeting: warp 0's second (after the allocation), warp 1's first. -/
def m14 (t : Nat) : Nat := if t < 32 then 1 else 0

/-- Warp 0's records through the allocation (line 4): lane 0 (`Env.leads`) performs it, over all 128 lanes of its 32
columns. -/
def A4 (env : Env Reg Loc) (t : Nat) (rs : List (StepOut Loc)) : Prop :=
  ∃ i u0 w0 b v u cs w w', (t = 0 → v.fits b 1 ∧ env.span (32 * b) 128 32 = some cs) ∧
    rs = [e, e, e, alloc env t i u0 w0 b v u cs w w']

/-- The records before `bar.sync 0` (line 14): warp 0's allocation, its load of the fill word, its store to the block
and the proxy fence, lane 0's `mbarrier.init`; warp 1's none. -/
def F14 (env : Env Reg Loc) (t : Nat) (rs : List (StepOut Loc)) : Prop :=
  if t < 32 then ∃ rs0 q n, A4 env t rs0 ∧ Loaded 4 q n ∧
    rs = rs0 ++ [ld q4 q, e, e, e, st (tile4 t) (n % 2 ^ 32), fn (.proxy (.sp .shared)), e, e] ++ if t = 0 then [ini] else []
  else rs = [e, e, e]

/-- The records through the load of the address (line 15), `a` the number read. -/
def B15 (env : Env Reg Loc) (t a : Nat) (rs : List (StepOut Loc)) : Prop :=
  ∃ rs0 i u0 w0 u w va, F14 env t rs0 ∧ Loaded 4 va a ∧ rs = rs0 ++ [barRec env (m14 t) 13 i u0 w0 u w, ld ta4 va]

/-- Warp 0's records through its `tcgen05.ld` (line 19), `m` the number loaded. -/
def L19 (env : Env Reg Loc) (t a m : Nat) (rs : List (StepOut Loc)) : Prop :=
  ∃ rs0 v w i u0 w0 ls x, B15 env t a rs0 ∧ env.tcCells .s32x32b false 1 (a % 2 ^ 32) 0 = some ls ∧ Loaded 4 x m ∧
    rs = rs0 ++ [e, wt v w, fn .tcAfter, tld env (a % 2 ^ 32) i u0 w0 ls x m]

/-- Warp 0's records before its second `bar.sync 0` (line 27): the completion wait, the store of the word loaded. -/
def S27 (env : Env Reg Loc) (t a : Nat) (rs : List (StepOut Loc)) : Prop :=
  ∃ rs0 m i u0 w0 vp np ls, L19 env t a m rs0 ∧ Loaded 8 vp np ∧
    env.bytes (.sp .global) 4 4 ((np + t * 4) % 2 ^ 64) = some ls ∧
    rs = rs0 ++ [twt env i u0 w0, ld p8 vp, e, e, e, st ls (m % 2 ^ 32), fn .tcBefore]

/-- What the MMA step checks of the multiply at `a`: its form (`Mma.ok`), its arithmetic `f` (`Mma.arith`), its reads
`rd` and D's cells `ds`, the values read `vs` and the words written `ws`, those `Mma.outs` gives. -/
def MmaOk (env : Env Reg Loc) (a : Nat) (rd : List (List Loc × AsyncOperand)) (ds : List Loc) (vs : List Val)
    (ws : List Nat) : Prop :=
  (xOf a).ok ∧ ∃ f, (xOf a).arith env.arch = some f ∧ env.mmaReads (xOf a) = some rd ∧ env.mmaCells (xOf a) = some ds ∧
    vs.length = rd.length ∧ ws.length = ((xOf a).outs f vs).length ∧
    ∀ p ∈ ((xOf a).outs f vs).zip ws, p.2 < 2 ^ 32 ∧ p.1.all (· == p.2)

/-- The words a multiply checks (`MmaOk`) fit 32 bits. -/
theorem ws_lt {env : Env Reg Loc} {a : Nat} {rd : List (List Loc × AsyncOperand)} {ds : List Loc} {vs : List Val}
    {ws : List Nat} (h : MmaOk env a rd ds vs ws) : ∀ w ∈ ws, w < 2 ^ 32 := by
  obtain ⟨-, f, -, -, -, -, hlen, hall⟩ := h
  intro w hw
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  have hi' : i < (((xOf a).outs f vs).zip ws).length := by simp [List.length_zip, hlen]; omega
  simpa using (hall _ (List.getElem_mem hi')).1

/-- The MMA's record: its issue; its unit's reads, one per operand, and its one write of D's cells, the words packed
32 bits a cell. -/
def mmaR (a : Nat) (rd : List (List Loc × AsyncOperand)) (ds : List Loc) (vs : List Val) (ws : List Nat) : StepOut Loc :=
  ⟨[[.issue (.mma (a % 2 ^ 32) (128, 8))]],
    [(rd.zip vs).map (fun ((fp, op), v) => ⟨fp, .read .weak (.feed op) v⟩) ++
      if ds.isEmpty then [] else [⟨ds, .write .weak (ws.foldr (fun w acc => w + 2 ^ 32 * acc) 0)⟩]]⟩

/-- Warp 1's records before its `bar.sync 0` (line 42): thread 32's after-fence, MMA and commit. -/
def W42 (env : Env Reg Loc) (t : Nat) (rs : List (StepOut Loc)) : Prop :=
  ∃ a rs0, B15 env t a rs0 ∧
    if t = 32 then ∃ rd ds vs ws w, MmaOk env a rd ds vs ws ∧
      rs = rs0 ++ [e, e, e, fn .tcAfter, e, e, e, e, e, e, mmaR a rd ds vs ws, commit w]
    else rs = rs0 ++ [e, e, e]

/-- Warp 0's records through the free (line 29), `a` the address freed. -/
def D29 (env : Env Reg Loc) (t a : Nat) (rs : List (StepOut Loc)) : Prop :=
  ∃ rs0 i u0 w0 u w i' u0' w0' v u' cs, S27 env t a rs0 ∧ (t = 0 → env.span a 128 32 = some cs) ∧
    rs = rs0 ++ [barRec env 4 26 i u0 w0 u w, fn .tcAfter, dealloc env t i' u0' w0' a cs v u']

/-- Warp 1's records through its second `bar.sync 0` (line 42). -/
def Q42 (env : Env Reg Loc) (t : Nat) (rs : List (StepOut Loc)) : Prop :=
  ∃ rs0 i u0 w0 u w, W42 env t rs0 ∧ rs = rs0 ++ [barRec env 1 41 i u0 w0 u w]

/-- **The code's annotation**, line by line, for the thread whose `%tid.x` is `t`: its meetings so far, the registers
later lines read, and the records so far. At a rendezvous line the thread is before its meeting or after a meeting whose
checks failed, where it stays. Line 44 is the exited state. -/
def ann (env : Env Reg Loc) (t : Nat) : Nat → TState Reg → List (StepOut Loc) → Prop
  | 0, s, rs => s.fault = false ∧ s.meets = 0 ∧ rs = [] ∧ s.regs 0 = some t
  | 1, s, rs => s.fault = false ∧ s.meets = 0 ∧ rs = [e] ∧ s.regs 1 = some t
  | 2, s, rs => s.fault = false ∧ s.meets = 0 ∧ rs = [e, e] ∧ s.regs 1 = some t ∧ s.regs 2 = some (gt t)
  | 3, s, rs => t < 32 ∧ s.meets = 0 ∧ s.regs 1 = some t ∧ s.regs 2 = some (gt t) ∧
      ((s.fault = false ∧ rs = [e, e, e]) ∨
       (s.fault = true ∧ ∃ i, (i.all (·.site == 3) && ArgOk (Nat.pair 32 1160) i) = false ∧ rs = [e, e, e, met1 env 0 3 (Nat.pair 32 1160) i]))
  | 4, s, rs => s.fault = false ∧ t < 32 ∧ s.meets = 1 ∧ s.regs 1 = some t ∧ s.regs 2 = some (gt t) ∧ A4 env t rs
  | 5, s, rs => s.fault = false ∧ t < 32 ∧ s.meets = 1 ∧ s.regs 1 = some t ∧ s.regs 2 = some (gt t) ∧
      ∃ rs0 q n, A4 env t rs0 ∧ Loaded 4 q n ∧ s.regs 3 = some n ∧ rs = rs0 ++ [ld q4 q]
  | 6, s, rs => s.fault = false ∧ t < 32 ∧ s.meets = 1 ∧ s.regs 1 = some t ∧ s.regs 2 = some (gt t) ∧
      ∃ rs0 q n, A4 env t rs0 ∧ Loaded 4 q n ∧ s.regs 3 = some n ∧ s.regs 4 = some (4 * t) ∧ rs = rs0 ++ [ld q4 q, e]
  | 7, s, rs => s.fault = false ∧ t < 32 ∧ s.meets = 1 ∧ s.regs 1 = some t ∧ s.regs 2 = some (gt t) ∧
      ∃ rs0 q n, A4 env t rs0 ∧ Loaded 4 q n ∧ s.regs 3 = some n ∧ s.regs 4 = some (4 * t) ∧ s.regs 5 = some 1024 ∧
        rs = rs0 ++ [ld q4 q, e, e]
  | 8, s, rs => s.fault = false ∧ t < 32 ∧ s.meets = 1 ∧ s.regs 1 = some t ∧ s.regs 2 = some (gt t) ∧
      ∃ rs0 q n, A4 env t rs0 ∧ Loaded 4 q n ∧ s.regs 3 = some n ∧ s.regs 5 = some (1024 + 4 * t) ∧
        rs = rs0 ++ [ld q4 q, e, e, e]
  | 9, s, rs => s.fault = false ∧ t < 32 ∧ s.meets = 1 ∧ s.regs 1 = some t ∧ s.regs 2 = some (gt t) ∧
      ∃ rs0 q n, A4 env t rs0 ∧ Loaded 4 q n ∧ rs = rs0 ++ [ld q4 q, e, e, e, st (tile4 t) (n % 2 ^ 32)]
  | 10, s, rs => s.fault = false ∧ t < 32 ∧ s.meets = 1 ∧ s.regs 1 = some t ∧ s.regs 2 = some (gt t) ∧
      ∃ rs0 q n, A4 env t rs0 ∧ Loaded 4 q n ∧
        rs = rs0 ++ [ld q4 q, e, e, e, st (tile4 t) (n % 2 ^ 32), fn (.proxy (.sp .shared))]
  | 11, s, rs => s.fault = false ∧ t < 32 ∧ s.meets = 1 ∧ s.regs 1 = some t ∧ s.regs 2 = some (gt t) ∧
      s.regs 6 = some (ne t 0) ∧ ∃ rs0 q n, A4 env t rs0 ∧ Loaded 4 q n ∧
        rs = rs0 ++ [ld q4 q, e, e, e, st (tile4 t) (n % 2 ^ 32), fn (.proxy (.sp .shared)), e]
  | 12, s, rs => s.fault = false ∧ t = 0 ∧ s.meets = 1 ∧ s.regs 1 = some t ∧ s.regs 2 = some (gt t) ∧
      ∃ rs0 q n, A4 env t rs0 ∧ Loaded 4 q n ∧
        rs = rs0 ++ [ld q4 q, e, e, e, st (tile4 t) (n % 2 ^ 32), fn (.proxy (.sp .shared)), e, e]
  | 13, s, rs => s.meets = m14 t ∧ s.regs 1 = some t ∧ s.regs 2 = some (gt t) ∧
      ((s.fault = false ∧ F14 env t rs) ∨
       (s.fault = true ∧ ∃ rs0 i, F14 env t rs0 ∧ (i.all (·.site == 13) && i.all (·.arg == 0)) = false ∧
          rs = rs0 ++ [badRec env (m14 t) 13 i]))
  | 14, s, rs => s.fault = false ∧ s.meets = m14 t + 1 ∧ s.regs 1 = some t ∧ s.regs 2 = some (gt t) ∧
      ∃ rs0 i u0 w0 u w, F14 env t rs0 ∧ rs = rs0 ++ [barRec env (m14 t) 13 i u0 w0 u w]
  | 15, s, rs => s.fault = false ∧ s.meets = m14 t + 1 ∧ s.regs 1 = some t ∧ s.regs 2 = some (gt t) ∧
      ∃ a, s.regs 7 = some a ∧ B15 env t a rs
  | 16, s, rs => s.fault = false ∧ t < 32 ∧ s.meets = 2 ∧ s.regs 1 = some t ∧
      ∃ a rs0, s.regs 7 = some a ∧ B15 env t a rs0 ∧ rs = rs0 ++ [e]
  | 17, s, rs => s.fault = false ∧ t < 32 ∧ s.meets = 2 ∧ s.regs 1 = some t ∧
      ∃ a rs0 v w, s.regs 7 = some a ∧ B15 env t a rs0 ∧ rs = rs0 ++ [e, wt v w]
  | 18, s, rs => t < 32 ∧ s.meets = 2 ∧ s.regs 1 = some t ∧
      ∃ a rs0 v w, s.regs 7 = some a ∧ B15 env t a rs0 ∧
        ((s.fault = false ∧ rs = rs0 ++ [e, wt v w, fn .tcAfter]) ∨
         (s.fault = true ∧ ∃ i ls x m, (i.all (·.site == 18) && ArgOk (a % 2 ^ 32) i) = false ∧
            env.tcCells .s32x32b false 1 (a % 2 ^ 32) 0 = some ls ∧ Loaded 4 x m ∧
            rs = rs0 ++ [e, wt v w, fn .tcAfter, tldBad env (a % 2 ^ 32) i ls x m]))
  | 19, s, rs => t < 32 ∧ s.meets = 3 ∧ s.regs 1 = some t ∧
      ∃ a m, s.regs 7 = some a ∧ s.regs 9 = some m ∧
        ((s.fault = false ∧ L19 env t a m rs) ∨
         (s.fault = true ∧ ∃ rs0 i, L19 env t a m rs0 ∧ i.all (·.site == 19) = false ∧
            rs = rs0 ++ [met1 env 3 19 0 i]))
  | 20, s, rs => s.fault = false ∧ t < 32 ∧ s.meets = 4 ∧ s.regs 1 = some t ∧
      ∃ a m rs0 i u0 w0, s.regs 7 = some a ∧ s.regs 9 = some m ∧ L19 env t a m rs0 ∧ rs = rs0 ++ [twt env i u0 w0]
  | 21, s, rs => s.fault = false ∧ t < 32 ∧ s.meets = 4 ∧ s.regs 1 = some t ∧
      ∃ a m rs0 i u0 w0 vp np, s.regs 7 = some a ∧ s.regs 9 = some m ∧ L19 env t a m rs0 ∧ Loaded 8 vp np ∧
        s.regs 10 = some np ∧ rs = rs0 ++ [twt env i u0 w0, ld p8 vp]
  | 22, s, rs => s.fault = false ∧ t < 32 ∧ s.meets = 4 ∧ s.regs 1 = some t ∧
      ∃ a m rs0 i u0 w0 vp np, s.regs 7 = some a ∧ s.regs 9 = some m ∧ L19 env t a m rs0 ∧ Loaded 8 vp np ∧
        s.regs 11 = some np ∧ rs = rs0 ++ [twt env i u0 w0, ld p8 vp, e]
  | 23, s, rs => s.fault = false ∧ t < 32 ∧ s.meets = 4 ∧
      ∃ a m rs0 i u0 w0 vp np, s.regs 7 = some a ∧ s.regs 9 = some m ∧ L19 env t a m rs0 ∧ Loaded 8 vp np ∧
        s.regs 11 = some np ∧ s.regs 12 = some (t * 4) ∧ rs = rs0 ++ [twt env i u0 w0, ld p8 vp, e, e]
  | 24, s, rs => s.fault = false ∧ t < 32 ∧ s.meets = 4 ∧
      ∃ a m rs0 i u0 w0 vp np, s.regs 7 = some a ∧ s.regs 9 = some m ∧ L19 env t a m rs0 ∧ Loaded 8 vp np ∧
        s.regs 13 = some ((np + t * 4) % 2 ^ 64) ∧ rs = rs0 ++ [twt env i u0 w0, ld p8 vp, e, e, e]
  | 25, s, rs => s.fault = false ∧ t < 32 ∧ s.meets = 4 ∧
      ∃ a m rs0 i u0 w0 vp np ls, s.regs 7 = some a ∧ L19 env t a m rs0 ∧ Loaded 8 vp np ∧
        env.bytes (.sp .global) 4 4 ((np + t * 4) % 2 ^ 64) = some ls ∧
        rs = rs0 ++ [twt env i u0 w0, ld p8 vp, e, e, e, st ls (m % 2 ^ 32)]
  | 26, s, rs => t < 32 ∧ s.meets = 4 ∧ ∃ a, s.regs 7 = some a ∧
      ((s.fault = false ∧ S27 env t a rs) ∨
       (s.fault = true ∧ ∃ rs0 i, S27 env t a rs0 ∧ (i.all (·.site == 26) && i.all (·.arg == 0)) = false ∧
          rs = rs0 ++ [badRec env 4 26 i]))
  | 27, s, rs => s.fault = false ∧ t < 32 ∧ s.meets = 5 ∧
      ∃ a rs0 i u0 w0 u w, s.regs 7 = some a ∧ S27 env t a rs0 ∧ rs = rs0 ++ [barRec env 4 26 i u0 w0 u w]
  | 28, s, rs => t < 32 ∧ s.meets = 5 ∧
      ∃ a rs0 i u0 w0 u w, s.regs 7 = some a ∧ S27 env t a rs0 ∧
        ((s.fault = false ∧ rs = rs0 ++ [barRec env 4 26 i u0 w0 u w, fn .tcAfter]) ∨
         (s.fault = true ∧ ∃ i', (i'.all (·.site == 28) && ArgOk (Nat.pair 32 a) i') = false ∧
            rs = rs0 ++ [barRec env 4 26 i u0 w0 u w, fn .tcAfter, met1 env 5 28 (Nat.pair 32 a) i']))
  | 29, s, rs => s.fault = false ∧ t < 32 ∧ s.meets = 6 ∧ ∃ a, D29 env t a rs
  | 30, s, rs => s.fault = false ∧ 32 ≤ t ∧ s.meets = 1 ∧ s.regs 1 = some t ∧
      ∃ a rs0, s.regs 7 = some a ∧ B15 env t a rs0 ∧ rs = rs0 ++ [e]
  | 31, s, rs => s.fault = false ∧ 32 ≤ t ∧ s.meets = 1 ∧ s.regs 6 = some (ne t 32) ∧
      ∃ a rs0, s.regs 7 = some a ∧ B15 env t a rs0 ∧ rs = rs0 ++ [e, e]
  | 32, s, rs => s.fault = false ∧ t = 32 ∧ s.meets = 1 ∧
      ∃ a rs0, s.regs 7 = some a ∧ B15 env t a rs0 ∧ rs = rs0 ++ [e, e, e]
  | 33, s, rs => s.fault = false ∧ t = 32 ∧ s.meets = 1 ∧
      ∃ a rs0, s.regs 7 = some a ∧ B15 env t a rs0 ∧ rs = rs0 ++ [e, e, e, fn .tcAfter]
  | 34, s, rs => s.fault = false ∧ t = 32 ∧ s.meets = 1 ∧
      ∃ a rs0, s.regs 7 = some a ∧ B15 env t a rs0 ∧ s.regs 14 = some 1024 ∧ rs = rs0 ++ [e, e, e, fn .tcAfter, e]
  | 35, s, rs => s.fault = false ∧ t = 32 ∧ s.meets = 1 ∧
      ∃ a rs0, s.regs 7 = some a ∧ B15 env t a rs0 ∧ s.regs 14 = some 64 ∧ rs = rs0 ++ [e, e, e, fn .tcAfter, e, e]
  | 36, s, rs => s.fault = false ∧ t = 32 ∧ s.meets = 1 ∧
      ∃ a rs0, s.regs 7 = some a ∧ B15 env t a rs0 ∧ s.regs 15 = some 64 ∧ rs = rs0 ++ [e, e, e, fn .tcAfter, e, e, e]
  | 37, s, rs => s.fault = false ∧ t = 32 ∧ s.meets = 1 ∧
      ∃ a rs0, s.regs 7 = some a ∧ B15 env t a rs0 ∧ s.regs 15 = some desc ∧
        rs = rs0 ++ [e, e, e, fn .tcAfter, e, e, e, e]
  | 38, s, rs => s.fault = false ∧ t = 32 ∧ s.meets = 1 ∧
      ∃ a rs0, s.regs 7 = some a ∧ B15 env t a rs0 ∧ s.regs 15 = some desc ∧ s.regs 16 = some idesc ∧
        rs = rs0 ++ [e, e, e, fn .tcAfter, e, e, e, e, e]
  | 39, s, rs => s.fault = false ∧ t = 32 ∧ s.meets = 1 ∧
      ∃ a rs0, s.regs 7 = some a ∧ B15 env t a rs0 ∧ s.regs 15 = some desc ∧ s.regs 16 = some idesc ∧
        s.regs 17 = some 0 ∧ rs = rs0 ++ [e, e, e, fn .tcAfter, e, e, e, e, e, e]
  | 40, s, rs => s.fault = false ∧ t = 32 ∧ s.meets = 1 ∧
      ∃ a rs0 rd ds vs ws, B15 env t a rs0 ∧ MmaOk env a rd ds vs ws ∧
        rs = rs0 ++ [e, e, e, fn .tcAfter, e, e, e, e, e, e, mmaR a rd ds vs ws]
  | 41, s, rs => 32 ≤ t ∧ s.meets = 1 ∧
      ((s.fault = false ∧ W42 env t rs) ∨
       (s.fault = true ∧ ∃ rs0 i, W42 env t rs0 ∧ (i.all (·.site == 41) && i.all (·.arg == 0)) = false ∧
          rs = rs0 ++ [badRec env 1 41 i]))
  | 42, s, rs => s.fault = false ∧ 32 ≤ t ∧ s.meets = 2 ∧ Q42 env t rs
  | 44, s, rs => s.fault = false ∧
      ((t < 32 ∧ ∃ a rs0, D29 env t a rs0 ∧ rs = rs0 ++ [ex]) ∨ (32 ≤ t ∧ ∃ rs0, Q42 env t rs0 ∧ rs = rs0 ++ [ex]))
  | _, _, _ => False

/-- The annotation at the state's line, no line past the exited one. -/
def A (env : Env Reg Loc) (t : Nat) (s : TState Reg) (rs : List (StepOut Loc)) : Prop :=
  s.pc ≤ 44 ∧ ann env t s.pc s rs

/-- Twice the lines left, less one after a failed meeting. -/
def μ (s : TState Reg) : Nat := 2 * (44 - s.pc) + (if s.fault then 0 else 1)

/-- The flags, of numbers below `2^32`. -/
theorem gt_flag {t : Nat} (ht : t < 2 ^ 32) : AluOp.apply (.setp .gt 32 false) [t, 31] = gt t := by
  simp only [AluOp.apply, Nat.mod_eq_of_lt ht, Cmp.on, Cmp.test, gt]
  by_cases h : 31 < t <;> simp [h]

theorem ne_flag {t c : Nat} (ht : t < 2 ^ 32) (hc : c < 2 ^ 32) : AluOp.apply (.setp .ne 32 false) [t, c] = ne t c := by
  simp only [AluOp.apply, Nat.mod_eq_of_lt ht, Nat.mod_eq_of_lt hc, Cmp.on, Cmp.test, ne]
  by_cases h : t = c
  · subst h; simp
  · simp [h]

/-- The address computations, of a lane of warp 0 (`t < 32`) or any thread (`t < 64`). -/
theorem shl_t {t : Nat} (ht : t < 64) : (AluOp.shl 32).apply [t, 2] = 4 * t := by
  simp only [AluOp.apply, Nat.shiftLeft_eq]; norm_num; omega

theorem add_t {t : Nat} (ht : t < 64) : (AluOp.add 32).apply [1024, 4 * t] = 1024 + 4 * t := by
  simp only [AluOp.apply]; omega

theorem mul_t {t : Nat} (ht : t < 64) : (AluOp.mulWide 32 false).apply [t, 4] = t * 4 := by
  simp only [AluOp.apply, product, ofInt]; norm_num; omega

/-- The block word's address register, read as the store's 32-bit address. -/
theorem tile_addr {t : Nat} (ht : t < 64) : ofInt 32 (1024 + 4 * (t : Int)) = 1024 + 4 * t := by
  rw [show (1024 + 4 * (t : Int)) = ((1024 + 4 * t : Nat) : Int) by omega, ofInt_natCast]
  exact Nat.mod_eq_of_lt (by omega)

/-- The output word's address register, read as the store's 64-bit address. -/
theorem glob_addr (np t : Nat) :
    ofInt 64 (((np : Int) + (t : Int) * 4) % 18446744073709551616) = (np + t * 4) % 18446744073709551616 := by
  have h : ((np : Int) + (t : Int) * 4) % 18446744073709551616 = (((np + t * 4) % 18446744073709551616 : Nat) : Int) := by
    push_cast; rfl
  rw [h, ofInt_natCast, Nat.mod_mod_of_dvd _ (by norm_num)]; norm_num

@[simp] theorem desc_eq : (AluOp.or 64).apply [(AluOp.cvt 64 32 false).apply [(AluOp.shr 32 false).apply [1024, 4]],
    70368744177664] = desc := by decide

theorem mbCount_one : mbCount 1 = some c1 := by simp [mbCount, c1]

@[simp] theorem zero_flag : (AluOp.setp .ne 32 false).apply [0, 0] = 0 := by decide

/-- The multiply thread 32 issues, read off its registers: `xOf` at the address it loaded. -/
theorem mmaOf_eq {env : Env Reg Loc} {s : TState Reg} {a : Nat} (h7 : s.regs 7 = some a) (h15 : s.regs 15 = some desc)
    (h16 : s.regs 16 = some idesc) (h17 : s.regs 17 = some 0) :
    env.mmaOf s .f16 (.reg 7) 0 (.reg 15) none (.reg 15) (.reg 16) [] none (.reg 17) = some (xOf a) := by
  simp [Env.mmaOf, xOf, TState.val, h7, h15, h16, h17, idesc]; rfl

@[simp] theorem xOf_m (a : Nat) : (xOf a).m = 128 := by simp only [xOf, IDesc.of, idesc]; decide

@[simp] theorem xOf_n (a : Nat) : (xOf a).n = 8 := by simp only [xOf, IDesc.of, idesc]; decide

@[simp] theorem xOf_d (a : Nat) : (xOf a).d = a % 2 ^ 32 := rfl

@[simp] theorem xOf_aTmem (a : Nat) : (xOf a).aTmem = false := rfl

/-- Reads a valid step `hv` at line `hpc` of code `hcode` off the code: the step of the line's instruction. -/
macro "kline " hcode:term:max hpc:term:max hv:term:max : tactic => `(tactic| (
  unfold Valid at $hv:term
  simp only [$hcode:term, $hpc:term, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
    List.getElem?_cons_succ, List.getElem?_cons_zero, body] at $hv:term))

/-- The step from line `k`, from a state the annotation holds of, keeps it and lowers the measure. -/
abbrev Step (env : Env Reg Loc) (t k : Nat) : Prop := ∀ {s : TState Reg} {rs : List (StepOut Loc)} {r : StepOut Loc}
    {s' : TState Reg}, s.pc = k → ann env t k s rs → Valid env s r s' → A env t s' (rs ++ [r]) ∧ μ s' < μ s

section Thread

variable {env : Env Reg Loc} {d : KDecoded} {vals : PTX.SReg → Nat} (hk : KEnv env d vals)
  (hD : d.Is body [.tid .x] params) (hw : env.window = 0) (hlead : vals (.tid .x) < 32 → env.leads = decide (vals (.tid .x) = 0))
  (hta : env.bytes (.sp .shared) 4 4 1160 = some ta4) (hfull : env.bytes (.sp .shared) 8 8 1152 = some full8)
  (hfullc : env.bytes .cluster 8 8 1152 = some full8)
  (htile : vals (.tid .x) < 32 → env.bytes (.sp .shared) 4 4 (1024 + 4 * vals (.tid .x)) = some (tile4 (vals (.tid .x))))
  (halloc : env.alloc = some (.alloc 0))
include hk hD hw hlead hta hfull hfullc htile halloc

set_option maxHeartbeats 1000000 in
/-- Line 39: the multiply (`tcgen05.mma`). -/
theorem step39 : Step env (vals (.tid .x)) 39 := by
  intro s rs r s' hpc hA hv
  have hcode := hk.code_is hD
  simp only [ann] at hA
  obtain ⟨hf0, h32, hm, a, rs0, h7, hB, h15, h16, h17, rfl⟩ := hA
  obtain ⟨cs, hv⟩ := valid_line (i := .mma .f16 (.reg 7) 0 (.reg 15) none (.reg 15) (.reg 16) [] none (.reg 17))
    (by simp [hcode, hpc, body]) hv
  obtain ⟨hok, vs, ws, rfl, f, hf, rd, hrd, ds, hds, hl1, hl2, hws, rfl, rfl⟩ :=
    mmaStep_cases (hk.pair hD.paired) (mmaOf_eq h7 h15 h16 h17) hv
  refine ⟨⟨by simp [TState.adv, hpc], ?_⟩, by simp [μ, TState.adv, hpc, hf0]⟩
  simp only [ann, TState.adv, hpc, hf0, hm, h32, true_and]
  exact ⟨a, rs0, rd, ds, vs, ws, h32 ▸ hB, ⟨hok, f, hf, hrd, hds, hl1, hl2, hws⟩,
    by simp only [mmaR, xOf_d, xOf_m, xOf_n, List.append_assoc, List.cons_append,
      List.nil_append]⟩

set_option maxHeartbeats 1000000 in
/-- Line 40: the commit (`tcgen05.commit`), its one destination the CTA's own `full` (no mask), its one choice the
arrive-on's read. -/
theorem step40 : Step env (vals (.tid .x)) 40 := by
  intro s rs r s' hpc hA hv
  have hcode := hk.code_is hD
  simp only [ann] at hA
  obtain ⟨hf0, h32, hm, a, rs0, rd, ds, vs, ws, hB, hok, rfl⟩ := hA
  obtain ⟨cs, hv⟩ := valid_line (i := .commit (.shared 1152) none) (by simp [hcode, hpc, body]) hv
  rcases cs with _ | ⟨w, _ | ⟨_, _⟩⟩ <;> simp [Instr.step, TState.val, hw, hfullc, guard] at hv
  obtain ⟨rfl, rfl⟩ := hv
  refine ⟨⟨by simp [TState.adv, hpc], ?_⟩, by simp [μ, TState.adv, hpc, hf0]⟩
  simp only [ann, TState.adv, hpc, hf0, hm, h32, W42, if_true, true_and]
  refine ⟨le_refl _, .inl ⟨a, rs0, h32 ▸ hB, rd, ds, vs, ws, w, hok, by simp [commit]⟩⟩

/-- A `bar.sync 0` line's step from the annotation's state before it: `barRec` at the thread's meeting `m`, its
annotation `P` after; or `badRec`, the meeting failed. -/
theorem bar_line {k m : Nat} (hk' : body[k]? = some (none, .bar (.imm 0) (.imm 0) .sync))
    {s s' : TState Reg} {r : StepOut Loc} (hpc : s.pc = k) (hm : s.meets = m) (hv : Valid env s r s') :
    (∃ ins u0 w0 u w, (ins.all (·.site == k) && ins.all (·.arg == 0)) = true ∧ r = barRec env m k ins u0 w0 u w ∧
      s' = { s with meets := s.meets + 1 }.adv) ∨
    (∃ ins, (ins.all (·.site == k) && ins.all (·.arg == 0)) = false ∧ r = badRec env m k ins ∧
      s' = { s with fault := true }) := by
  have hcode := hk.code_is hD
  have hc : env.code[s.pc]? = some (none, .bar (.imm 0) (.imm 0) .sync) := by
    rwa [hcode, hpc]
  rw [← hpc]
  exact barSync_step hc hm hv

set_option maxHeartbeats 1000000 in
/-- Line 13: the first `bar.sync 0`. -/
theorem step13 : Step env (vals (.tid .x)) 13 := by
  intro s rs r s' hpc hA hv
  have hf := Valid.fault hv
  simp only [ann, hf, Bool.false_eq_true, false_and, or_false, true_and] at hA
  obtain ⟨hm, hr1, hr2, hF⟩ := hA
  rcases bar_line hk hD hw hlead hta hfull hfullc htile halloc (by rfl) hpc hm hv with
    ⟨ins, u0, w0, u, w, hok, rfl, rfl⟩ | ⟨ins, hok, rfl, rfl⟩
  · refine ⟨⟨by simp [TState.adv, hpc], ?_⟩, by simp [μ, TState.adv, hpc, hf]⟩
    simp only [ann, TState.adv, hpc, hm]
    exact ⟨hf, by simp, hr1, hr2, rs, ins, u0, w0, u, w, hF, rfl⟩
  · refine ⟨⟨by simp [hpc], ?_⟩, by simp [μ, hpc, hf]⟩
    simp only [ann, hpc, hm]
    exact ⟨by simp, hr1, hr2, .inr ⟨by simp, rs, ins, hF, hok, rfl⟩⟩

set_option maxHeartbeats 1000000 in
/-- Line 26: warp 0's second `bar.sync 0`. -/
theorem step26 : Step env (vals (.tid .x)) 26 := by
  intro s rs r s' hpc hA hv
  have hf := Valid.fault hv
  simp only [ann, hf, Bool.false_eq_true, false_and, or_false, true_and] at hA
  obtain ⟨h32, hm, a, h7, hS⟩ := hA
  rcases bar_line hk hD hw hlead hta hfull hfullc htile halloc (by rfl) hpc hm hv with
    ⟨ins, u0, w0, u, w, hok, rfl, rfl⟩ | ⟨ins, hok, rfl, rfl⟩
  · refine ⟨⟨by simp [TState.adv, hpc], ?_⟩, by simp [μ, TState.adv, hpc, hf]⟩
    simp only [ann, TState.adv, hpc, hm]
    exact ⟨hf, h32, by simp, a, rs, ins, u0, w0, u, w, h7, hS, rfl⟩
  · refine ⟨⟨by simp [hpc], ?_⟩, by simp [μ, hpc, hf]⟩
    simp only [ann, hpc, hm]
    exact ⟨h32, by simp, a, h7, .inr ⟨by simp, rs, ins, hS, hok, rfl⟩⟩

set_option maxHeartbeats 1000000 in
/-- Line 41: warp 1's second `bar.sync 0`. -/
theorem step41 : Step env (vals (.tid .x)) 41 := by
  intro s rs r s' hpc hA hv
  have hf := Valid.fault hv
  simp only [ann, hf, Bool.false_eq_true, false_and, or_false, true_and] at hA
  obtain ⟨h32, hm, hW⟩ := hA
  rcases bar_line hk hD hw hlead hta hfull hfullc htile halloc (by rfl) hpc hm hv with
    ⟨ins, u0, w0, u, w, hok, rfl, rfl⟩ | ⟨ins, hok, rfl, rfl⟩
  · refine ⟨⟨by simp [TState.adv, hpc], ?_⟩, by simp [μ, TState.adv, hpc, hf]⟩
    simp only [ann, TState.adv, hpc, hm]
    exact ⟨hf, h32, by simp, rs, ins, u0, w0, u, w, hW, rfl⟩
  · refine ⟨⟨by simp [hpc], ?_⟩, by simp [μ, hpc, hf]⟩
    simp only [ann, hpc, hm]
    exact ⟨h32, by simp, .inr ⟨by simp, rs, ins, hW, hok, rfl⟩⟩

set_option maxHeartbeats 1000000 in
/-- Line 19: `tcgen05.wait::ld`. -/
theorem step19 : Step env (vals (.tid .x)) 19 := by
  intro s rs r s' hpc hA hv
  have hcode := hk.code_is hD
  have hf := Valid.fault hv
  simp only [ann, hf, Bool.false_eq_true, false_and, or_false, true_and] at hA
  obtain ⟨h32, hm, hr1, a, m, h7, h9, hL⟩ := hA
  obtain ⟨mt, hv⟩ := valid_line (i := .tcWait false) (by simp [hcode, hpc, body]) hv
  simp only [Instr.step, Bool.false_eq_true, ite_false] at hv
  rcases meetStep_cases hv with ⟨hok, rfl, rfl⟩ | ⟨hok, rfl, rfl⟩
  · refine ⟨⟨by simp [TState.adv, hpc], ?_⟩, by simp [μ, TState.adv, hpc, hf]⟩
    simp only [ann, TState.adv, hpc, hm]
    refine ⟨hf, h32, by simp, hr1, a, m, rs, mt.1, mt.2.1, mt.2.2, h7, h9, hL, ?_⟩
    simp [twt, sync, syncEvs, meetEv, hm, hpc]
  · refine ⟨⟨by simp [hpc], ?_⟩, by simp [μ, hpc, hf]⟩
    simp only [ann, hpc, hm]
    refine ⟨h32, by simp, hr1, a, m, h7, h9, .inr ⟨by simp, rs, mt.1, hL, by simpa [MeetOk, hpc] using hok, ?_⟩⟩
    simp [met1, meetEv, hm, hpc]

set_option maxHeartbeats 1000000 in
/-- Line 18: `tcgen05.ld`. -/
theorem step18 : Step env (vals (.tid .x)) 18 := by
  intro s rs r s' hpc hA hv
  have hcode := hk.code_is hD
  have hf := Valid.fault hv
  simp only [ann, hf, Bool.false_eq_true, false_and, or_false, true_and] at hA
  obtain ⟨h32, hm, hr1, a, rs0, v, w, h7, hB, rfl⟩ := hA
  obtain ⟨⟨mt, cs⟩, hv⟩ := valid_line (i := .tcLd .s32x32b false [9] (.reg 7) 0 0) (by simp [hcode, hpc, body]) hv
  obtain ⟨a', ha', ls, hls, hcs1, hcs2, hv⟩ := tcLdStep_cases hv
  have ha : a = a' := by simpa [TState.val, h7] using ha'
  subst a'
  simp only [tcCells_length hls, List.length_singleton, Bool.false_eq_true, ↓reduceIte, mul_one] at hcs1
  obtain ⟨⟨x, mm⟩, rfl⟩ := List.length_eq_one_iff.1 hcs1
  have hx : Loaded 4 x mm := hcs2 _ (List.mem_singleton_self _)
  simp only [Nat.add_zero, tcPack, List.map_cons, List.map_nil] at hls hv
  rcases tcIssue_cases hv with ⟨hok, rfl, rfl⟩ | ⟨hok, rfl, rfl⟩
  · refine ⟨⟨by simp [TState.adv, TState.set, hpc], ?_⟩, by simp [μ, TState.adv, TState.set, hpc, hf]⟩
    simp only [ann, TState.adv, TState.set, hpc, hm, List.zip_cons_cons, List.zip_nil_left, List.foldl_cons,
      List.foldl_nil]
    refine ⟨h32, by simp, by simp [hr1], a, mm, by simp [h7], by simp, .inl ⟨by simpa using hf,
      rs0, v, w, mt.1, mt.2.1, mt.2.2, ls, x, hB, hls, hx, ?_⟩⟩
    simp [tld, tldU, sync, syncEvs, meetEv, hm, hpc]
  · refine ⟨⟨by simp [hpc], ?_⟩, by simp [μ, hpc, hf]⟩
    simp only [ann, hpc, hm]
    refine ⟨h32, by simp, hr1, a, rs0, v, w, h7, hB, .inr ⟨by simp, mt.1, ls, x, mm,
      by simpa [MeetOk, hpc] using hok, hls, hx, ?_⟩⟩
    simp [tldBad, tldU, meetEv, hm, hpc]

set_option maxHeartbeats 1000000 in
/-- Line 3: `tcgen05.alloc`. -/
theorem step3 : Step env (vals (.tid .x)) 3 := by
  intro s rs r s' hpc hA hv
  have hcode := hk.code_is hD
  have hf := Valid.fault hv
  simp only [ann, hf, Bool.false_eq_true, false_and, or_false, true_and] at hA
  obtain ⟨h32, hm, hr1, hr2, rfl⟩ := hA
  obtain ⟨⟨mt, v, b, u, w, w', pv, blk⟩, hv⟩ := valid_line (i := .alloc (.shared 1160) (.imm 32))
    (by simp [hcode, hpc, body]) hv
  simp [Instr.step, nUnits, halloc, TState.val, hw, hta, (hk.pair hD.paired), Env.sides, Side.own] at hv
  obtain ⟨rs', hrs', hv⟩ := tcStep_cases hv
  rcases hv with ⟨hok, rfl, rfl⟩ | ⟨hok, rfl, rfl⟩
  · refine ⟨⟨by simp [TState.adv, hpc], ?_⟩, by simp [μ, TState.adv, hpc, hf]⟩
    simp only [ann, TState.adv, hpc, hm]
    refine ⟨hf, h32, by simp, hr1, hr2, ?_⟩
    rw [hlead h32] at hrs'
    by_cases ht0 : vals (.tid .x) = 0
    · simp [ht0, Option.bind_eq_some_iff, guard] at hrs'
      obtain ⟨hfit, cs, hcs, rfl⟩ := hrs'
      exact ⟨mt.1, mt.2.1, mt.2.2, b, v, u, cs, w, w', fun _ => ⟨hfit, hcs⟩,
        by simp [alloc, grant, sync, syncEvs, meetEv, hm, hpc, ht0]⟩
    · simp only [ht0, decide_false, Bool.false_eq_true, ite_false, Option.some.injEq] at hrs'
      subst hrs'
      exact ⟨mt.1, mt.2.1, mt.2.2, b, v, u, [], w, w', fun h => absurd h ht0,
        by simp [alloc, sync, syncEvs, meetEv, hm, hpc, ht0]⟩
  · refine ⟨⟨by simp [hpc], ?_⟩, by simp [μ, hpc, hf]⟩
    simp only [ann, hpc, hm]
    refine ⟨h32, by simp, hr1, hr2, .inr ⟨by simp, mt.1, by simpa [MeetOk, hpc] using hok, ?_⟩⟩
    simp [met1, meetEv, hm, hpc]

set_option maxHeartbeats 1000000 in
/-- Line 28: `tcgen05.dealloc`. -/
theorem step28 : Step env (vals (.tid .x)) 28 := by
  intro s rs r s' hpc hA hv
  have hcode := hk.code_is hD
  have hf := Valid.fault hv
  simp only [ann, hf, Bool.false_eq_true, false_and, or_false, true_and] at hA
  obtain ⟨h32, hm, a, rs0, i, u0, w0, u, w, h7, hS, rfl⟩ := hA
  obtain ⟨⟨mt, v, u', _, _⟩, hv⟩ := valid_line (i := .dealloc (.reg 7) (.imm 32)) (by simp [hcode, hpc, body]) hv
  simp [Instr.step, nUnits, halloc, TState.val, h7, Env.peerWait_unpaired (hk.pair hD.paired)] at hv
  obtain ⟨rs', hrs', hv⟩ := tcStep_cases hv
  rcases hv with ⟨hok, rfl, rfl⟩ | ⟨hok, rfl, rfl⟩
  · refine ⟨⟨by simp [TState.adv, hpc], ?_⟩, by simp [μ, TState.adv, hpc, hf]⟩
    simp only [ann, TState.adv, hpc, hm]
    refine ⟨hf, h32, by simp, a, rs0, i, u0, w0, u, w, mt.1, mt.2.1, mt.2.2, v, u', ?_⟩
    rw [hlead h32] at hrs'
    by_cases ht0 : vals (.tid .x) = 0
    · simp [ht0, Option.bind_eq_some_iff] at hrs'
      obtain ⟨cs, hcs, rfl⟩ := hrs'
      exact ⟨cs, hS, fun _ => hcs, by simp [dealloc, sync, syncEvs, meetEv, hm, hpc, ht0]⟩
    · simp only [ht0, decide_false, Bool.false_eq_true, ite_false, Option.some.injEq] at hrs'
      subst hrs'
      exact ⟨[], hS, fun h => absurd h ht0, by simp [dealloc, sync, syncEvs, meetEv, hm, hpc, ht0]⟩
  · refine ⟨⟨by simp [hpc], ?_⟩, by simp [μ, hpc, hf]⟩
    simp only [ann, hpc, hm]
    refine ⟨h32, by simp, a, rs0, i, u0, w0, u, w, h7, hS, .inr ⟨by simp, mt.1,
      by simpa [MeetOk, hpc] using hok, ?_⟩⟩
    simp [met1, meetEv, hm, hpc]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 20000 in
/-- **The annotation holds of every run**, each step lowering the measure. -/
theorem annot (ht : vals (.tid .x) < 64) : Annot env (A env (vals (.tid .x))) μ := by
  have hcode := hk.code_is hD
  have hq4 : env.bytes (.sp .param) 4 4 524288 = some q4 :=
    hk.bytes_is hD (q := params[1]) (by simp [params])
  have hp8 : env.bytes (.sp .param) 8 8 262144 = some p8 :=
    hk.bytes_is hD (q := params[0]) (by simp [params])
  have ht32 : vals (.tid .x) < 2 ^ 32 := by omega
  have hR : ∀ k ∈ [3, 13, 18, 19, 26, 28, 39, 40, 41], Step env (vals (.tid .x)) k := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨step3 hk hD hw hlead hta hfull hfullc htile halloc, step13 hk hD hw hlead hta hfull hfullc htile halloc,
      step18 hk hD hw hlead hta hfull hfullc htile halloc, step19 hk hD hw hlead hta hfull hfullc htile halloc,
      step26 hk hD hw hlead hta hfull hfullc htile halloc, step28 hk hD hw hlead hta hfull hfullc htile halloc,
      step39 hk hD hw hlead hta hfull hfullc htile halloc, step40 hk hD hw hlead hta hfull hfullc htile halloc,
      step41 hk hD hw hlead hta hfull hfullc htile halloc⟩
  refine ⟨⟨by simp [Env.start, hk.entry], by simp [Env.start, hk.entry, ann, hk.initial_is hD]⟩, ?_⟩
  clear hD
  rintro s rs r s' ⟨hle, hA⟩ hv
  have hf := Valid.fault hv
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle
  interval_cases k
  case «3» => exact hR 3 (by simp) hpc hA hv
  case «13» => exact hR 13 (by simp) hpc hA hv
  case «18» => exact hR 18 (by simp) hpc hA hv
  case «19» => exact hR 19 (by simp) hpc hA hv
  case «26» => exact hR 26 (by simp) hpc hA hv
  case «28» => exact hR 28 (by simp) hpc hA hv
  case «39» => exact hR 39 (by simp) hpc hA hv
  case «40» => exact hR 40 (by simp) hpc hA hv
  case «41» => exact hR 41 (by simp) hpc hA hv
  case «44» => exfalso; unfold Valid at hv; simp [hcode, hpc, body] at hv
  all_goals clear hR
  all_goals try (simp [ann] at hA; done)
  case «0» | «1» | «2» | «4» | «5» | «6» | «7» | «8» | «9» | «10» | «11» | «12» =>
    kstep hcode hpc hv [A, ann, μ, TState.adv, TState.set, TState.val, e, ini, ld, st, fn, body,
      gt_flag ht32, ne_flag ht32, iter, Exits, runBody, gt, ne, F14, mbCount_one, shl_t ht, add_t ht, mul_t ht,
      tile_addr ht, m14]
    all_goals try omega
  case «15» | «16» | «17» | «20» | «21» | «22» | «23» | «24» | «27» | «29» | «30» | «32» | «33» | «34» | «35» | «36» |
      «37» | «38» | «42» =>
    kstep hcode hpc hv [A, ann, μ, TState.adv, TState.set, TState.val, e, ld, st, fn, wt, ex, body,
      gt_flag ht32, ne_flag ht32, iter, Exits, runBody, gt, ne, mul_t ht, m14, glob_addr]
    all_goals try omega
  case «14» | «25» | «31» =>
    kstep hcode hpc hv [A, ann, μ, TState.adv, TState.set, TState.val, e, ld, st, fn, wt, ex, body,
      gt_flag ht32, ne_flag ht32, iter, Exits, runBody, gt, ne, mul_t ht, B15, S27, W42, commit, m14]

end Thread

/-! ## The launch -/

/-- The launches: one CTA of 64 threads (two warps), the output allocation `out` (its base the first parameter), the
fill word `fill` (the second). Fixed, each for a reason. One CTA: the kernel's output address is `out + 4·%tid.x`, no
`%ctaid`, so in a grid every CTA's lane `t` would store word `t`, a race between CTAs; the kernel is a one-CTA kernel.
64 threads: the job's fixed launch. Any block of 33 to 1024 threads runs the same code, the threads from 64 on taking
the path `ann` gives every thread of warp 1 but thread 32 (meeting the barriers only); such a launch is not proved here.
A block of 32 or fewer has no thread 32 to issue the multiply, and warp 0 waits for `full` forever. -/
abbrev launch (fill : Nat) (out : Alloc) : KLaunch := KLaunch.line 1 64 0 [out.base, fill] [out]

/-- A launch's thread. -/
abbrev Th (fill : Nat) (out : Alloc) := Fin (launch fill out).nctas × Fin (launch fill out).nthreads

/-- The kernel's shared bytes as its decode places them: the address word and the mbarrier in the CTA's window, the
mbarrier in the cluster's; each access aligned. -/
theorem decoded_sh : (decodeKernelText text).toOption.map (fun d =>
    ((d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .shared) 4 1160).isSome, (List.range 4).mapM fun j => d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .shared) 1 (1160 + j),
     (d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .shared) 8 1152).isSome, (List.range 8).mapM fun j => d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .shared) 1 (1152 + j))) =
    some (true, some ta4, true, some full8) := by
  native_decide

theorem decoded_shc : (decodeKernelText text).toOption.map (fun d =>
    ((d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 .cluster 8 1152).isSome, (List.range 8).mapM fun j => d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 .cluster 1 (1152 + j))) =
    some (true, some full8) := by
  native_decide

/-- Each lane's word of the block, at `1024 + 4t`. -/
theorem decoded_tile : (decodeKernelText text).toOption.map (fun d =>
    (List.range 32).map fun t => ((d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .shared) 4 (1024 + 4 * t)).isSome,
        (List.range 4).mapM fun j => d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .shared) 1 (1024 + 4 * t + j))) =
    some ((List.range 32).map fun t => (true, some (tile4 t))) := by
  native_decide

/-- It names no `.extern .shared` array, so it reads no dynamic shared memory (`KDecoded.vars_none`). -/
theorem decoded_ext : (decodeKernelText text).toOption.map (·.ext) = some none := by native_decide

section Launch

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {fill : Nat} {out : Alloc}
include hd

set_option maxRecDepth 100000 in
/-- A launch thread's shared bytes. -/
theorem env_sh (t : Nat) : ((launch fill out).env d 0 t).bytes (.sp .shared) 4 4 1160 = some ta4 ∧
    ((launch fill out).env d 0 t).bytes (.sp .shared) 8 8 1152 = some full8 ∧
    ((launch fill out).env d 0 t).bytes .cluster 8 8 1152 = some full8 ∧
    ∀ t' < 32, ((launch fill out).env d 0 t).bytes (.sp .shared) 4 4 (1024 + 4 * t') = some (tile4 t') := by
  have h := decoded_sh
  rw [hd] at h
  simp only [Except.toOption, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
  have h' := decoded_shc
  rw [hd] at h'
  simp only [Except.toOption, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h'
  have hw := decoded_tile
  rw [hd] at hw
  simp only [Except.toOption, Option.map_some, Option.some.injEq] at hw
  have hv : ∀ n, d.vars n = d.V := KDecoded.vars_none (by simpa [hd, Except.toOption] using decoded_ext)
  have ht : ∀ w al n, w = .sp .shared ∨ w = .cluster →
      d.V.locateIn ((launch fill out).clusters) 0 t w al n = d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 w al n := by
    rw [KLaunch.clusters, show (launch fill out).cluster = (1, 1, 1) from rfl]
    rintro w al n (rfl | rfl)
    · simp only [Vars.locateIn, Clusters.rank_zero, Vars.locate_shared_tid d.V _ t 0]
    · simp only [Vars.locateIn, PTX.vol, Nat.mul_one]
      by_cases h0 : n / PTX.ctaSharedWindow < 1
      · have h1 : n / PTX.ctaSharedWindow = 0 := Nat.lt_one_iff.mp h0
        simp only [h1, Nat.zero_lt_one, ↓reduceIte, Clusters.cta_one, Vars.locate_shared_tid d.V _ t 0]
      · simp only [h0, ↓reduceIte]
  have hs := fun al n => ht (.sp .shared) al n (.inl rfl)
  have hc := fun al n => ht .cluster al n (.inr rfl)
  refine ⟨?_, ?_, ?_, fun t' ht' => ?_⟩
  · simp only [Env.bytes, KLaunch.env, Front.threadEnv, KLaunch.locate, hv, hs, h.1, h.2.1, guard, ite_true, pure_bind]
  · simp only [Env.bytes, KLaunch.env, Front.threadEnv, KLaunch.locate, hv, hs, h.2.2.1, h.2.2.2, guard, ite_true, pure_bind]
  · simp only [Env.bytes, KLaunch.env, Front.threadEnv, KLaunch.locate, hv, hc, h'.1, h'.2, guard, ite_true, pure_bind]
  · have hu := congrArg (·[t']?) hw
    simp only [List.getElem?_map, List.getElem?_range ht', Option.map_some, Option.some.injEq, Prod.mk.injEq] at hu
    simp only [Env.bytes, KLaunch.env, Front.threadEnv, KLaunch.locate, hv, hs, hu.1, hu.2, guard, ite_true, pure_bind]

omit hd in
/-- A launch thread of warp 0 performs the allocator's instructions exactly when it is lane 0 (`Env.leads`: every
lane of the warp is launched). -/
theorem env_leads (t : Nat) (ht : t < 32) : ((launch fill out).env d 0 t).leads = decide (t = 0) := by
  have hl : ((launch fill out).env d 0 t).lanes = 2 ^ 32 - 1 := by
    simp only [KLaunch.env_lanes, KLaunch.nthreads, PTX.vol, KLaunch.line, Nat.mul_one]
    rw [List.filter_eq_self.2 (fun k hk => decide_eq_true (by have := List.mem_range.1 hk; omega))]
    decide
  simp only [Env.leads, hl, Env.lane]
  have : (List.finRange 32).find? (fun k => (2 ^ 32 - 1 : Nat).testBit k.val) = some 0 := by decide
  rw [this]
  simp only [KLaunch.env, Front.threadEnv, Option.some.injEq, decide_eq_decide]
  constructor
  · intro h; have := congrArg Fin.val h; simp at this; omega
  · intro h; subst h; rfl

/-- **Every thread's annotation**, at its `%tid.x`. -/
theorem th_annot (th : Th fill out) :
    Annot ((launch fill out).env d th.1 th.2) (A ((launch fill out).env d th.1 th.2) th.2) μ := by
  have ht : (th.2 : Nat) < 64 := KLaunch.tid_lt th.2
  obtain ⟨hta, hfull, hfullc, htile⟩ := env_sh hd (fill := fill) (out := out) th.2
  refine KLaunch.line_th (Q := fun env _ t => env.window = 0 → (t < 32 → env.leads = decide (t = 0)) →
      env.bytes (.sp .shared) 4 4 1160 = some ta4 → env.bytes (.sp .shared) 8 8 1152 = some full8 →
      env.bytes .cluster 8 8 1152 = some full8 →
      (t < 32 → env.bytes (.sp .shared) 4 4 (1024 + 4 * t) = some (tile4 t)) → env.alloc = some (.alloc 0) →
      t < 64 → Annot env (A env t) μ)
    (fun _ _ hk _ _ hw hl ha hf hc htl hal ht => annot hk (KDecoded.is_of decoded hd) hw hl ha hf hc htl hal ht)
    (by norm_num) (by norm_num) th (by simp only [KLaunch.env, Front.threadEnv, KLaunch.clusters, KLaunch.line, Clusters.rank_one, Nat.zero_mul]) ?_ ?_ ?_ ?_ ?_ ?_ ht
  all_goals rw [KLaunch.line_cta th.1]
  exacts [env_leads (d := d) _, hta, hfull, hfullc, fun h => htile _ h, rfl]

end Launch

#print axioms annot
#print axioms th_annot

end Lachesis.MmaHandoff
