import Proofs.Kit.Finish
import Proofs.Kit.Realizable
import Proofs.Kit.Warp.Later
import Proofs.Kit.Warp.Sites

/-!
# A hand-off between two warps through `bar.sync`

**What is proved** (`claim`). Take any launch of one CTA with a 1-D block of 33 to 1,024 threads that the contract
admits, whose pointer argument names a 4-byte-aligned word inside an allocation. The kernel is safe (`Prog.Safe`): no
run with an admitted execution, stopped anywhere, leaves a thread where no step is valid; every thread's run is
bounded (by 29 steps, `ends`); no admitted execution of runs stopped anywhere goes wrong, and none of complete runs
faults (a race included); and the program does not hang, under fair scheduling (D-FAIR). In every admitted execution
of complete runs, the word's last write in coherence order is a store of 1, the value thread 0 put in shared memory
before the barrier, and it is the word's only write besides its initial value. Complete runs with an admitted
execution exist.

**The kernel** (`text`, as `nvcc` writes it).
Thread 0 stores 1 to a shared word `s`. Every thread meets at `bar.sync 0`. Thread 32, the first thread of warp 1,
loads `s` and stores what it read through the pointer argument. The barrier makes thread 0's store visible to that load:
a `bar.sync` synchronizes with the `bar.sync` of every other thread at the same barrier (S:7273–7274).

**The launch contract** (`KLaunch.Admits`, for `launch`): one CTA, a block of `B` threads along `x` (`0 < B ≤ 1024`),
no dynamic shared memory and no stated cluster shape; the argument `p` fits its parameter; the allocations lie below
`2^64`, disjoint from each other and from the kernel's variables.

**The premises.** The pointer `p` is `A'.base + off` for an allocation `A'`, with `off + 4 ≤ A'.size` and `p % 4 = 0`.
`claim` and `output` take `32 < B`. `safe` holds for every `B` the contract admits, from three parts:
* `defined`: nothing is stuck (`¬Prog.Undefined`);
* `no_fault`: no admitted execution of runs stopped anywhere is faulty (`Exec.Faulty`), since thread 0's store causes
  thread 32's load of `s` (`publish`); this needs no pointer premise;
* `ends`: no thread's run has more than 29 steps, and the program does not hang (`¬Prog.Hangs`); this needs no pointer
  premise.
With at most 32 threads no thread has `%tid.x = 32` and nothing writes the word, so `output` says nothing there.

**The limits.** A block whose `ntid.y` or `ntid.z` exceeds 1 has several threads with `%tid.x = 0`, each storing to `s`
before the barrier, so it races: `BarHandoffTwins.TwoD.twoD_bad` exhibits the race at the block `(32, 2, 1)`. A grid of
more than one CTA with more than 32 threads per CTA has every CTA's thread 32 store to the word; it is left out and not
decided. Also left out: such grids with at most 32 threads per CTA, which write no global
memory, and launches whose pointer names no word inside an allocation, since `defined` takes the pointer premises
even where no thread uses the pointer.

**The proof.** The kernel supplies its decode (`decoded`, one `native_decide`), an annotation and progress for each
line, which of its records access what (`dshape`), and its loads' values. At the barrier's line the annotation allows
a meeting whose checks failed, which no execution with `Prog.Met` keeps. The barrier itself is handled by the general
part: `Proofs/Kit/Phased.lean` (no race given the rounds, no hang), `Proofs/Kit/Round.lean` (an access of an earlier
round causes one of a later round) and `Proofs/Kit/Finish.lean` (an admitted execution of finished runs).
-/

namespace Lachesis.BarHandoff

open Lachesis Lachesis.Front Lachesis.Exec

set_option linter.unusedSectionVars false

/-- The kernel's text. -/
def text : String := ".version 9.0
.target sm_90
.address_size 64

.visible .entry toy_bar(.param .u64 toy_bar_param_0)
{
	.reg .pred 	%p<3>;
	.reg .b32 	%r<4>;
	.reg .b64 	%rd<3>;
	.shared .align 4 .u32 s;

	mov.u32 	%r1, %tid.x;
	setp.ne.s32 	%p1, %r1, 0;
	@%p1 bra 	$L__BB0_2;
	mov.u32 	%r2, 1;
	st.shared.u32 	[s], %r2;
$L__BB0_2:
	bar.sync 	0;
	setp.ne.s32 	%p2, %r1, 32;
	@%p2 bra 	$L__BB0_4;
	ld.shared.u32 	%r3, [s];
	ld.param.u64 	%rd1, [toy_bar_param_0];
	cvta.to.global.u64 	%rd2, %rd1;
	st.global.u32 	[%rd2], %r3;
$L__BB0_4:
	ret;
}
"

/-- The code (`%tid.x` in register 0): line 4 thread 0's store, line 5 the `bar.sync`, line 8 thread
32's load, line 11 its store. -/
def body : List (Guard Reg × Instr Reg) :=
  [(none, .alu .mov 1 [.reg 0]), (none, .alu (.setp .ne 32 true) 2 [.reg 1, .imm 0]), (some (2, true), .bra 5),
   (none, .alu .mov 3 [.imm 1]), (none, .st .weak (.sp .shared) 4 (.shared 1024) [.reg 3]),
   (none, .bar (.imm 0) (.imm 0) .sync), (none, .alu (.setp .ne 32 true) 4 [.reg 1, .imm 32]), (some (4, true), .bra 12),
   (none, .ld .weak (.sp .shared) 4 [5] (.shared 1024)),
   (none, .ld .weak (.sp .param) 8 [6] (.imm (2 ^ 18))), (none, .alu .mov 7 [.reg 6]),
   (none, .st .weak (.sp .global) 4 (.disp 7 64 0) [.reg 5]), (none, .exit), (none, .exit)]

def params : List Var := [{ name := "toy_bar_param_0", space := .param, base := 2 ^ 18, size := 8, align := 8 }]

/-- The shared word's bytes in CTA 0, and the parameter's. -/
def s4 : List Loc := (List.range 4).map (.byte "s" (some (0, none)))
def p8 : List Loc := (List.range 8).map (.byte "toy_bar_param_0" none)

/-- **The decode, from the text**: the body, the initial `%tid.x`, the parameter, no declared global, the
parameter's bytes (`KDecoded.Is`); and no `.extern .shared` array, and `s`'s bytes in CTA 0's window. -/
theorem decoded : checkText text body [.tid .x] params = true := by native_decide
theorem decoded_s : (decodeKernelText text).toOption.map (fun d =>
    (d.ext, (d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .shared) 4 1024).isSome,
      (List.range 4).mapM fun j => d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .shared) 1 (1024 + j))) = some (none, true, some s4) := by
  native_decide

/-- The decode's variables have distinct names (`Warp.param_reads`' premise). -/
theorem names : (decodeKernelText text).toOption.map (fun d => decide (d.V.vars.map (·.name)).Nodup) = some true := by
  native_decide

/-! ## A thread -/

/-- The records: a register-only line's, thread 0's store, thread 32's loads and store, the exit (the barrier's are
`barRec` and `badRec`). -/
def e : StepOut Loc := ⟨[], []⟩
def stS : StepOut Loc := ⟨[[.acc ⟨s4, .write .weak 1⟩]], []⟩
def ldS (v : Val) : StepOut Loc := ⟨[[.acc ⟨s4, .read .weak .ret v⟩]], []⟩
def ldP (q : Val) : StepOut Loc := ⟨[[.acc ⟨p8, .read .weak .ret q⟩]], []⟩
def stG (ls : List Loc) (n : Nat) : StepOut Loc := ⟨[[.acc ⟨ls, .write .weak (n % 2 ^ 32)⟩]], []⟩
def ex : StepOut Loc := ⟨[[.exit]], []⟩

/-- The records before the barrier: thread 0's with its store. -/
def pre (t : Nat) : List (StepOut Loc) := if t = 0 then [e, e, e, e, stS] else [e, e, e]

/-- **The code's annotation**, line by line, for the thread whose `%tid.x` is `t`: the records so far and the registers
later lines read. At the barrier's line the thread is before its meeting or after a meeting whose checks failed, where
it stays. Line 15 is the exited state. -/
def ann (env : Env Reg Loc) (t : Nat) : Nat → TState Reg → List (StepOut Loc) → Prop
  | 0, s, rs => s.fault = false ∧ s.meets = 0 ∧ rs = [] ∧ s.regs 0 = some t
  | 1, s, rs => s.fault = false ∧ s.meets = 0 ∧ rs = [e] ∧ s.regs 1 = some t
  | 2, s, rs => s.fault = false ∧ s.meets = 0 ∧ rs = [e, e] ∧ s.regs 1 = some t ∧
      s.regs 2 = some (if t = 0 then 0 else 1)
  | 3, s, rs => s.fault = false ∧ s.meets = 0 ∧ t = 0 ∧ rs = [e, e, e] ∧ s.regs 1 = some t
  | 4, s, rs => s.fault = false ∧ s.meets = 0 ∧ t = 0 ∧ rs = [e, e, e, e] ∧
      s.regs 1 = some t ∧ s.regs 3 = some 1
  | 5, s, rs => s.meets = 0 ∧ s.regs 1 = some t ∧
      ((s.fault = false ∧ rs = pre t) ∨ (s.fault = true ∧ ∃ i, (i.all (·.site == 5) && i.all (·.arg == 0)) = false ∧ rs = pre t ++ [badRec env 0 5 i]))
  | 6, s, rs => s.fault = false ∧ s.regs 1 = some t ∧ ∃ i u0 w0 u w, rs = pre t ++ [barRec env 0 5 i u0 w0 u w]
  | 7, s, rs => s.fault = false ∧ s.regs 4 = some (if t = 32 then 0 else 1) ∧
      ∃ i u0 w0 u w, rs = pre t ++ [barRec env 0 5 i u0 w0 u w, e]
  | 8, s, rs => s.fault = false ∧ t = 32 ∧ ∃ i u0 w0 u w, rs = pre t ++ [barRec env 0 5 i u0 w0 u w, e, e]
  | 9, s, rs => s.fault = false ∧ t = 32 ∧ ∃ i u0 w0 u w v n, Loaded 4 v n ∧ s.regs 5 = some n ∧
      rs = pre t ++ [barRec env 0 5 i u0 w0 u w, e, e, ldS v]
  | 10, s, rs => s.fault = false ∧ t = 32 ∧ ∃ i u0 w0 u w v n q m, Loaded 4 v n ∧ Loaded 8 q m ∧ s.regs 5 = some n ∧
      s.regs 6 = some m ∧ rs = pre t ++ [barRec env 0 5 i u0 w0 u w, e, e, ldS v, ldP q]
  | 11, s, rs => s.fault = false ∧ t = 32 ∧ ∃ i u0 w0 u w v n q m, Loaded 4 v n ∧ Loaded 8 q m ∧ s.regs 5 = some n ∧
      s.regs 7 = some m ∧ rs = pre t ++ [barRec env 0 5 i u0 w0 u w, e, e, ldS v, ldP q, e]
  | 12, s, rs => s.fault = false ∧ ((t = 32 ∧ ∃ i u0 w0 u w v n q m ls, Loaded 4 v n ∧ Loaded 8 q m ∧
      env.bytes (.sp .global) 4 4 (m % 2 ^ 64) = some ls ∧ rs = pre t ++ [barRec env 0 5 i u0 w0 u w, e, e, ldS v, ldP q, e, stG ls n]) ∨
      (t ≠ 32 ∧ ∃ i u0 w0 u w, rs = pre t ++ [barRec env 0 5 i u0 w0 u w, e, e]))
  | 14, s, rs => s.fault = false ∧ ((t = 32 ∧ ∃ i u0 w0 u w v n q m ls, Loaded 4 v n ∧ Loaded 8 q m ∧
      env.bytes (.sp .global) 4 4 (m % 2 ^ 64) = some ls ∧
      rs = pre t ++ [barRec env 0 5 i u0 w0 u w, e, e, ldS v, ldP q, e, stG ls n, ex]) ∨
      (t ≠ 32 ∧ ∃ i u0 w0 u w, rs = pre t ++ [barRec env 0 5 i u0 w0 u w, e, e, ex]))
  | _, _, _ => False

/-- The annotation at the state's line, no line past the exited one. -/
def A (env : Env Reg Loc) (t : Nat) (s : TState Reg) (rs : List (StepOut Loc)) : Prop := s.pc ≤ 14 ∧ ann env t s.pc s rs

/-- Twice the lines left, less one after a failed meeting. -/
def μ (s : TState Reg) : Nat := 2 * (14 - s.pc) + (if s.fault then 0 else 1)

/-- The guards: `setp.ne` of two numbers below `2^32` is zero exactly where they are equal. -/
theorem flag {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    AluOp.apply (.setp .ne 32 true) [a, b] = if a = b then 0 else 1 := by
  simp only [AluOp.apply, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Cmp.on, Cmp.test, toInt]
  by_cases h : a = b
  · subst h; simp
  · rw [ite_eq_right_iff.2 (fun h' => absurd h' h)]
    split_ifs <;> simp_all <;> omega

/-- The shared word's bytes, in a thread environment of CTA 0, from a decode's own (`decoded_s`, or a variant's in
`Twins.lean`). -/
theorem bytes_s {text' : String} (hs : (decodeKernelText text').toOption.map (fun d =>
    (d.ext, (d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .shared) 4 1024).isSome,
      (List.range 4).mapM fun j => d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .shared) 1 (1024 + j))) = some (none, true, some s4))
    {d : KDecoded} (hd : decodeKernelText text' = .ok d) (ℓ : KLaunch) (t : Nat) :
    (ℓ.env d 0 t).bytes (.sp .shared) 4 4 ((ℓ.env d 0 t).window + 1024) = some s4 := by
  rw [hd] at hs
  simp only [Except.toOption, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
  have ht : ∀ (K : Clusters) al n, d.V.locateIn K 0 t (.sp .shared) al n = d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .shared) al n := fun K al n => by
    simp only [Vars.locateIn, Clusters.rank_zero, Vars.locate_shared_tid d.V 0 t 0]
  simp only [Env.bytes, KLaunch.env, Front.threadEnv, KLaunch.locate, KDecoded.vars_none hs.1, Clusters.rank_zero, Nat.zero_mul, Nat.zero_add, ht, hs.2.1, hs.2.2, guard,
    ite_true, pure_bind]

/-- The parameter's bytes, in a thread environment of a decode of this kernel or a variant (`Twins.lean`). -/
theorem bytes_p {env : Env Reg Loc} {d : KDecoded} {vals : PTX.SReg → Nat} (hk : KEnv env d vals)
    {c : List (Guard Reg × Instr Reg)} (hD : d.Is c [.tid .x] params) : env.bytes (.sp .param) 8 8 (2 ^ 18) = some p8 :=
  hk.bytes_is hD (q := params[0]) (by simp [params])

section Thread

variable {env : Env Reg Loc} {d : KDecoded} {vals : PTX.SReg → Nat} (hk : KEnv env d vals)
  (hD : d.Is body [.tid .x] params) (hs : env.bytes (.sp .shared) 4 4 (env.window + 1024) = some s4)
include hk hD hs

/-- **The annotation holds of every run**, each step lowering the measure; the barrier's step is `barSync_step`. -/
theorem annot (ht : vals (.tid .x) < 2 ^ 32) : Annot env (A env (vals (.tid .x))) μ := by
  have hcode := hk.code_is hD
  have hp := bytes_p hk hD
  refine ⟨⟨by simp [Env.start, hk.entry], by simp [Env.start, hk.entry, ann, hk.initial_is hD]⟩, ?_⟩
  rintro s rs r s' ⟨hle, hA⟩ hv
  have hf := Valid.fault hv
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle
  by_cases h6 : k = 5
  · subst h6
    simp only [ann] at hA
    obtain ⟨hm, hr1, hA⟩ := hA
    obtain rfl : rs = pre (vals (.tid .x)) := by rcases hA with ⟨-, h⟩ | ⟨h, -⟩ <;> simp_all
    rcases barSync_step (by simp [hcode, hpc, body]) hm hv with ⟨i, u0, w0, u, w, -, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩
    · refine ⟨⟨by simp [TState.adv, hpc], ?_⟩, by simp [μ, TState.adv, hpc, hf]⟩
      simp only [ann, TState.adv, hpc, hf, hr1, true_and]
      exact ⟨i, u0, w0, u, w, rfl⟩
    · refine ⟨⟨by simp [hpc], ?_⟩, by simp [μ, hpc, hf]⟩
      simp only [ann, hpc, hm, hr1, true_and]
      exact .inr ⟨i, by simpa [hpc] using hi, rfl⟩
  interval_cases k
  all_goals try (simp [ann] at hA; done)
  all_goals kstep hcode hpc hv [A, ann, μ, TState.adv, TState.set, TState.num, TState.val, e, stS, ldS, ldP, stG, ex,
    pre, body, hf, flag ht]

set_option maxHeartbeats 2000000 in
/-- **Progress**: at every annotated state not exited a step is valid, its loads reading what `f` picks: at the
barrier's line, where no meeting failed, `barRec` of an instance `ins` offering line 5 everywhere (`MeetOk`); at the
store, where its address names bytes. Only the barrier's line steps by a barrier's record. -/
theorem progress (ht : vals (.tid .x) < 2 ^ 32) (f : List Loc → Val) (ins : Offers) (hins : (ins.all (·.site == 5) = true ∧ ins.all (·.arg == 0) = true))
    (u0 w0 u w : Val) {s : TState Reg} {rs : List (StepOut Loc)} (hA : A env (vals (.tid .x)) s rs) (hx : ¬Exited env s)
    (h6 : s.pc = 5 → s.fault = false)
    (h12 : s.pc = 11 → (env.bytes (.sp .global) 4 4 (s.num env (.disp 7 64 0))).isSome) :
    ∃ r s', Valid env s r s' ∧ ReadsBy f r ∧ (s.pc = 5 → r = barRec env 0 5 ins u0 w0 u w) ∧
      ((∃ m c i u0 w0 u w, r = barRec env m c i u0 w0 u w) ∨ (∃ i, r = badRec env 0 5 i) → s.pc = 5) := by
  have hcode := hk.code_is hD
  have hp := bytes_p hk hD
  obtain ⟨hle, hA⟩ := hA
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle h6 h12
  by_cases hk6 : k = 5
  · subst hk6
    have hf := h6 rfl
    simp only [ann] at hA
    obtain ⟨hm, -, -⟩ := hA
    have hb : full.testBit env.lane.val = true := by
      simp only [full, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]; exact env.lane.isLt
    refine ⟨barRec env 0 5 ins u0 w0 u w, { s with meets := s.meets + 1 }.adv, ?_, by simp [ReadsBy, barRec],
      fun _ => rfl, fun _ => hpc⟩
    unfold Valid
    simp only [hcode, hpc, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.getElem?_cons_succ,
      List.getElem?_cons_zero, body]
    refine ⟨((ins, u0, w0), u, w), ?_⟩
    simp [step, hf, Guard.eval, TState.val, Instr.step, meetStep,
      Instr.mask, full, MeetOk, ArgOk, hb, hins, hpc, barRec, syncEvs, barEvs, meetEv, hm, TState.barId, TState.num, Env.barCount]
  · interval_cases k
    all_goals try (simp [ann] at hA; done)
    all_goals kprog hcode hpc (fun r => ReadsBy f r ∧ (s.pc = 5 → r = barRec env 0 5 ins u0 w0 u w) ∧
      ((∃ m c i u0 w0 u w, r = barRec env m c i u0 w0 u w) ∨ (∃ i, r = badRec env 0 5 i) → s.pc = 5))
      [A, ann, Exited, body, pre, flag ht, barRec, badRec]

end Thread

/-! ## The launch -/

/-- The launches: a one-dimensional block of one CTA, `B` threads (`KLaunch.line`), the pointer `p`. -/
abbrev launch (B p : Nat) (allocs : List Alloc) : KLaunch := KLaunch.line 1 B 0 [p] allocs

/-- A launch's thread. -/
abbrev Th (B p : Nat) (allocs : List Alloc) := Fin (launch B p allocs).nctas × Fin (launch B p allocs).nthreads

/-- The word the pointer names: its four bytes, least significant first. -/
def word (a off : Nat) : List Loc := (List.range 4).map fun j => .heap a (off + j)

/-- **What a thread's access of bytes is**, by its record (its `i`-th): thread 0's store of `s`, before its barrier;
thread 32's load of `s`, its load of the parameter and its store through what that returned (its record 7), after it. -/
def DShape (env : Env Reg Loc) (t : Nat) (rs : List (StepOut Loc)) (i : Nat) (fp : List Loc) (a : Op Empty .thread) : Prop :=
  rs[i]? = some ⟨[[.acc ⟨fp, a⟩]], []⟩ ∧ ((t = 0 ∧ i = 4 ∧ rnd rs i = 0 ∧ fp = s4 ∧ a = .write .weak 1) ∨
    (t = 32 ∧ rnd rs i = 1 ∧ ((i = 6 ∧ fp = s4 ∧ ∃ v, a = .read .weak .ret v) ∨
      (i = 7 ∧ fp = p8 ∧ ∃ q, a = .read .weak .ret q) ∨
      (i = 9 ∧ ∃ n q m, a = .write .weak (n % 2 ^ 32) ∧ rs[7]? = some (ldP q) ∧ Loaded 8 q m ∧
        env.bytes (.sp .global) 4 4 (m % 2 ^ 64) = some fp))))

section Phases

variable {ℓ : KLaunch} {d : KDecoded} {c t : Nat} {s : TState Reg} {rs : List (StepOut Loc)}

/-- **Every annotated run is phased**, stopped anywhere, its one barrier at line 5, so at most one; complete, it made
the barrier. -/
theorem phased (hc : c = 0) (hA : A (ℓ.env d c t) t s rs) :
    PhasedUpTo (ℓ.env d c t) c (fun _ => 5) rs ∧ (rs.filter StepOut.isBar).length ≤ 1 ∧
      (s.pc = 14 → Phased (ℓ.env d c t) c (fun _ => 5) 1 rs) := by
  subst hc
  obtain ⟨hle, hA⟩ := hA
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle ⊢
  have hpre : Phased (ℓ.env d 0 t) 0 (fun _ => 5) 0 (pre t) := by
    simpa using Finish.ph_data (env := ℓ.env d 0 t) (c := 0) (site := fun _ => 5) (rs := []) (tl := pre t) .nil
      (by unfold pre; split <;> simp [StepOut.Data, Ev.Data, e, stS, s4])
  have hlen : ∀ {m rs}, Phased (ℓ.env d 0 t) 0 (fun _ => 5) m rs → (rs.filter StepOut.isBar).length = m :=
    fun h => (h.recs fun _ _ _ _ _ _ => rfl).1
  have h1 : ∀ {rs}, Phased (ℓ.env d 0 t) 0 (fun _ => 5) 1 rs →
      PhasedUpTo (ℓ.env d 0 t) 0 (fun _ => 5) rs ∧ (rs.filter StepOut.isBar).length ≤ 1 ∧
        (k = 14 → Phased (ℓ.env d 0 t) 0 (fun _ => 5) 1 rs) :=
    fun h => ⟨.inl ⟨1, h⟩, (hlen h).le, fun _ => h⟩
  have h0 : k ≠ 14 → ∀ {rs rs0}, Phased (ℓ.env d 0 t) 0 (fun _ => 5) 0 rs0 →
      (rs = rs0 ∨ ∃ ins, rs = rs0 ++ [badRec (ℓ.env d 0 t) 0 5 ins]) →
      PhasedUpTo (ℓ.env d 0 t) 0 (fun _ => 5) rs ∧ (rs.filter StepOut.isBar).length ≤ 1 ∧
        (k = 14 → Phased (ℓ.env d 0 t) 0 (fun _ => 5) 1 rs) := by
    rintro hk rs rs0 h (rfl | ⟨ins, rfl⟩)
    · exact ⟨.inl ⟨0, h⟩, by simp [hlen h], fun h' => absurd h' hk⟩
    · exact ⟨.inr ⟨0, _, _, h, rfl⟩, by simp [List.filter_append, hlen h, Phased.badRec_isBar],
        fun h' => absurd h' hk⟩
  interval_cases k <;> simp only [ann] at hA
  all_goals try casesm* _ ∨ _, _ ∧ _, ∃ _, _
  all_goals subst_vars
  all_goals first
    | refine h1 (Finish.ph_bar hpre ?_)
    | exact h0 (by decide) hpre (.inl rfl)
    | exact h0 (by decide) hpre (.inr ⟨_, rfl⟩)
    | refine h0 (by decide) (Finish.ph_data (rs := []) .nil ?_) (.inl rfl)
  all_goals simp [StepOut.Data, Ev.Data, e, ldS, ldP, stG, ex, s4, p8]
  all_goals exact fun l hl => .inl (KLaunch.bytes_plain ℓ d 0 _ 4 4 _ ‹_› l hl)

set_option maxHeartbeats 1000000 in
/-- **What an event of an annotated run is**: an access of bytes (`DShape`), the exit, or a barrier's event at a word
(an object's access or a meeting). -/
theorem dshape (hA : A (ℓ.env d c t) t s rs) {i k j : Nat} {x : Ev Loc} (hp : (i, k, j, x) ∈ positions rs) :
    (∃ fp a, k = 0 ∧ x = .acc ⟨fp, a⟩ ∧ DShape (ℓ.env d c t) t rs i fp a) ∨ x = .exit ∨
      ∃ l, (∀ p, ¬l.ByteAt p) ∧ ((∃ a, x = .acc ⟨[l], a⟩ ∧ a.obj = true) ∨ ∃ o ins, x = .meet l o ins) := by
  obtain ⟨hle, hA⟩ := hA
  obtain ⟨k', hpc⟩ : ∃ k', s.pc = k' := ⟨_, rfl⟩
  rw [hpc] at hA hle
  by_cases h0 : t = 0
  all_goals interval_cases k' <;> simp only [ann] at hA
  all_goals try casesm* _ ∨ _, _ ∧ _, ∃ _, _
  all_goals subst_vars
  all_goals simp_all [positions, posFrom, pre, e, stS, barRec, badRec, ldS, ldP, stG, ex, Finish.env_meet,
    Finish.env_bar]
  all_goals (casesm* _ ∨ _, _ ∧ _) <;> subst_vars <;>
    simp_all [DShape, rnd, StepOut.isBar, List.filter_cons, Op.obj, Upd.obj, Cond.obj, ldP]
  all_goals first | exact ⟨⟨_, rfl⟩, _, ‹_›⟩ | exact ⟨⟨_, rfl⟩, _, ‹_›, ‹_›⟩

/-- Thread 0 past its barrier made its store. -/
theorem t0_store {env : Env Reg Loc} (hA : A env 0 s rs) (h : 0 < rnd rs rs.length) : rs[4]? = some stS := by
  obtain ⟨hle, hA⟩ := hA
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle
  interval_cases k <;> simp only [ann] at hA
  all_goals try casesm* _ ∨ _, _ ∧ _, ∃ _, _
  all_goals subst_vars
  all_goals simp_all [pre, rnd, e, stS, badRec, StepOut.isBar]

end Phases

section Launch

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {B p : Nat} {allocs : List Alloc}
include hd

/-- **Every thread's annotation**, at its `%tid.x`. -/
theorem th_annot (hB : B ≤ 1024) (th : Th B p allocs) :
    Annot ((launch B p allocs).env d th.1 th.2) (A ((launch B p allocs).env d th.1 th.2) th.2) μ := by
  refine KLaunch.line_th (Q := fun env _ t => env.bytes (.sp .shared) 4 4 (env.window + 1024) = some s4 →
    Annot env (A env t) μ) (fun _ _ hk _ ht hs => annot hk (KDecoded.is_of decoded hd) hs ht) (by norm_num) hB th ?_
  rw [KLaunch.line_cta th.1]; exact bytes_s decoded_s hd _ _

/-- **Every thread's progress**, at its `%tid.x` (`progress`). -/
theorem th_progress (hB : B ≤ 1024) (th : Th B p allocs) (f : List Loc → Val) (ins : Offers)
    (hins : (ins.all (·.site == 5) = true ∧ ins.all (·.arg == 0) = true)) (u0 w0 u w : Val) {s : TState Reg} {rs : List (StepOut Loc)}
    (hAs : A ((launch B p allocs).env d th.1 th.2) th.2 s rs) (hx : ¬Exited ((launch B p allocs).env d th.1 th.2) s)
    (h6 : s.pc = 5 → s.fault = false) (h12 : s.pc = 11 → (((launch B p allocs).env d th.1 th.2).bytes (.sp .global) 4 4
      (s.num ((launch B p allocs).env d th.1 th.2) (.disp 7 64 0))).isSome) :
    ∃ r s', Valid ((launch B p allocs).env d th.1 th.2) s r s' ∧ ReadsBy f r ∧
      (s.pc = 5 → r = barRec ((launch B p allocs).env d th.1 th.2) 0 5 ins u0 w0 u w) ∧
      ((∃ m c i u0 w0 u w, r = barRec ((launch B p allocs).env d th.1 th.2) m c i u0 w0 u w) ∨
        (∃ i, r = badRec ((launch B p allocs).env d th.1 th.2) 0 5 i) → s.pc = 5) := by
  refine KLaunch.line_th (Q := fun env _ t => env.bytes (.sp .shared) 4 4 (env.window + 1024) = some s4 →
      ∀ s rs, A env t s rs → ¬Exited env s → (s.pc = 5 → s.fault = false) →
      (s.pc = 11 → (env.bytes (.sp .global) 4 4 (s.num env (.disp 7 64 0))).isSome) →
      ∃ r s', Valid env s r s' ∧ ReadsBy f r ∧ (s.pc = 5 → r = barRec env 0 5 ins u0 w0 u w) ∧
        ((∃ m c i u0 w0 u w, r = barRec env m c i u0 w0 u w) ∨ (∃ i, r = badRec env 0 5 i) → s.pc = 5))
    (fun _ _ hk _ ht hs _ _ hA hx h6 h12 => progress hk (KDecoded.is_of decoded hd) hs ht f ins hins u0 w0 u w hA hx h6 h12)
    (by norm_num) hB th ?_ s rs hAs hx h6 h12
  rw [KLaunch.line_cta th.1]; exact bytes_s decoded_s hd _ _

/-- A complete run ends at the exited line, 15. -/
theorem th_end (hB : B ≤ 1024) (th : Th B p allocs) {rs : List (StepOut Loc)} {s : TState Reg}
    (g : Run ((launch B p allocs).env d th.1 th.2) ((launch B p allocs).env d th.1 th.2).start rs s)
    (hxs : Exited ((launch B p allocs).env d th.1 th.2) s) : A ((launch B p allocs).env d th.1 th.2) th.2 s rs ∧ s.pc = 14 := by
  obtain ⟨hle, h⟩ := ((th_annot hd hB th).run g).1
  have hlen := KLaunch.line_th (Q := fun env _ _ => env.code.length = 14)
    (fun _ _ hk _ _ => by rw [hk.code_is (KDecoded.is_of decoded hd)]; simp [body]) (by norm_num) hB th
  have := List.getElem?_eq_none_iff.1 hxs
  exact ⟨⟨hle, h⟩, by simp only [hlen] at this; omega⟩

/-- The parameter's bytes start as the pointer's. -/
theorem init_p8 : ∀ j l, p8[j]? = some l → (launch B p allocs).init d l = .num (p / 256 ^ j % 256) :=
  KLaunch.init_locs (q := params[0]) (k := 8)
    (by rw [(KDecoded.is_of decoded hd).params]; simp [params, launch, KLaunch.line])

/-- **A parameter load returns the pointer**, in an admitted execution of records issued past failed lines too
(`Prog.Later`): no step writes a parameter's byte (`Warp.param_reads`), so its bytes' only writes are their initial
values. -/
theorem param_read (hp64 : p < 2 ^ 64) {rs : Th B p allocs → List (StepOut Loc)}
    (hL : ∀ t, Prog.Later (((launch B p allocs).prog d).env t) (((launch B p allocs).prog d).env t).start (rs t))
    {E : Type} {X : Exec (ids (Th B p allocs) Nat Nat Loc) E} (hx : ((launch B p allocs).prog d).Executes rs X)
    (hadm : X.Admitted) {r : E} {t : Th B p allocs} {i : Nat} {q : Val}
    (hr : X.ev r = .own t (t, i) 0 (.acc ⟨p8, .read .weak .ret q⟩)) : ∃ y, q = .num y ∧ y % 2 ^ 64 = p := by
  have hD := KDecoded.is_of decoded hd
  have hsrc : ∀ w l, X.rf w l r → X.IsInit w := fun w l hrf => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1
      (show l ∈ p8 by simpa [Exec.In, Exec.fp, Ev.fp, hr] using (hadm.wf.rf_wf w l r hrf).2.2.2)
    refine Warp.param_reads hD.paired (by simpa [hd, Except.toOption] using names)
      (by rw [hD.body]; decide) hL hx.upTo hadm ?_ hrf
    rw [hx.space]
    exact Warp.param_space (v := params[0]) (by rw [hD.params]; simp [params]) j
  obtain ⟨y, hy1, hy2⟩ := load_of_inits hx.upTo hadm hr (init_p8 hd) hsrc
  refine ⟨y, hy1, ?_⟩
  have h8 : (256 : Nat) ^ p8.length = 2 ^ 64 := by simp [p8]
  rw [h8, Nat.mod_eq_of_lt hp64] at hy2; exact hy2

/-! ## Executions of the runs -/

section Exec

variable (hB : B ≤ 1024) {runs : Th B p allocs → List (StepOut Loc)}
  (hrun : ∀ th, ∃ s, Run (((launch B p allocs).prog d).env th) (((launch B p allocs).prog d).env th).start (runs th) s)
include hB hrun

/-- Every thread's records are annotated. -/
theorem th_A (th : Th B p allocs) : ∃ s, A ((launch B p allocs).env d th.1 th.2) th.2 s (runs th) :=
  let ⟨s, g⟩ := hrun th; ⟨s, ((th_annot hd hB th).run g).1⟩

/-- **Every thread's records are phased** (`phased`). -/
theorem phases (th : Th B p allocs) : PhasedUpTo ((launch B p allocs).env d th.1 th.2) th.1 (fun _ => 5) (runs th) :=
  let ⟨_, h⟩ := th_A hd hB hrun th; (phased (KLaunch.line_cta th.1) h).1

variable {E : Type} {X : Exec (ids (Th B p allocs) Nat Nat Loc) E} (hx : ((launch B p allocs).prog d).Executes runs X)
include hx

/-- **What an event is** (`dshape`): an initial value, or a thread's, of the shape its record gives. -/
theorem ev_shape (e : E) : X.IsInit e ∨ ∃ t i k x, X.ev e = .own t (t, i) k x ∧
    ((∃ fp a, k = 0 ∧ x = .acc ⟨fp, a⟩ ∧ DShape ((launch B p allocs).env d t.1 t.2) t.2 (runs t) i fp a) ∨ x = .exit ∨
      ∃ l, (∀ p, ¬l.ByteAt p) ∧ ((∃ a, x = .acc ⟨[l], a⟩ ∧ a.obj = true) ∨ ∃ o ins, x = .meet l o ins)) := by
  obtain ⟨name, -, -, hn, -⟩ := hx
  rcases Prog.event_cases hn (fun t i r hr => (phases hd hB hrun t).unit (fun _ _ _ _ _ _ => rfl) hr) e with
    ⟨l, -, h⟩ | ⟨t, i, k, j, x, hp, -, h⟩
  · exact .inl ⟨_, _, h⟩
  · obtain ⟨s, hA⟩ := th_A hd hB hrun t
    exact .inr ⟨t, i, k, x, h, dshape hA hp⟩

/-- **A thread's event touching a byte** is an access of the shape `DShape` gives. -/
theorem at_byte {e : E} {t : Th B p allocs} {i k : Nat} {x : Ev Loc} (he : X.ev e = .own t (t, i) k x) {l : Loc} (hb : ∃ p, l.ByteAt p) (hl : l ∈ x.fp) :
    ∃ fp a, k = 0 ∧ x = .acc ⟨fp, a⟩ ∧ DShape ((launch B p allocs).env d t.1 t.2) t.2 (runs t) i fp a := by
  rcases ev_shape hd hB hrun hx e with hi | ⟨t', i', k', x', h, hs⟩
  · exact absurd hi (not_init_own he)
  obtain ⟨rfl, h1, rfl, rfl⟩ := Event.own.inj (he.symm.trans h)
  cases h1
  rcases hs with hs | rfl | ⟨l, hl', ⟨a, rfl, -⟩ | ⟨o, ins, rfl⟩⟩
  · exact hs
  · simp [Ev.fp] at hl
  all_goals obtain ⟨p, hp⟩ := hb; simp only [Ev.fp, List.mem_singleton] at hl; subst hl; exact (hl' p hp).elim

/-- **Thread 0 accesses bytes in round 0, thread 32 in round 1.** -/
theorem tid_rnd {e : E} {t : Th B p allocs} {i k : Nat} {x : Ev Loc} (he : X.ev e = .own t (t, i) k x) {l : Loc} (hb : ∃ p, l.ByteAt p) (hl : l ∈ x.fp) :
    ((t.2 : Nat) = 0 ∧ rnd (runs t) i = 0) ∨ ((t.2 : Nat) = 32 ∧ rnd (runs t) i = 1) := by
  obtain ⟨-, -, -, -, -, ⟨h0, -, h, -⟩ | ⟨h32, h, -⟩⟩ := at_byte hd hB hrun hx he hb hl
  exacts [.inl ⟨h0, h⟩, .inr ⟨h32, h⟩]

/-- **A write of a byte**: thread 0's store of `s`, or thread 32's store. -/
theorem write {w : E} {l : Loc} (hw : X.Writes w) (hi : ¬X.IsInit w) (hl : X.In w l)
    (hb : ∃ p, l.ByteAt p) :
    ∃ t : Th B p allocs, ((t.2 : Nat) = 0 ∧ X.ev w = .own t (t, 4) 0 (.acc ⟨s4, .write .weak 1⟩)) ∨
      ((t.2 : Nat) = 32 ∧ ∃ fp n, X.ev w = .own t (t, 9) 0 (.acc ⟨fp, .write .weak n⟩)) := by
  rcases ev_shape hd hB hrun hx w with hi' | ⟨t, i, k, x, h, -⟩
  · exact absurd hi' hi
  obtain ⟨fp, a, rfl, rfl, -, ⟨h0, rfl, -, rfl, rfl⟩ | ⟨h32, -, ⟨rfl, rfl, v, rfl⟩ | ⟨rfl, rfl, q, rfl⟩ |
    ⟨rfl, n, q, m, rfl, -⟩⟩⟩ := at_byte hd hB hrun hx h hb (by simpa [Exec.In, Exec.fp, h] using hl)
  · exact ⟨t, .inl ⟨h0, h⟩⟩
  all_goals first | (simp [Exec.Writes, Exec.acc?, h, Op.writes] at hw; done) | exact ⟨t, .inr ⟨h32, _, _, h⟩⟩

variable (hadm : X.Admitted)
include hadm

/-- **Thread 0's store of `s` causes thread 32's load of it**: thread 0 made the barrier (`Finish.made`), so its
records hold the store, of round 0, before the load's round 1 (`Rounds.cause`). -/
theorem publish {y : E} {t : Th B p allocs} {v : Val} (hy : X.ev y = .own t (t, 6) 0 (.acc ⟨s4, .read .weak .ret v⟩)) :
    ∃ (st : E) (t0 : Th B p allocs), (t0.2 : Nat) = 0 ∧ X.ev st = .own t0 (t0, 4) 0 (.acc ⟨s4, .write .weak 1⟩) ∧
      X.Cause st y := by
  have hs0 : Loc.byte "s" (some (0, none)) 0 ∈ s4 := by simp [s4]
  obtain ⟨-, -, -, -, -, ⟨-, h5, -⟩ | ⟨-, h1, -⟩⟩ :=
    at_byte hd hB hrun hx hy (l := .byte "s" (some (0, none)) 0) ⟨_, rfl⟩ hs0
  · exact absurd h5 (by decide)
  have hph := phases hd hB hrun
  let t0 : Th B p allocs := (t.1, ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) t.2.isLt⟩)
  have hmy : X.IsMemOp y := by simp [Exec.IsMemOp, Exec.Reads, Exec.acc?, hy, Op.reads]
  have hmade := Finish.made hx hph hadm hy (by simp [Ev.Data, s4, KLaunch.line_cta t.1]) hmy (m := 0) (by omega) t0 rfl
  obtain ⟨s0, hA0⟩ := th_A hd hB hrun t0
  obtain ⟨st, hst⟩ := hx.own_event (ownAt_of_mem (mem_positions (t0_store hA0 hmade)))
  obtain ⟨-, -, -, -, -, ⟨-, -, h0, -⟩ | ⟨h32, -⟩⟩ :=
    at_byte hd hB hrun hx hst (l := .byte "s" (some (0, none)) 0) ⟨_, rfl⟩ hs0
  · refine ⟨st, t0, rfl, hst, (rounds hx hph).cause hadm hst hy
      (by simp [Exec.IsMemOp, Exec.Writes, Exec.acc?, hst, Op.writes]) hmy
      (fun _ h => by simp [Exec.In, Exec.fp, hst, Ev.fp, s4] at h) (fun _ h => by simp [Exec.In, Exec.fp, hy, Ev.fp, s4] at h)
      (by obtain ⟨-, -, -, -, -, hcta, -⟩ := hx; rw [hcta]; rfl) (by simp [round, hst, hy, h0, h1])⟩
  · simp [t0] at h32

/-- **Thread 32's store writes the word the pointer names**, for a launch the contract admits whose pointer names a
4-byte-aligned word inside an allocation: its address is what the parameter load returned (`param_read`). -/
theorem store_word (hℓ : (launch B p allocs).Admits d) {a off : Nat} {A' : Alloc} (hA : allocs[a]? = some A')
    (hp : p = A'.base + off) (ho : off + 4 ≤ A'.size) (hal : p % 4 = 0) {w : E} {t : Th B p allocs} {fp : List Loc}
    {n : Nat} (hw : X.ev w = .own t (t, 9) 0 (.acc ⟨fp, .write .weak n⟩)) : fp = word a off := by
  have hp64 : p < 2 ^ 64 := by
    obtain ⟨-, -, -, -, hbelow, -, -⟩ := hℓ
    have := hbelow A' (List.mem_of_getElem? hA); omega
  rcases ev_shape hd hB hrun hx w with hi | ⟨t', i', k', x, h, hs⟩
  · exact absurd hi (not_init_own hw)
  obtain ⟨rfl, h1, rfl, rfl⟩ := Event.own.inj (hw.symm.trans h)
  cases h1
  rcases hs with ⟨fp', a', -, hfa, -, ⟨-, h5, -⟩ | ⟨-, -, ⟨h7, -⟩ | ⟨h8, -⟩ | ⟨-, n', q, m, -, h8, hq, hb⟩⟩⟩ | h' |
    ⟨l, -, ⟨a', h', ho'⟩ | ⟨o, ins, h'⟩⟩
  all_goals try (first | omega | (cases h'; done) | (cases h'; simp [Op.obj] at ho'))
  obtain ⟨rfl, -⟩ := Ev.acc.inj hfa
  obtain ⟨r, hr⟩ := hx.own_event <| ownAt_of_mem (mem_positions (x := .acc ⟨p8, .read .weak .ret q⟩) (by simpa [ldP] using h8))
  obtain ⟨y, rfl, hy⟩ := param_read hd hp64 (Prog.runs_later hrun) hx hadm hr
  obtain rfl : m = p := by simp [Loaded] at hq; omega
  rw [Nat.mod_eq_of_lt hp64, KLaunch.elem_bytes (KDecoded.is_of decoded hd) hℓ hA hp ho hal (by decide) t.1 t.2] at hb
  exact (Option.some.inj hb).symm

end Exec

/-! ## The facts -/

section Thm

variable (hℓ : (launch B p allocs).Admits d) {a off : Nat} {A' : Alloc} (hA : allocs[a]? = some A')
  (hp : p = A'.base + off) (ho : off + 4 ≤ A'.size) (hal : p % 4 = 0)
include hℓ hA hp ho hal

omit hA hp ho hal in
/-- **No fault**, for every launch the contract admits: no admitted execution of runs of its threads stopped anywhere
(each thread's run from its start) is faulty (no race by rounds, `Lachesis.no_race`; no leftover read, thread 0's
store causing thread 32's load, `publish`). -/
theorem no_fault {runs : Th B p allocs → List (StepOut Loc)}
    (hrun : ∀ th, ∃ s, Run (((launch B p allocs).prog d).env th) (((launch B p allocs).prog d).env th).start (runs th) s)
    {E : Type} {X : Exec (ids (Th B p allocs) Nat Nat Loc) E} (hx : ((launch B p allocs).prog d).Executes runs X)
    (hadm : X.Admitted) : ¬X.Faulty := by
  have hB := (KLaunch.line_shape hℓ).2.2.2
  have hph := phases hd hB hrun
  have hq := Lachesis.quiet hadm hx hph
  rintro ((h | ⟨i, hobj, w, l, hrf, hwv⟩ | h | h | ⟨i, w, ⟨t, r, k, fp, v, h⟩, -⟩ | h) | h | h)
  · -- no race: two threads' accesses of a byte are thread 0's, of round 0, and thread 32's, of round 1
    refine Lachesis.no_race hadm hx hph (fun a b t t' i i' x y ha hb htt hdx _ ⟨l, hla, hlb⟩ _ =>
      .inr ⟨by rw [KLaunch.line_cta t.1, KLaunch.line_cta t'.1], fun he => htt (KLaunch.line_th_eq ?_)⟩) h
    have hla' : l ∈ x.fp := by simpa [Exec.In, Exec.fp, ha] using hla
    have hlb' : l ∈ y.fp := by simpa [Exec.In, Exec.fp, hb] using hlb
    have hg := hdx.bytes l hla'
    rcases tid_rnd hd hB hrun hx ha hg hla' with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    rcases tid_rnd hd hB hrun hx hb hg hlb' with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> omega
  · -- no leftover: a load of `s` reads thread 0's store (`publish`), the parameter load its initial bytes
    obtain ⟨hw, hr, hwl, hil⟩ := hadm.wf.rf_wf w l i hrf
    have hi := hr.not_init
    have hnum : (∃ p, l.ByteAt p) → ¬X.IsInit w → False := fun hb hwi => by
      rcases write hd hB hrun hx hw hwi hwl hb with ⟨t', ⟨-, h'⟩ | ⟨-, fp, n, h'⟩⟩ <;> simp [Exec.wv, h', Exec.acc?] at hwv
    rcases ev_shape hd hB hrun hx i with hi' | ⟨t, j, k, x, h, ⟨fp, a, rfl, rfl, -, ⟨-, -, -, -, rfl⟩ |
      ⟨-, -, ⟨rfl, rfl, v, rfl⟩ | ⟨rfl, rfl, q, rfl⟩ | ⟨rfl, n, q, m, rfl, -⟩⟩⟩ | rfl | ⟨l', -, ⟨a, rfl, ha⟩ | ⟨o, ins, rfl⟩⟩⟩
    · exact hi hi'
    all_goals try (simp [Exec.Reads, Exec.acc?, h, Op.reads] at hr; done)
    · obtain ⟨jj, hj, rfl⟩ := List.mem_map.1 (show l ∈ s4 by simpa [Exec.In, Exec.fp, h, Ev.fp] using hil)
      refine (em (X.IsInit w)).elim (fun hwi => ?_) (hnum ⟨_, rfl⟩)
      obtain ⟨st, t0, -, hst, hc⟩ := publish hd hB hrun hx hadm h
      exact hadm.no_read_init hrf (not_nc_acc h) hwi (x := st) (by simp [Exec.Writes, Exec.acc?, hst, Op.writes])
        (by simp [Exec.In, Exec.fp, hst, Ev.fp, s4]; simpa using hj) (not_init_own hst)
        (fun e => by subst e; rw [hst] at h; simp at h) hc
    · have hl : l ∈ p8 := by simpa [Exec.In, Exec.fp, h, Ev.fp] using hil
      obtain ⟨jj, -, rfl⟩ := List.mem_map.1 hl
      refine (em (X.IsInit w)).elim (fun ⟨l', v', h'⟩ => ?_) (hnum ⟨_, rfl⟩)
      have hl' := hwl
      simp only [Exec.In, Exec.fp, h', List.mem_singleton] at hl'
      subst hl'
      obtain ⟨n, hn⟩ := List.mem_iff_getElem?.1 hl
      simp [Exec.wv, h', hx.initial_value h', KLaunch.prog, init_p8 hd n _ hn, Exec.acc?] at hwv
    · simp [Exec.obj, h, ha, Exec.acc?] at hobj
  · exact hq.2.1 h
  · exact hq.2.2.1 h
  · -- no `ld.global.nc`
    rcases ev_shape hd hB hrun hx i with hi | ⟨t', i', k', x, h', hs⟩
    · exact not_init_own h hi
    obtain ⟨-, -, -, rfl⟩ := Event.own.inj (h.symm.trans h')
    rcases hs with ⟨fp, a, -, h, hds⟩ | h | ⟨l, -, ⟨a, h, hobj⟩ | ⟨o, ins, h⟩⟩ <;> cases h
    · simp [DShape] at hds
    · simp [Op.obj] at hobj
  · exact hx.noRetryCancel ((KDecoded.is_of decoded hd).noCancel (by simp [body])) hrun h
  · exact hq.1 h
  · exact hq.2.2.2 h

/-- **Nothing is stuck**, for every launch the contract admits whose pointer names a 4-byte-aligned word inside an
allocation: no admitted execution of runs of its threads, with records issued past failed lines, their meetings reading
the instances read off them (`Prog.Met`), leaves a thread where no step is valid (`¬Prog.Undefined`). Take the stuck lane
with the fewest meetings: its meetings' instances hold only the runs' records (`Prog.Stuck.prefix_meetings`). At the
barrier a failed meeting needs an offer at another line, which `Met` excludes (`Lachesis.sites`); the store's address is
the pointer the parameter load returned (`param_read`), whose word has bytes. -/
theorem defined : ¬((launch B p allocs).prog d).Undefined := by
  rintro ⟨runs, hstuck, issued, hb, hmet, -, E, X, hx, hadm⟩
  have hB := (KLaunch.line_shape hℓ).2.2.2
  have hp64 : p < 2 ^ 64 := by
    obtain ⟨-, -, -, -, hbelow, -, -⟩ := hℓ
    have := hbelow A' (List.mem_of_getElem? hA); omega
  have hrun : ∀ th, ∃ s, Run (((launch B p allocs).prog d).env th) (((launch B p allocs).prog d).env th).start
      (runs th) s := fun th => let ⟨s, _, h, _⟩ := hb th; ⟨s, h⟩
  have hpre : ∀ th, runs th <+: issued th := fun th => let ⟨_, tl, _, he, _⟩ := hb th; ⟨tl, he.symm⟩
  -- the lowest stuck lane meets only the runs' records (`Prog.Stuck.prefix_meetings`)
  obtain ⟨th, s, hs, ⟨hxs, hns⟩, hmin⟩ := hstuck.prefix_meetings hb fun _ _ _ _ h => (Loc.meet.inj h).2.2
  have hAs := (th_annot hd hB th).inv.run hs
  have hins : (Offers.all (fun _ => some ({ site := 5, arg := 0 } : Offer)) (·.site == 5) = true ∧ Offers.all (fun _ => some ({ site := 5, arg := 0 } : Offer)) (·.arg == 0) = true) := by decide
  refine (fun ⟨r, s', hv, _⟩ => hns r s' hv) (th_progress hd hB th (fun _ => .num 0) _ hins (.num 0) (.num 0)
    (.num 0) (.num 0) hAs hxs (fun hpc => ?_) (fun hpc => ?_))
  · -- a failed meeting's instance offers line 5 everywhere (`sites`)
    obtain ⟨-, hA6⟩ := hAs
    rw [hpc] at hA6
    simp only [ann] at hA6
    obtain ⟨-, -, ⟨hf, -⟩ | ⟨-, i, hi, hrs⟩⟩ := hA6
    · exact hf
    · have hm := ownAt_of_mem (mem_positions (rs := runs th)
        (i := (pre th.2).length) (x := .meet (((launch B p allocs).env d th.1 th.2).meet 0)
          { site := 5, arg := 0 } i) (by rw [hrs]; simp [badRec]))
      have h6 : (i.all (·.site == 5) && i.all (·.arg == 0)) = true :=
        Lachesis.sites hmet (phases hd hB hrun) hpre hm (hmin _ _ _ _ _ _ hm)
      rw [hi] at h6; cases h6
  · -- the store's address: the pointer
    obtain ⟨-, hA12⟩ := hAs
    rw [hpc] at hA12
    simp only [ann] at hA12
    obtain ⟨-, h32, i, u0, w0, u, w, v, n, q, m, -, hq, -, h7, hrs⟩ := hA12
    obtain ⟨r, hr⟩ := hx.own_event <| (ownAt_prefix hpre).1 <| ownAt_of_mem (mem_positions (rs := runs th) (i := 7)
      (x := .acc ⟨p8, .read .weak .ret q⟩) (by rw [hrs]; simp [pre, ldP, h32]))
    obtain ⟨y, rfl, hy⟩ := param_read hd hp64 (fun th => let ⟨_, _, h, he, ht⟩ := hb th; Prog.issued_later h he ht)
      hx hadm hr
    have hm : m = p := by simp [Loaded] at hq; omega
    rw [num_disp h7, hm, Nat.mod_eq_of_lt hp64, KLaunch.elem_bytes (KDecoded.is_of decoded hd) hℓ hA hp ho hal (by decide)
      th.1 th.2]
    rfl

omit hA hp ho hal in
/-- **Every fair run ends**, for every launch of a one-dimensional block of one CTA the contract admits: no thread's run
from its start has more than 29 steps (`Annot.bound`), and the program does not hang (`Prog.Hangs`,
`Lachesis.not_hangs`): every run stopped anywhere is phased with at most its one barrier, which it made once exited
(`phased`, `th_end`); under fairness (D-FAIR) a run that never ends reaches a hang. -/
theorem ends :
    (∀ (th : Th B p allocs) {rs : List (StepOut Loc)} {s : TState Reg},
      Run ((launch B p allocs).env d th.1 th.2) ((launch B p allocs).env d th.1 th.2).start rs s → rs.length ≤ 29) ∧
    ¬((launch B p allocs).prog d).Hangs := by
  have hB := (KLaunch.line_shape hℓ).2.2.2
  refine ⟨fun th rs s g => ?_, Lachesis.not_hangs (M := 1) (site := fun _ => 5)
    ((KDecoded.is_of decoded hd).noCancel (by simp [body])) fun th rs s g => ?_⟩
  · have := (th_annot hd hB th).bound g
    simp only [μ, Env.start, Bool.false_eq_true, ite_false] at this
    omega
  · obtain ⟨hph, hle, hend⟩ := phased (KLaunch.line_cta th.1) ((th_annot hd hB th).run g).1
    exact ⟨hph, hle, fun hxs => hend (th_end hd hB th g hxs).2⟩

/-- **The output**, for the same launches of more than 32 threads: in every admitted execution of complete runs, the
word's coherence-last write is thread 32's store of 1 (what it loaded of `s`, thread 0's store, `publish`), the one
non-initial write of the word's bytes (`write`, `Finish.same`). With at most 32 threads no thread has `%tid.x = 32`, so
nothing writes the word (`DShape`), and this theorem says nothing. -/
theorem output (hB32 : 32 < B) {runs : Th B p allocs → List (StepOut Loc)} (hc : ((launch B p allocs).prog d).Complete runs)
    {E : Type} {X : Exec (ids (Th B p allocs) Nat Nat Loc) E} (hx : ((launch B p allocs).prog d).Executes runs X)
    (hadm : X.Admitted) :
    ∃ st, X.Writes st ∧ ¬X.IsInit st ∧ X.fp st = word a off ∧ X.wv st = .num 1 ∧
      (∀ w, X.Writes w → X.Overlap w st → w ≠ st → X.co w st) ∧
      ∀ w, X.Writes w → ¬X.IsInit w → X.Overlap w st → w = st := by
  have hB := (KLaunch.line_shape hℓ).2.2.2
  have hrun : ∀ th, ∃ s, Run (((launch B p allocs).prog d).env th) (((launch B p allocs).prog d).env th).start
      (runs th) s := hc.valid
  have hph := phases hd hB hrun
  obtain ⟨-, -, -, -, hro, -⟩ := id hx
  have hmw : ∀ {e : E} {t : Th B p allocs} {i fp n}, X.ev e = .own t (t, i) 0 (.acc ⟨fp, .write .weak n⟩) → X.IsMemOp e :=
    fun h => .inr (by simp [Exec.Writes, Exec.acc?, h, Op.writes])
  let th32 : Th B p allocs :=
    (⟨0, by simp [KLaunch.nctas, KLaunch.line]⟩, ⟨32, by simpa [KLaunch.nthreads, KLaunch.line] using hB32⟩)
  obtain ⟨s, g, hxs⟩ := hc.run (hc.not_cancels ((KDecoded.is_of decoded hd).noCancel (by simp [body]))) th32
  obtain ⟨⟨-, hann⟩, hpc⟩ := th_end hd hB th32 g hxs
  rw [hpc] at hann
  simp only [ann] at hann
  obtain ⟨-, ⟨-, i, u0, w0, u, w, v, n, q, m, ls, hn, -, -, hrs⟩ | ⟨h, -⟩⟩ := hann
  swap; · exact absurd rfl h
  have hpos : ∀ j x, (runs th32)[j]? = some ⟨[[x]], []⟩ → ∃ e, X.ev e = .own th32 (th32, j) 0 x :=
    fun j x h => hx.own_event (ownAt_of_mem (mem_positions h))
  -- the load of `s` returns thread 0's 1 (`publish`, `LemLast.rv_last`)
  obtain ⟨ld, hld⟩ := hpos 6 (.acc ⟨s4, .read .weak .ret v⟩) (by rw [hrs]; simp [pre, ldS])
  obtain ⟨st, t0, h0, hst, hcs⟩ := publish hd hB hrun hx hadm hld
  have hv : X.rv ld = X.wv st := by
    refine LemLast.rv_last hadm (by simp [Exec.Reads, Exec.acc?, hld, Op.reads]) (not_init_own hld)
      (not_nc_acc hld) (by simp [Exec.Writes, Exec.acc?, hst, Op.writes]) (by simp [Exec.fp, hst, hld, Ev.fp])
      (not_init_own hst) (fun e => by subst e; rw [hst] at hld; simp at hld) hcs ?_
      (.inr ⟨1, 8, by simp [Exec.wv, hst, Exec.acc?], fun l hl => by
        obtain ⟨-, -, -, -, -, -, -, hsp, -⟩ := hx
        simp only [Exec.fp, hld, Ev.fp, s4, List.mem_map] at hl
        obtain ⟨_, _, rfl⟩ := hl
        rw [hsp]; rfl, by simp [Exec.fp, hld, Ev.fp, s4]⟩)
    rintro w' hw' ⟨l, hl', hl⟩ hi' hne -
    obtain ⟨jj, -, rfl⟩ := List.mem_map.1 (show l ∈ s4 by simpa [Exec.In, Exec.fp, hld, Ev.fp] using hl)
    rcases write hd hB hrun hx hw' hi' hl' ⟨_, rfl⟩ with ⟨t', ⟨h0', h'⟩ | ⟨h32', fp, n', h'⟩⟩
    · obtain rfl := KLaunch.line_th_eq (h0'.trans h0.symm)
      exact absurd (Finish.same hx hph h' hst (hmw h') (hmw hst)) hne
    · obtain rfl := KLaunch.line_th_eq (th' := th32) h32'
      exact .inr (cause_of_po hro hld h' (.inl (by norm_num)))
  simp only [Exec.rv, Exec.wv, hld, hst, Op.rv?, Option.getD_some, Exec.acc?, Op.mapR, Option.bind_some, Option.bind_none, Option.getD_none] at hv
  subst hv
  obtain rfl : n = 1 := by simpa [Loaded] using hn
  -- the store writes the pointer's word (`store_word`)
  obtain ⟨st', hst'⟩ := hpos 9 (.acc ⟨ls, .write .weak (1 % 2 ^ 32)⟩) (by rw [hrs]; simp [pre, stG])
  obtain rfl := store_word hd hB hrun hx hadm hℓ hA hp ho hal hst'
  have hwr : X.Writes st' := by simp [Exec.Writes, Exec.acc?, hst', Op.writes]
  have honly : ∀ w, X.Writes w → ¬X.IsInit w → X.Overlap w st' → w = st' := by
    rintro w hw hiw ⟨l, hl, hl'⟩
    obtain ⟨jj, -, rfl⟩ := List.mem_map.1 (show l ∈ word a off by simpa [Exec.In, Exec.fp, hst', Ev.fp] using hl')
    rcases write hd hB hrun hx hw hiw hl ⟨_, rfl⟩ with ⟨t', ⟨-, h'⟩ | ⟨h32', fp, n', h'⟩⟩
    · simp [Exec.In, Exec.fp, h', Ev.fp, s4] at hl
    · obtain rfl := KLaunch.line_th_eq (th' := th32) h32'
      exact Finish.same hx hph h' hst' (hmw h') (hmw hst')
  refine ⟨st', hwr, not_init_own hst', by simp [Exec.fp, hst', Ev.fp], by simp [Exec.wv, hst', Exec.acc?], ?_, honly⟩
  exact LemLast.co_last hadm hwr (not_init_own hst') fun w hw hl hiw hne => absurd (honly w hw hiw hl) hne

/-- **Safe** (`Prog.Safe`), for every launch `defined` covers: nothing is stuck (`defined`); every thread's run is at
most 29 steps long and no admitted execution of runs stopped anywhere is faulty (`ends`, `no_fault`), so nothing went
wrong there and nothing is faulty at the end; and the program does not hang (`ends`). -/
theorem safe : ((launch B p allocs).prog d).Safe :=
  ⟨defined hd hℓ hA hp ho hal,
    ⟨29, fun _ ⟨hrun, _⟩ _ _ hx hadm => ⟨fun th => let ⟨_, g⟩ := hrun th; (ends hd hℓ).1 th g,
      fun h => no_fault hd hℓ hrun hx hadm (.inl h),
      fun _ => no_fault hd hℓ hrun hx hadm⟩⟩,
    (ends hd hℓ).2⟩

/-- **The hand-off through `bar.sync` is safe and delivers thread 0's value, for every launch of one CTA with a 1-D
block of 33 to 1,024 threads that the contract admits** and whose pointer `p` names a 4-byte-aligned word inside an
allocation `A'`. The kernel is safe (`Prog.Safe`, `safe`). In every admitted execution of complete runs, one store `st`
writes 1 to the word; every other write overlapping it precedes it in coherence order, and it is the only write of the
word's bytes besides their initial values (`output`). Complete runs whose meetings read their instances (`Prog.Met`)
and an admitted execution of them exist (`Realizable.of_safe`). -/
theorem claim (hB32 : 32 < B) : ((launch B p allocs).prog d).Safe ∧
    (∀ runs, ((launch B p allocs).prog d).Complete runs → ∀ (E : Type) (X : Exec (ids (Th B p allocs) Nat Nat Loc) E),
      ((launch B p allocs).prog d).Executes runs X → X.Admitted →
      ∃ st, X.Writes st ∧ ¬X.IsInit st ∧ X.fp st = word a off ∧ X.wv st = .num 1 ∧
        (∀ w, X.Writes w → X.Overlap w st → w ≠ st → X.co w st) ∧
        ∀ w, X.Writes w → ¬X.IsInit w → X.Overlap w st → w = st) ∧
    ∃ runs, ((launch B p allocs).prog d).Complete runs ∧ ((launch B p allocs).prog d).Met runs ∧
      ∃ (E : Type) (X : Exec (ids (Th B p allocs) Nat Nat Loc) E),
        ((launch B p allocs).prog d).Executes runs X ∧ X.Admitted :=
  have hs := safe hd hℓ hA hp ho hal
  ⟨hs, fun _ hc _ _ hx hadm => output hd hℓ hA hp ho hal hB32 hc hx hadm,
    let ⟨rs,h,hr,hx⟩ := Realizable.of_safe hd hs decoded rfl; ⟨rs,h,hr.2.1,hx⟩⟩

end Thm

#print axioms claim

end Launch

end Lachesis.BarHandoff
