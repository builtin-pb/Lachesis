import Proofs.Small.BarHandoff.Theorem

/-!
# The two-warp toy's twins, each bad

Two variants of `Proofs/Small/BarHandoff/Theorem.lean`'s kernel, each its text as `nvcc` would write it with one change, decoded from
the text (`native_decide` of `checkText`), each judged bad on one launch the contract admits (`admits`): one CTA of 33
threads (`KLaunch.line 1 33 0 [p] [A]`), its argument `p` pointing to a 4-byte word of one allocation `A`.
* `textNoBar`, the toy without its `bar.sync 0`: thread 0's store to the shared word `s` and thread 32's load of it race
  (`nobar_bad`), through `Proofs/Kit/Finish.lean`: the twin's complete runs are phased with no barrier
  (`NoBar.data_recs`), so they have an admitted execution at the round order (`Finish.realizable`), in which the store
  and the load, weak 4-byte accesses in one round, race at `s`'s first byte (`Finish.race`).
* `textSkip`, the toy with `@%p1 bar.sync 0`: thread 0 skips the barrier, so its warp's other 31 lanes meet at their warp
  word and wait for 32 arrivals forever (an exit or a skip arrives nowhere, D-EX at `Step.syncEvs`), and thread 32 at
  the CTA's barrier word for phase 0 to complete, its weight 32 of the count 64 (`skip_hang`). Its runs are complete, every thread to its exit, the waiting ones past their
  barrier step with any values, and the execution of them, `Real.X`, hangs (`Exec.HangAt`) with the events after each
  wait not done; `G.Admitted` of it is not claimed, and no execution of runs with these waits is admitted:
  `Exec.WaitsSatisfied` asks each blocking read to answer, and 31 arrivals of 32 (a weight of 32 of 64) never do. The stall's
  execution, `Real.On` of its events done `Skip.DN` at its rank, performs them and is admitted (`Skip.h_admitted`).
  Each wait's failing value is read from the wait's own word, the coherence-last write of a byte it reads (`Skip.hang`,
  `Real.waits_fail`; `Exec.HangAt`'s sources are the waiting event's bytes since reset's 52df2c4ff).

And the toy's own text on a launch its statements leave out, a two-dimensional block: on one CTA of 32 × 2 threads
(`TwoD.L2D`), threads 0 and 32 both have `%tid.x = 0`, and their runs stopped at the barrier, each with its store of
`s`, race in an admitted execution (`TwoD.twoD_bad`, through `Proofs/Kit/Finish.lean` as `nobar_bad`).
-/

namespace Lachesis.BarHandoffTwins

open Lachesis Lachesis.Front Lachesis.Exec Lachesis.BarHandoff

set_option linter.unusedSectionVars false

/-- The toy without its `bar.sync 0`. -/
def textNoBar : String := ".version 9.0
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

/-- The toy with its `bar.sync 0` guarded by `%p1` (`tid ≠ 0`): thread 0 skips it. -/
def textSkip : String := ".version 9.0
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
	@%p1 bar.sync 	0;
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

/-- `textNoBar` stores in thread 0 at line 4. Thread 32 loads at line 7 and stores at line 10. -/
def bodyNoBar : List (Guard Reg × Instr Reg) :=
  [(none, .alu .mov 1 [.reg 0]), (none, .alu (.setp .ne 32 true) 2 [.reg 1, .imm 0]), (some (2, true), .bra 5),
   (none, .alu .mov 3 [.imm 1]), (none, .st .weak (.sp .shared) 4 (.shared 1024) [.reg 3]),
   (none, .alu (.setp .ne 32 true) 4 [.reg 1, .imm 32]), (some (4, true), .bra 11),
   (none, .ld .weak (.sp .shared) 4 [5] (.shared 1024)),
   (none, .ld .weak (.sp .param) 8 [6] (.imm (2 ^ 18))), (none, .alu .mov 7 [.reg 6]),
   (none, .st .weak (.sp .global) 4 (.disp 7 64 0) [.reg 5]), (none, .exit), (none, .exit)]

/-- `textSkip`'s: the toy's, its line 6 guarded by `%p1` (`bodySkip_eq`). -/
def bodySkip : List (Guard Reg × Instr Reg) :=
  [(none, .alu .mov 1 [.reg 0]), (none, .alu (.setp .ne 32 true) 2 [.reg 1, .imm 0]), (some (2, true), .bra 5),
   (none, .alu .mov 3 [.imm 1]), (none, .st .weak (.sp .shared) 4 (.shared 1024) [.reg 3]),
   (some (2, true), .bar (.imm 0) (.imm 0) .sync), (none, .alu (.setp .ne 32 true) 4 [.reg 1, .imm 32]), (some (4, true), .bra 12),
   (none, .ld .weak (.sp .shared) 4 [5] (.shared 1024)),
   (none, .ld .weak (.sp .param) 8 [6] (.imm (2 ^ 18))), (none, .alu .mov 7 [.reg 6]),
   (none, .st .weak (.sp .global) 4 (.disp 7 64 0) [.reg 5]), (none, .exit), (none, .exit)]

theorem bodySkip_eq : bodySkip = body.set 5 (some (2, true), .bar (.imm 0) (.imm 0) .sync) := rfl

theorem decodedNoBar : checkText textNoBar bodyNoBar [.tid .x] params = true := by native_decide
theorem decodedSkip : checkText textSkip bodySkip [.tid .x] params = true := by native_decide

/-- No `.extern .shared` array, and `s`'s bytes in CTA 0's window, in each twin's decode. -/
theorem decodedNoBar_s : (decodeKernelText textNoBar).toOption.map (fun d =>
    (d.ext, (d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .shared) 4 1024).isSome,
      (List.range 4).mapM fun j => d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .shared) 1 (1024 + j))) = some (none, true, some s4) := by
  native_decide
theorem decodedSkip_s : (decodeKernelText textSkip).toOption.map (fun d =>
    (d.ext, (d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .shared) 4 1024).isSome,
      (List.range 4).mapM fun j => d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .shared) 1 (1024 + j))) = some (none, true, some s4) := by
  native_decide

/-! ## The twin without the barrier: a thread -/

namespace NoBar

/-- The records before line 6: thread 0's with its store. -/
def pre (t : Nat) : List (StepOut Loc) := if t = 0 then [e, e, e, e, stS] else [e, e, e]

/-- **The code's annotation**, line by line, for the thread whose `%tid.x` is `t`: the records so far and the registers
later lines read. Line 14 is the exited state. -/
def ann (env : Env Reg Loc) (_c t : Nat) : Nat → TState Reg → List (StepOut Loc) → Prop
  | 0, s, rs => rs = [] ∧ s.regs 0 = some t
  | 1, s, rs => rs = [e] ∧ s.regs 1 = some t
  | 2, s, rs => rs = [e, e] ∧ s.regs 1 = some t ∧ s.regs 2 = some (if t = 0 then 0 else 1)
  | 3, s, rs => t = 0 ∧ rs = [e, e, e] ∧ s.regs 1 = some t
  | 4, s, rs => t = 0 ∧ rs = [e, e, e, e] ∧ s.regs 1 = some t ∧ s.regs 3 = some 1
  | 5, s, rs => rs = pre t ∧ s.regs 1 = some t
  | 6, s, rs => rs = pre t ++ [e] ∧ s.regs 4 = some (if t = 32 then 0 else 1)
  | 7, _, rs => t = 32 ∧ rs = pre t ++ [e, e]
  | 8, s, rs => t = 32 ∧ ∃ v n, Loaded 4 v n ∧ s.regs 5 = some n ∧ rs = pre t ++ [e, e, ldS v]
  | 9, s, rs => t = 32 ∧ ∃ v n q m, Loaded 4 v n ∧ Loaded 8 q m ∧ s.regs 5 = some n ∧ s.regs 6 = some m ∧
      rs = pre t ++ [e, e, ldS v, ldP q]
  | 10, s, rs => t = 32 ∧ ∃ v n q m, Loaded 4 v n ∧ Loaded 8 q m ∧ s.regs 5 = some n ∧ s.regs 7 = some m ∧
      rs = pre t ++ [e, e, ldS v, ldP q, e]
  | 11, _, rs => (t = 32 ∧ ∃ v n q m ls, Loaded 4 v n ∧ Loaded 8 q m ∧ env.bytes (.sp .global) 4 4 (m % 2 ^ 64) = some ls ∧
      rs = pre t ++ [e, e, ldS v, ldP q, e, stG ls n]) ∨ (t ≠ 32 ∧ rs = pre t ++ [e, e])
  | 13, _, rs => (t = 32 ∧ ∃ v n q m ls, Loaded 4 v n ∧ Loaded 8 q m ∧ env.bytes (.sp .global) 4 4 (m % 2 ^ 64) = some ls ∧
      rs = pre t ++ [e, e, ldS v, ldP q, e, stG ls n, ex]) ∨ (t ≠ 32 ∧ rs = pre t ++ [e, e, ex])
  | _, _, _ => False

/-- The lines left. -/
def μ (s : TState Reg) : Nat := 13 - s.pc

section Thread

variable {env : Env Reg Loc} {d : KDecoded} {vals : PTX.SReg → Nat} (hk : KEnv env d vals)
  (hD : d.Is bodyNoBar [.tid .x] params) (hs : env.bytes (.sp .shared) 4 4 (env.window + 1024) = some s4)
include hk hD hs

/-- **The annotation holds of every run**, each step lowering the lines left. -/
theorem annot (ht : vals (.tid .x) < 2 ^ 32) : Annot env (KAnn 13 (ann env c (vals (.tid .x)))) μ := by
  have hcode := hk.code_is hD
  have hp := bytes_p hk hD
  refine ⟨⟨rfl, by simp [Env.start, hk.entry], by simp [Env.start, hk.entry, ann, hk.initial_is hD]⟩, ?_⟩
  rintro s rs r s' ⟨hf, hle, hA⟩ hv
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle
  interval_cases k
  all_goals try (simp [ann] at hA; done)
  all_goals kstep hcode hpc hv [KAnn, ann, μ, TState.adv, TState.set, TState.num, TState.val, e, stS, ldS, ldP, stG,
    ex, pre, bodyNoBar, hf, flag ht]

/-- **Progress**: at every annotated state not exited a step is valid, its loads reading what `f` picks, the global store's
where its address names bytes. -/
theorem progress (f : List Loc → Val) {s : TState Reg} {rs : List (StepOut Loc)} (hA : KAnn 13 (ann env c (vals (.tid .x))) s rs)
    (hx : ¬Exited env s) (hst : s.pc = 10 → (env.bytes (.sp .global) 4 4 (s.num env (.disp 7 64 0))).isSome) :
    ∃ r s', Valid env s r s' ∧ ReadsBy f r := by
  have hcode := hk.code_is hD
  have hp := bytes_p hk hD
  obtain ⟨hf, hle, hA⟩ := hA
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle
  interval_cases k
  all_goals try (simp [ann] at hA; done)
  all_goals kprog hcode hpc (ReadsBy f) [KAnn, ann, Exited, bodyNoBar]

end Thread

end NoBar

/-! ## The launch: one CTA of 33 threads -/

/-- The allocation: 4 bytes at 4096, each holding 0. -/
def A0 : Alloc := { base := 4096, size := 4, init := fun _ => some 0 }

/-- One CTA of 33 threads (warp 0 full, warp 1 thread 32 alone), its argument 4096, the address of `A0`'s word. -/
abbrev launch : KLaunch := KLaunch.line 1 33 0 [4096] [A0]

/-- The word the argument names. -/
def word : List Loc := (List.range 4).map fun j => .heap 0 j

abbrev Th : Type := Fin launch.nctas × Fin launch.nthreads


section Launch

variable {d : KDecoded} {c : List (Guard Reg × Instr Reg)} (hD : d.Is c [.tid .x] params)
include hD

/-- The parameter's bytes start as 4096's. -/
theorem init_p : ∀ j l, p8[j]? = some l → launch.init d l = .num (4096 / 256 ^ j % 256) :=
  KLaunch.init_locs (q := params[0]) (k := 8) (by rw [hD.params]; simp [params, KLaunch.line])

theorem inits_p : launch.inits d p8 = .num 4096 := KLaunch.inits_eq (init_p hD) (by simp [p8])

/-- **The contract admits the launch**: one CTA of 33 threads, the argument within the parameter's 8 bytes, the one
allocation below `2^64`, no declared variable at its bytes (below the shared window, `sharedGeneric`, a generic address
names no declared variable's byte: `KDecoded.Is.locateIn_eq`), and no tensor map. -/
theorem admits (hdirs : d.dirs = []) : launch.Admits d := by
  refine ⟨by simp [KLaunch.line], by simp [KLaunch.line], by simp [KLaunch.line, hD.params, params], fun q n h => ?_,
    by simp [KLaunch.line, A0], fun k k' A A' hk hk' hne => ?_, fun A hA c' t' n h1 h2 => ?_,
    by simp [KLaunch.line], by simp [KLaunch.line], KLaunch.single rfl hD.peers (by rw [hdirs]; decide)⟩
  · simp only [hD.params, params, KLaunch.line, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    norm_num
  · rcases k with _ | k <;> rcases k' with _ | k' <;> simp_all [KLaunch.line]
  · simp only [KLaunch.line, List.mem_singleton] at hA
    subst hA
    simp only [A0] at h1 h2
    rw [hD.locateIn_eq (.inl rfl) (by rfl), if_neg (by simp only [sharedGeneric]; omega)]

/-- The word's bytes, in every thread. -/
theorem bytes_word (c' t : Nat) : (launch.env d c' t).bytes (.sp .global) 4 4 4096 = some word := by
  simp [Env.bytes, KLaunch.env, Front.threadEnv, KLaunch.locate, hD.locateIn_global, KLaunch.allocLoc,
    KLaunch.line, A0, word, List.range_succ]

end Launch

/-- **`BarHandoff`'s facts hold of a launch that exists**: the toy's own decode admits one CTA of 33 threads, its
pointer `A0`'s word. -/
theorem toy_admits {d : KDecoded} (hd : decodeKernelText BarHandoff.text = .ok d) :
    (BarHandoff.launch 33 4096 [A0]).Admits d :=
  admits (KDecoded.is_of BarHandoff.decoded hd)
    (KDecoded.dirs_of (by native_decide : (decodeKernelText BarHandoff.text).toOption.map (·.dirs) = some []) hd)


/-! ## The twin without the barrier: its runs -/

namespace NoBar

/-- The pick of the loads: `s` reads thread 0's 1, the parameter its argument. -/
def f (d : KDecoded) (fp : List Loc) : Val := if fp = s4 then .num 1 else launch.inits d fp

/-- The complete runs: thread 0's, with its store; thread 32's, with its loads and store; the others'. -/
def R0 : List (StepOut Loc) := [e, e, e, e, stS, e, e, ex]
def R32 : List (StepOut Loc) := [e, e, e, e, e, ldS (.num 1), ldP (.num 4096), e, stG word 1, ex]
def Ro : List (StepOut Loc) := [e, e, e, e, e, ex]
def recs (t : Nat) : List (StepOut Loc) := if t = 0 then R0 else if t = 32 then R32 else Ro

theorem p8_ne : p8 ≠ s4 := by decide

section

variable {d : KDecoded} (hd : decodeKernelText textNoBar = .ok d)
include hd

theorem th_annot (th : Th) :
    Annot (launch.env d th.1 th.2) (KAnn 13 (ann (launch.env d th.1 th.2) th.1 th.2)) μ := by
  have hD := KDecoded.is_of decodedNoBar hd
  refine KLaunch.line_th (d := d) (G := 1) (B := 33) (args := [4096]) (allocs := [A0])
    (Q := fun env c t => env.bytes (.sp .shared) 4 4 (env.window + 1024) = some s4 → Annot env (KAnn 13 (ann env c t)) μ)
    (fun env vals hk _ ht hs => annot hk hD hs ht) (by norm_num) (by norm_num) th ?_
  have := bytes_s decodedNoBar_s hd launch th.2
  rw [KLaunch.line_cta th.1]; exact this

theorem th_progress (th : Th) (g : List Loc → Val) {s : TState Reg} {rs : List (StepOut Loc)}
    (hA : KAnn 13 (ann (launch.env d th.1 th.2) th.1 th.2) s rs) (hx : ¬Exited (launch.env d th.1 th.2) s)
    (hst : s.pc = 10 → ((launch.env d th.1 th.2).bytes (.sp .global) 4 4 (s.num (launch.env d th.1 th.2) (.disp 7 64 0))).isSome) :
    ∃ r s', Valid (launch.env d th.1 th.2) s r s' ∧ ReadsBy g r := by
  have hD := KDecoded.is_of decodedNoBar hd
  refine KLaunch.line_th (d := d) (G := 1) (B := 33) (args := [4096]) (allocs := [A0])
    (Q := fun env c t => env.bytes (.sp .shared) 4 4 (env.window + 1024) = some s4 → ∀ s rs, KAnn 13 (ann env c t) s rs →
      ¬Exited env s → (s.pc = 10 → (env.bytes (.sp .global) 4 4 (s.num env (.disp 7 64 0))).isSome) →
      ∃ r s', Valid env s r s' ∧ ReadsBy g r)
    (fun env vals hk _ _ hs s rs hA hx hst => progress hk hD hs g hA hx hst) (by norm_num) (by norm_num) th ?_ s rs hA hx hst
  have := bytes_s decodedNoBar_s hd launch th.2
  rw [KLaunch.line_cta th.1]; exact this

/-- **The runs**: complete runs of every thread, their loads reading what `f` picks, are `recs`. -/
theorem runs_exist : ∃ runs : Th → List (StepOut Loc), (launch.prog d).Complete runs ∧ ∀ th, runs th = recs th.2 := by
  have hD := KDecoded.is_of decodedNoBar hd
  have hf1 : f d p8 = .num 4096 := by simp [f, p8_ne, inits_p hD]
  obtain ⟨runs, hc, hq⟩ := KLaunch.choose_runs (ℓ := launch) (d := d) (Q := ReadsBy (f d)) fun th => by
    obtain ⟨rs, s, g, hxs, -, hq⟩ := (th_annot hd th).exists_complete (ReadsBy (f d)) fun s rs hAs hq hxs =>
      th_progress hd th (f d) hAs hxs fun hpc => by
        obtain ⟨-, -, hA'⟩ := hAs
        rw [hpc] at hA'; simp only [ann] at hA'
        obtain ⟨-, v, n, q, m, -, hm, -, h7, rfl⟩ := hA'
        obtain rfl : q = .num 4096 := (hq (ldP q) (by simp) p8 q rfl).trans hf1
        have : m = 4096 := by simp [Loaded] at hm; omega
        simp [num_disp h7, this, bytes_word hD]
    exact ⟨rs, s, g, hxs, hq⟩
  refine ⟨runs, hc, fun th => ?_⟩
  obtain ⟨s, g, hxs⟩ := hc.run (hc.not_cancels (hD.noCancel (by simp [bodyNoBar]))) th
  have hA := KAnn.exited (by simp [(KLaunch.kenv launch d th.1 th.2).code_is hD, bodyNoBar]) (th_annot hd th).inv g hxs
  simp only [ann] at hA
  rcases hA with ⟨h32, v, n, q, m, ls, hn, hm, hls, hr⟩ | ⟨h32, hr⟩
  · have hmem : ∀ r ∈ runs th, ReadsBy (f d) r := hq th
    rw [hr] at hmem
    obtain rfl : v = .num 1 := (hmem (ldS v) (by simp) s4 v rfl).trans (by simp [f])
    obtain rfl : q = .num 4096 := (hmem (ldP q) (by simp) p8 q rfl).trans hf1
    have hm' : m = 4096 := by simp [Loaded] at hm; omega
    have hn' : n = 1 := by simp [Loaded] at hn; omega
    subst hm' hn'
    rw [Nat.mod_eq_of_lt (by norm_num : 4096 < 2 ^ 64), bytes_word hD] at hls; cases hls
    rw [hr]; simp [recs, h32, pre, R32]
  · rw [hr]; by_cases h0 : (th.2 : Nat) = 0 <;> simp [recs, h0, h32, pre, R0, Ro]

end

end NoBar


/-- Thread 0 and thread 32. -/
def t0 : Th := (⟨0, by decide⟩, ⟨0, by decide⟩)
def t32 : Th := (⟨0, by decide⟩, ⟨32, by decide⟩)


/-! ## The twin without the barrier: the race -/

namespace NoBar

theorem pos_R0 : positions R0 = [(4, 0, 0, .acc ⟨s4, .write .weak 1⟩), (7, 0, 0, .exit)] := rfl
theorem pos_R32 : positions R32 = [(5, 0, 0, .acc ⟨s4, .read .weak .ret (.num 1)⟩),
    (6, 0, 0, .acc ⟨p8, .read .weak .ret (.num 4096)⟩), (8, 0, 0, .acc ⟨word, .write .weak (1 % 2 ^ 32)⟩),
    (9, 0, 0, .exit)] := rfl
theorem pos_Ro : positions Ro = [(5, 0, 0, .exit)] := rfl

/-- **The runs' events**, by position: thread 0's store and exit, thread 32's loads, store and exit, the others' exits. -/
theorem pos_recs {t i k j : Nat} {x : Ev Loc} (h : (i, k, j, x) ∈ positions (recs t)) :
    k = 0 ∧ j = 0 ∧ ((t = 0 ∧ (i = 4 ∧ x = .acc ⟨s4, .write .weak 1⟩ ∨ i = 7 ∧ x = .exit)) ∨
      (t = 32 ∧ (i = 5 ∧ x = .acc ⟨s4, .read .weak .ret (.num 1)⟩ ∨ i = 6 ∧ x = .acc ⟨p8, .read .weak .ret (.num 4096)⟩ ∨
        i = 8 ∧ x = .acc ⟨word, .write .weak 1⟩ ∨ i = 9 ∧ x = .exit)) ∨ (t ≠ 0 ∧ t ≠ 32 ∧ i = 5 ∧ x = .exit)) := by
  unfold recs at h
  split_ifs at h with h0 h32
  · subst h0; rw [pos_R0] at h; simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> simp
  · subst h32; rw [pos_R32] at h; simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> simp
  · rw [pos_Ro] at h; simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h; simp [h0, h32]

theorem s4_word : ∀ l ∈ s4, l ∉ word := by
  simp only [s4, word, List.mem_map, List.mem_range]; rintro l ⟨a, -, rfl⟩ ⟨b, -, h⟩; simp at h
theorem s4_p8 : ∀ l ∈ s4, l ∉ p8 := by
  simp only [s4, p8, List.mem_map, List.mem_range]; rintro l ⟨a, -, rfl⟩ ⟨b, -, h⟩; simp at h
theorem p8_word : ∀ l ∈ p8, l ∉ word := by
  simp only [p8, word, List.mem_map, List.mem_range]; rintro l ⟨a, -, rfl⟩ ⟨b, -, h⟩; simp at h

/-- Every record of the twin's runs is data. -/
theorem data_recs (t : Nat) : ∀ r ∈ recs t, r.Data 0 := by
  unfold recs; split_ifs <;> simp [R0, R32, Ro, e, stS, ldS, ldP, stG, ex, StepOut.Data, Ev.Data, s4, p8, word]

/-- So every record is of round 0, and of its part 0. -/
theorem rnd_recs (t i : Nat) : rnd (recs t) i = 0 := by
  simp only [rnd, List.length_eq_zero_iff, List.filter_eq_nil_iff]
  exact fun r hr => by simp [(data_recs t r (List.mem_of_mem_take hr)).isBar]

theorem part_recs (t i k : Nat) : Finish.part (recs t) i k = 0 := by
  unfold Finish.part; split_ifs with h
  · obtain ⟨r, hr, hb⟩ := Option.map_eq_some_iff.1 h
    rw [(data_recs t r (List.mem_of_getElem? hr)).isBar] at hb; cases hb
  · rfl

end NoBar

/-! ## The twin without the barrier: bad -/

open NoBar in
/-- **Without its barrier the toy races**, on the launch of one CTA of 33 threads, for the code `textNoBar` decodes to:
complete runs of every thread (thread 0 stores 1 to `s`; thread 32 loads `s`, reading 1, and the parameter, and stores
what it read to the word), meeting no warp instance, have an admitted execution (`Finish.realizable`, at the round
order) in which thread 0's store and thread 32's load of `s` race (S:7116–7119): both weak, 4-byte, in one round, at
`s`'s first byte (`Finish.race`). -/
theorem nobar_bad {d : KDecoded} (hd : decodeKernelText textNoBar = .ok d) :
    launch.Admits d ∧ ∃ runs, (launch.prog d).Complete runs ∧ (launch.prog d).Met runs ∧
      ∃ (E : Type) (G : Exec (ids Th Nat Nat Loc) E), (launch.prog d).Executes runs G ∧ G.Admitted ∧ G.Race := by
  obtain ⟨runs, hc, hr⟩ := runs_exist hd
  have hD := KDecoded.is_of decodedNoBar hd
  -- phased with no barrier, so `Canon` holds vacuously
  have hph : ∀ th : Th, Phased (launch.env d th.1 th.2) th.1 ((fun _ _ _ => 0 : Nat → Nat → Nat → Nat) th.1 (th.2 / 32))
      ((fun _ => 0 : Nat → Nat) th.1) (runs th) := fun th => by
    simpa using Finish.ph_data (env := launch.env d th.1 th.2) (c := th.1) (site := fun _ => 0) (rs := []) .nil
      (tl := runs th) fun r hr' => by rw [hr th] at hr'; rw [KLaunch.line_cta th.1]; exact data_recs _ r hr'
  have hcan : Finish.Canon launch d (fun _ _ _ => 0) runs := fun th m c i u0 w0 u w hm => by
    rw [hr th] at hm
    have h1 := (data_recs _ _ hm).isBar
    rw [Phased.launch_bar] at h1; cases h1
  have hu := Finish.units (M := fun _ => 0) hph hcan
  -- the events: what writes, and that every access is weak
  have hev : ∀ {t : Th} {i k j : Nat} {x : Ev Loc} (hg : Real.Good runs (.own t i k j)), ownAt runs t i k j = some x →
      (Real.X (launch.prog d) runs (Finish.rank runs)).ev ⟨.own t i k j, hg⟩ = .own t (t, i) k x ∧ k = 0 ∧ j = 0 ∧
      (((t.2 : Nat) = 0 ∧ (i = 4 ∧ x = .acc ⟨s4, .write .weak 1⟩ ∨ i = 7 ∧ x = .exit)) ∨
      ((t.2 : Nat) = 32 ∧ (i = 5 ∧ x = .acc ⟨s4, .read .weak .ret (.num 1)⟩ ∨ i = 6 ∧ x = .acc ⟨p8, .read .weak .ret (.num 4096)⟩ ∨
        i = 8 ∧ x = .acc ⟨word, .write .weak 1⟩ ∨ i = 9 ∧ x = .exit)) ∨ ((t.2 : Nat) ≠ 0 ∧ (t.2 : Nat) ≠ 32 ∧ i = 5 ∧ x = .exit)) :=
    fun hg hx => by
      have hp := ownAt_mem hx; rw [hr] at hp
      exact ⟨Real.ev_own hg hx, pos_recs hp⟩
  have hweak : ∀ e, (∀ l ∈ (Real.X (launch.prog d) runs (Finish.rank runs)).fp e, ∃ p, l.ByteAt p) →
      (Real.X (launch.prog d) runs (Finish.rank runs)).strong e = false := by
    rintro ⟨n, hg⟩ -
    cases n with
    | init l => simp [Exec.strong, Exec.scope?, Real.X, Real.On, Real.G0, Real.ev, Exec.acc?]
    | unit _ _ _ => exact absurd hg (Real.not_unit hu)
    | own t i k j =>
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hg
      obtain ⟨he, -, -, h⟩ := hev hg hx
      rcases h with ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, rfl⟩⟩ | ⟨-, -, -, rfl⟩ <;>
        simp [Exec.strong, Exec.scope?, he, Op.scope?, Exec.acc?]
  have ha : ownAt runs t0 4 0 0 = some (.acc ⟨s4, .write .weak 1⟩) := by unfold ownAt; rw [hr t0]; rfl
  have hb : ownAt runs t32 5 0 0 = some (.acc ⟨s4, .read .weak .ret (.num 1)⟩) := by unfold ownAt; rw [hr t32]; rfl
  have hga : Real.Good runs (.own t0 4 0 0) := by simp [Real.Good, ha]
  have hgb : Real.Good runs (.own t32 5 0 0) := by simp [Real.Good, hb]
  have hea := (hev hga ha).1
  have heb := (hev hgb hb).1
  have hwr : ∀ w l, (Real.X (launch.prog d) runs (Finish.rank runs)).Writes w →
      ¬(Real.X (launch.prog d) runs (Finish.rank runs)).IsInit w → (Real.X (launch.prog d) runs (Finish.rank runs)).In w l →
      w = ⟨.own t0 4 0 0, hga⟩ ∨ l ∈ word := by
    rintro ⟨n, hg⟩ l hw hiw hl
    cases n with
    | init l' => exact absurd ⟨l', _, rfl⟩ hiw
    | unit _ _ _ => exact absurd hg (Real.not_unit hu)
    | own t i k j =>
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hg
      obtain ⟨he, rfl, rfl, h⟩ := hev hg hx
      rcases h with ⟨h0, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨-, -, rfl, rfl⟩
      · left; obtain rfl := KLaunch.line_th_eq (th' := t0) h0; rfl
      all_goals try (simp [Exec.Writes, Exec.acc?, he, Op.writes] at hw; done)
      right; simpa [Exec.In, Exec.fp, he, Ev.fp] using hl
  -- the race: thread 0's store and thread 32's load of `s`, both of round 0
  have hrace : (Real.X (launch.prog d) runs (Finish.rank runs)).Race :=
    Finish.race (M := fun _ => 0) hph hcan hweak hea heb (by simp [Ev.Data, s4, t0]) (by simp [Ev.Data, s4, t32])
      (by simp [t0, t32]) (.inr (by rw [hr, hr, rnd_recs, rnd_recs])) (l := .byte "s" (some (0, none)) 0)
      (by simp [Exec.In, Exec.fp, hea, Ev.fp, s4]) (by simp [Exec.In, Exec.fp, heb, Ev.fp, s4])
      (.inr (by simp [Exec.Writes, Exec.acc?, hea, Op.writes])) (.inl (by simp [Exec.Reads, Exec.acc?, heb, Op.reads]))
      (.inl (by simp [Exec.Writes, Exec.acc?, hea, Op.writes]))
  refine (fun ⟨hmet, hex, hadm⟩ => ⟨admits hD
    (KDecoded.dirs_of (by native_decide : (decodeKernelText textNoBar).toOption.map (·.dirs) = some []) hd), runs, hc, hmet, _, _, hex, hadm, hrace⟩)
    (Finish.realizable (M := fun _ => 0) hph hcan fun r hrd hri hbyte => ?_)
  -- a byte read: thread 32's load of `s` or of the parameter
  obtain ⟨n, hg⟩ := r
  cases n with
  | init l => exact absurd ⟨l, _, rfl⟩ hri
  | unit _ _ _ => exact absurd hg (Real.not_unit hu)
  | own t i k j =>
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hg
  obtain ⟨he, rfl, rfl, h⟩ := hev hg hx
  rcases h with ⟨-, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨h32, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨-, -, rfl, rfl⟩
  all_goals try (simp [Exec.Reads, Exec.acc?, he, Op.reads] at hrd; done)
  · -- `s`: thread 0's store, ranked before it (round 0, part 0, slot 0 before slot 32)
    have hfp : (Real.X (launch.prog d) runs (Finish.rank runs)).fp ⟨.own t 5 0 0, hg⟩ = s4 := by
      simp [Exec.fp, he, Ev.fp]
    rw [show (Real.X (launch.prog d) runs (Finish.rank runs)).rv ⟨.own t 5 0 0, hg⟩ = .num 1 by
      simp [Exec.rv, he, Op.rv?, Exec.acc?]]
    refine Finish.returns_last (w₀ := ⟨.own t0 4 0 0, hga⟩) (by simp [Exec.Writes, Exec.acc?, hea, Op.writes])
      (not_init_own hea) (by rw [hfp]; simp [Exec.fp, hea, Ev.fp])
      (by rw [hfp]; exact (List.nodup_range).map fun _ _ h => by cases h; rfl)
      (by simp [Exec.wv, hea, Exec.acc?])
      (by rw [hfp, width_sum (k := 8) fun l hl => by simp only [s4, List.mem_map] at hl; obtain ⟨_, _, rfl⟩ := hl; rfl]; decide)
      ((Finish.rank_lt runs hga hg ha hx).2
        (.inr ⟨by rw [hr, hr, rnd_recs, rnd_recs], .inr ⟨by rw [hr, hr, part_recs, part_recs],
          .inl (by simp [Finish.slot, t0, KLaunch.line_cta t.1, h32])⟩⟩)) fun w l hw hiw hwl hl hne => ?_
    rcases hwr w l hw hiw hwl with rfl | hlw
    · exact absurd rfl hne
    · exact absurd hlw (s4_word l (hfp ▸ hl))
  · -- the parameter: its initial bytes, the argument's (nothing else writes them)
    have hfp : (Real.X (launch.prog d) runs (Finish.rank runs)).fp ⟨.own t 6 0 0, hg⟩ = p8 := by
      simp [Exec.fp, he, Ev.fp]
    rw [show (Real.X (launch.prog d) runs (Finish.rank runs)).rv ⟨.own t 6 0 0, hg⟩ = .num 4096 by
      simp [Exec.rv, he, Op.rv?, Exec.acc?], hfp]
    refine returns_inits (fun w l hrf => ?_) (fun i i' l h1 h2 => ?_) (by decide)
      (fun l hl => by obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hl; exact (init_num_bits _ d (init_p hD i l hi) :))
    · have hl : l ∈ p8 := by
        have : (Real.X (launch.prog d) runs (Finish.rank runs)).In ⟨.own t 6 0 0, hg⟩ l := hrf.2.2.1
        rw [Exec.In, hfp] at this; exact this
      obtain rfl := Real.rf_init hrf fun w' hw' hwl' _ => by
        by_contra hiw
        rcases hwr w' l hw' hiw hwl' with rfl | hlw
        · exact s4_p8 l (by simpa [Exec.In, Exec.fp, hea, Ev.fp] using hwl') hl
        · exact p8_word l hl hlw
      obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hl
      exact ⟨i, hi, by simp [Real.X, Real.On, Real.G0, Real.ev, KLaunch.prog, init_p hD i l hi]⟩
    · obtain ⟨h1', rfl⟩ := List.getElem?_eq_some_iff.1 h1
      obtain ⟨h2', h2⟩ := List.getElem?_eq_some_iff.1 h2
      exact ((List.Nodup.getElem_inj_iff ((List.nodup_range).map fun _ _ h => by cases h; rfl : p8.Nodup)).1 h2).symm

#print axioms nobar_bad
#print axioms toy_admits


/-! ## The twin whose thread 0 skips the barrier: a thread -/

namespace Skip

/-- **The code's annotation**, line by line, for the thread whose `%tid.x` is `t`, through the barrier: the records so
far and the registers later lines read. Thread 0 skips the barrier and runs to its exit; another thread's records are
followed to the barrier's meeting, after which only the absence of a fault is kept. Line 15 is the exited state. -/
def ann (env : Env Reg Loc) (t : Nat) : Nat → TState Reg → List (StepOut Loc) → Prop
  | 0, s, rs => s.fault = false ∧ s.meets = 0 ∧ rs = [] ∧ s.regs 0 = some t
  | 1, s, rs => s.fault = false ∧ s.meets = 0 ∧ rs = [e] ∧ s.regs 1 = some t
  | 2, s, rs => s.fault = false ∧ s.meets = 0 ∧ rs = [e, e] ∧ s.regs 1 = some t ∧
      s.regs 2 = some (if t = 0 then 0 else 1)
  | 3, s, rs => s.fault = false ∧ s.meets = 0 ∧ t = 0 ∧ rs = [e, e, e] ∧ s.regs 1 = some t ∧
      s.regs 2 = some 0
  | 4, s, rs => s.fault = false ∧ s.meets = 0 ∧ t = 0 ∧ rs = [e, e, e, e] ∧
      s.regs 1 = some t ∧ s.regs 2 = some 0 ∧ s.regs 3 = some 1
  | 5, s, rs => s.meets = 0 ∧ s.regs 1 = some t ∧ s.regs 2 = some (if t = 0 then 0 else 1) ∧
      ((s.fault = false ∧ rs = pre t) ∨
        (s.fault = true ∧ t ≠ 0 ∧ ∃ i, (i.all (·.site == 5) && i.all (·.arg == 0)) = false ∧ rs = pre t ++ [badRec env 0 5 i]))
  | 6, s, rs => s.fault = false ∧ s.regs 1 = some t ∧ ((t = 0 ∧ rs = pre t ++ [e]) ∨
      (t ≠ 0 ∧ ∃ i u0 w0 u w, rs = pre t ++ [barRec env 0 5 i u0 w0 u w]))
  | 7, s, rs => s.fault = false ∧ s.regs 4 = some (if t = 32 then 0 else 1) ∧ ((t = 0 ∧ rs = pre t ++ [e, e]) ∨
      (t ≠ 0 ∧ ∃ i u0 w0 u w, rs = pre t ++ [barRec env 0 5 i u0 w0 u w, e]))
  | 8, s, rs => s.fault = false ∧ t = 32 ∧ ∃ i u0 w0 u w, rs = pre t ++ [barRec env 0 5 i u0 w0 u w, e, e]
  | 9, s, rs => s.fault = false ∧ t = 32 ∧ ∃ i u0 w0 u w v n, Loaded 4 v n ∧ s.regs 5 = some n ∧
      rs = pre t ++ [barRec env 0 5 i u0 w0 u w, e, e, ldS v]
  | 10, s, rs => s.fault = false ∧ t = 32 ∧ ∃ i u0 w0 u w v n q m, Loaded 4 v n ∧ Loaded 8 q m ∧ s.regs 5 = some n ∧
      s.regs 6 = some m ∧ rs = pre t ++ [barRec env 0 5 i u0 w0 u w, e, e, ldS v, ldP q]
  | 11, s, rs => s.fault = false ∧ t = 32 ∧ ∃ i u0 w0 u w v n q m, Loaded 4 v n ∧ Loaded 8 q m ∧ s.regs 5 = some n ∧
      s.regs 7 = some m ∧ rs = pre t ++ [barRec env 0 5 i u0 w0 u w, e, e, ldS v, ldP q, e]
  | 12, s, rs => s.fault = false ∧ ((t = 0 ∧ rs = pre t ++ [e, e, e]) ∨ (t = 32 ∧ ∃ i u0 w0 u w v n q m ls,
      Loaded 4 v n ∧ Loaded 8 q m ∧ env.bytes (.sp .global) 4 4 (m % 2 ^ 64) = some ls ∧
      rs = pre t ++ [barRec env 0 5 i u0 w0 u w, e, e, ldS v, ldP q, e, stG ls n]) ∨
      (t ≠ 0 ∧ t ≠ 32 ∧ ∃ i u0 w0 u w, rs = pre t ++ [barRec env 0 5 i u0 w0 u w, e, e]))
  | 14, s, rs => s.fault = false ∧ ((t = 0 ∧ rs = pre t ++ [e, e, e, ex]) ∨ (t = 32 ∧ ∃ i u0 w0 u w v n q m ls,
      Loaded 4 v n ∧ Loaded 8 q m ∧ env.bytes (.sp .global) 4 4 (m % 2 ^ 64) = some ls ∧
      rs = pre t ++ [barRec env 0 5 i u0 w0 u w, e, e, ldS v, ldP q, e, stG ls n, ex]) ∨
      (t ≠ 0 ∧ t ≠ 32 ∧ ∃ i u0 w0 u w, rs = pre t ++ [barRec env 0 5 i u0 w0 u w, e, e, ex]))
  | _, _, _ => False

/-- The annotation at the state's line, no line past the exited one. -/
def A (env : Env Reg Loc) (t : Nat) (s : TState Reg) (rs : List (StepOut Loc)) : Prop := s.pc ≤ 14 ∧ ann env t s.pc s rs

section Thread

variable {env : Env Reg Loc} {d : KDecoded} {vals : PTX.SReg → Nat} (hk : KEnv env d vals)
  (hD : d.Is bodySkip [.tid .x] params) (hs : env.bytes (.sp .shared) 4 4 (env.window + 1024) = some s4)
include hk hD hs

/-- **The annotation holds of every run**, each step lowering `BarHandoff.μ`. -/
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
    obtain ⟨hm, hr1, hr2, hA⟩ := hA
    have hrs : rs = pre (vals (.tid .x)) := by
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
    rcases hp with ⟨hh, hp⟩ | ⟨hh, rfl, rfl⟩
    · have ht0 : vals (.tid .x) ≠ 0 := by
        intro h0; simp [Guard.eval, TState.num, TState.val, hr2, h0] at hh
      simp [Instr.step, meetStep, Instr.mask, full, MeetOk, ArgOk, hb, TState.barId, TState.num, TState.val, Env.barCount] at hp
      obtain ⟨i, u0, w0, u, w, hp⟩ := hp
      split_ifs at hp with hok
      · simp only [Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl⟩ := hp
        refine ⟨⟨by simp [TState.adv, hpc], ?_⟩, by simp [μ, TState.adv, hpc, hf]⟩
        simp only [ann, TState.adv, hpc, hf, true_and]
        exact ⟨hr1, .inr ⟨ht0, i, u0, w0, u, w, by simp [barRec, syncEvs, barEvs, meetEv, hm, hpc]⟩⟩
      · simp only [Prod.mk.injEq] at hp
        obtain ⟨rfl, rfl⟩ := hp
        refine ⟨⟨by simp [hpc], ?_⟩, by simp [μ, hpc, hf]⟩
        simp only [ann, hpc, hm, hr1, hr2, true_and]
        exact .inr ⟨ht0, i, by simpa [hpc] using hok, by simp [badRec, meetEv, hm, hpc]⟩
    · have ht0 : vals (.tid .x) = 0 := by
        by_contra h0; simp [Guard.eval, TState.num, TState.val, hr2, h0] at hh
      refine ⟨⟨by simp [TState.adv, hpc], ?_⟩, by simp [μ, TState.adv, hpc, hf]⟩
      simp only [ann, TState.adv, hpc, hf, true_and]
      exact ⟨hr1, .inl ⟨ht0, by simp [e]⟩⟩
  interval_cases k
  all_goals try (simp [ann] at hA; done)
  all_goals kstep hcode hpc hv [A, ann, μ, TState.adv, TState.set, TState.num, TState.val, e, stS, barRec, ldS, ldP, stG,
    ex, pre, bodySkip, hf, flag ht]

/-- **Progress** of thread 0 everywhere and of another thread but at the barrier's line, its loads reading what `f`
picks, the global store's where its address names bytes. -/
theorem progress (f : List Loc → Val) {s : TState Reg} {rs : List (StepOut Loc)} (hA : A env (vals (.tid .x)) s rs)
    (hx : ¬Exited env s) (hP : vals (.tid .x) = 0 ∨ s.pc ≠ 5)
    (hst : s.pc = 11 → (env.bytes (.sp .global) 4 4 (s.num env (.disp 7 64 0))).isSome) :
    ∃ r s', Valid env s r s' ∧ ReadsBy f r := by
  have hcode := hk.code_is hD
  have hp := bytes_p hk hD
  obtain ⟨hle, hA⟩ := hA
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle hP
  interval_cases k
  all_goals try (simp [ann] at hA; done)
  all_goals try (rcases hP with hP | hP <;> [skip; (exfalso; omega)])
  all_goals kprog hcode hpc (ReadsBy f) [A, ann, Exited, bodySkip, pre]

/-- Where a thread other than 0 is after at most 4 records: at the line their number names, or at the barrier's line
before its meeting. -/
theorem short (ht0 : vals (.tid .x) ≠ 0) {s : TState Reg} {rs : List (StepOut Loc)} (h : A env (vals (.tid .x)) s rs)
    (hl : rs.length ≤ 3) :
    (s.pc = rs.length ∧ rs.length ≤ 2) ∨ (s.pc = 5 ∧ rs = pre (vals (.tid .x)) ∧ s.fault = false ∧
      s.meets = 0 ∧ s.regs 2 = some 1) := by
  obtain ⟨hle, hA⟩ := h
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle ⊢
  have hl5 : ∀ (x : StepOut Loc) rs', ¬(pre (vals (.tid .x)) ++ x :: rs').length ≤ 3 := fun x rs' h => by
    simp [pre, ht0] at h <;> omega
  interval_cases k <;> simp only [ann] at hA
  · obtain ⟨-, -, rfl, -⟩ := hA; simp
  · obtain ⟨-, -, rfl, -⟩ := hA; simp
  · obtain ⟨-, -, rfl, -⟩ := hA; simp
  · exact absurd hA.2.2.1 ht0
  · exact absurd hA.2.2.1 ht0
  · obtain ⟨hm, -, hr2, ⟨hf, rfl⟩ | ⟨-, -, i, -, rfl⟩⟩ := hA
    · exact .inr ⟨rfl, rfl, hf, hm, by simpa [ht0] using hr2⟩
    · exact absurd hl (hl5 _ [])
  · obtain ⟨-, -, ⟨h, -⟩ | ⟨-, i, u0, w0, u, w, rfl⟩⟩ := hA
    · exact absurd h ht0
    · exact absurd hl (hl5 _ [])
  · obtain ⟨-, -, ⟨h, -⟩ | ⟨-, i, u0, w0, u, w, rfl⟩⟩ := hA
    · exact absurd h ht0
    · exact absurd hl (hl5 _ _)
  · obtain ⟨-, -, i, u0, w0, u, w, rfl⟩ := hA; exact absurd hl (hl5 _ _)
  · obtain ⟨-, -, i, u0, w0, u, w, v, n, -, -, rfl⟩ := hA; exact absurd hl (hl5 _ _)
  · obtain ⟨-, -, i, u0, w0, u, w, v, n, q, m, -, -, -, -, rfl⟩ := hA; exact absurd hl (hl5 _ _)
  · obtain ⟨-, -, i, u0, w0, u, w, v, n, q, m, -, -, -, -, rfl⟩ := hA; exact absurd hl (hl5 _ _)
  · obtain ⟨-, ⟨h, -⟩ | ⟨-, i, u0, w0, u, w, v, n, q, m, ls, -, -, -, rfl⟩ | ⟨-, -, i, u0, w0, u, w, rfl⟩⟩ := hA
    · exact absurd h ht0
    · exact absurd hl (hl5 _ _)
    · exact absurd hl (hl5 _ _)
  · obtain ⟨-, ⟨h, -⟩ | ⟨-, i, u0, w0, u, w, v, n, q, m, ls, -, -, -, rfl⟩ | ⟨-, -, i, u0, w0, u, w, rfl⟩⟩ := hA
    · exact absurd h ht0
    · exact absurd hl (hl5 _ _)
    · exact absurd hl (hl5 _ _)

/-- **The barrier's step**, with the meeting checks holding: the meeting at instance `i`, its arrival and wait, the
arrival and wait at the CTA's barrier word, reading `u0`, `w0`, `u`, `w`. -/
theorem bar_step {s : TState Reg} (hpc : s.pc = 5) (hf : s.fault = false) (hm : s.meets = 0)
    (hr2 : s.regs 2 = some 1) (i : Offers) (hi : (i.all (·.site == 5) = true ∧ i.all (·.arg == 0) = true)) (u0 w0 u w : Val) :
    Valid env s (barRec env 0 5 i u0 w0 u w) ({ s with meets := s.meets + 1 }.adv) := by
  have hcode := hk.code_is hD
  have hb : full.testBit env.lane.val = true := by
    simp only [full, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]; exact env.lane.isLt
  unfold Valid
  simp only [hcode, hpc, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.getElem?_cons_succ,
    List.getElem?_cons_zero, bodySkip]
  refine ⟨((i, u0, w0), u, w), ?_⟩
  simp [step, hf, Guard.eval, TState.num, TState.val, hr2, Instr.step, meetStep,
    Instr.mask, full, MeetOk, ArgOk, hb, hi, hpc, barRec, syncEvs, barEvs, meetEv, hm, TState.barId, Env.barCount]

end Thread

end Skip

/-! ## The twin whose thread 0 skips the barrier: its runs, stopped where they stall -/

namespace Skip

/-- The warp instances: warp 0's, every lane but 0 offering line 6; warp 1's, lane 0 alone. -/
def ins0 : Offers := fun q => if q.val = 0 then none else some { site := 5 }
def ins1 : Offers := fun q => if q.val = 0 then some { site := 5 } else none

/-- Thread `t`'s barrier record: warp 0's lanes arrive at their word in lane order, lane `t` reading `t - 1` arrivals;
thread 32 meets alone at warp 1's word, reads its own arrival, and arrives first at its CTA's barrier word, reading its
initial state, phase 0 with no arrival, and writing its weight, 32 of the count 64. The values the waits of warp 0 and
the barrier word's wait read are any: those waits never return. -/
def bk (env : Env Reg Loc) (t : Nat) : StepOut Loc :=
  if t < 32 then barRec env 0 5 ins0 (.arrived (t - 1)) (.arrived 31) (.bar ⟨[], 0, (0, none), 0⟩) (.bar ⟨[], 0, (0, none), 0⟩)
  else barRec env 0 5 ins1 (.arrived 0) (.arrived 1) (.bar ⟨[], 0, (0, none), 0⟩) (.bar ⟨[], 32, (0, none), 0⟩)

def insOf (t : Nat) : Offers := if t < 32 then ins0 else ins1
def u0Of (t : Nat) : Val := if t < 32 then .arrived (t - 1) else .arrived 0
def w0Of (t : Nat) : Val := if t < 32 then .arrived 31 else .arrived 1
def wOf (t : Nat) : Val := if t < 32 then .bar ⟨[], 0, (0, none), 0⟩ else .bar ⟨[], 32, (0, none), 0⟩

theorem bk_eq (env : Env Reg Loc) (t : Nat) :
    bk env t = barRec env 0 5 (insOf t) (u0Of t) (w0Of t) (.bar ⟨[], 0, (0, none), 0⟩) (wOf t) := by
  unfold bk insOf u0Of w0Of wOf; split_ifs <;> rfl

/-- The complete runs: thread 0's, skipping the barrier; another thread's through its barrier step, then thread 32's
loads of `s` (1) and of the pointer, its store through it, and its exit, the others' exit. -/
def RS0 : List (StepOut Loc) := [e, e, e, e, stS, e, e, e, ex]
def tl (t : Nat) : List (StepOut Loc) :=
  if t = 32 then [e, e, ldS (.num 1), ldP (.num 4096), e, stG word 1, ex] else [e, e, ex]
def recs (d : KDecoded) (t : Nat) : List (StepOut Loc) :=
  if t = 0 then RS0 else [e, e, e, bk (launch.env d 0 t) t] ++ tl t

section

variable {d : KDecoded} (hd : decodeKernelText textSkip = .ok d)
include hd

/-- A thread's facts, at the launch: its annotation, progress, where it is after 4 records, and the barrier step. -/
theorem th_facts (th : Th) : Annot (launch.env d th.1 th.2) (A (launch.env d th.1 th.2) th.2) μ ∧
    (∀ f s rs, A (launch.env d th.1 th.2) th.2 s rs → ¬Exited (launch.env d th.1 th.2) s →
      ((th.2 : Nat) = 0 ∨ s.pc ≠ 5) → (s.pc = 11 → ((launch.env d th.1 th.2).bytes (.sp .global) 4 4
        (s.num (launch.env d th.1 th.2) (.disp 7 64 0))).isSome) → ∃ r s', Valid (launch.env d th.1 th.2) s r s' ∧ ReadsBy f r) ∧
    ((th.2 : Nat) ≠ 0 → ∀ s rs, A (launch.env d th.1 th.2) th.2 s rs → rs.length ≤ 3 →
      (s.pc = rs.length ∧ rs.length ≤ 2) ∨ (s.pc = 5 ∧ rs = pre th.2 ∧ s.fault = false ∧
        s.meets = 0 ∧ s.regs 2 = some 1)) ∧
    (∀ s, s.pc = 5 → s.fault = false → s.meets = 0 → s.regs 2 = some 1 → ∀ i : Offers,
      (i.all (·.site == 5) = true ∧ i.all (·.arg == 0) = true) → ∀ u0 w0 u w, Valid (launch.env d th.1 th.2) s
        (barRec (launch.env d th.1 th.2) 0 5 i u0 w0 u w) ({ s with meets := s.meets + 1 }.adv)) := by
  have hD := KDecoded.is_of decodedSkip hd
  refine KLaunch.line_th (d := d) (G := 1) (B := 33) (args := [4096]) (allocs := [A0])
    (Q := fun env _ t => env.bytes (.sp .shared) 4 4 (env.window + 1024) = some s4 → Annot env (A env t) μ ∧
      (∀ f s rs, A env t s rs → ¬Exited env s → (t = 0 ∨ s.pc ≠ 5) →
        (s.pc = 11 → (env.bytes (.sp .global) 4 4 (s.num env (.disp 7 64 0))).isSome) → ∃ r s', Valid env s r s' ∧ ReadsBy f r) ∧
      (t ≠ 0 → ∀ s rs, A env t s rs → rs.length ≤ 3 → (s.pc = rs.length ∧ rs.length ≤ 2) ∨ (s.pc = 5 ∧ rs = pre t ∧
        s.fault = false ∧ s.meets = 0 ∧ s.regs 2 = some 1)) ∧
      (∀ s, s.pc = 5 → s.fault = false → s.meets = 0 → s.regs 2 = some 1 → ∀ i : Offers,
        (i.all (·.site == 5) = true ∧ i.all (·.arg == 0) = true) → ∀ u0 w0 u w, Valid env s (barRec env 0 5 i u0 w0 u w) ({ s with meets := s.meets + 1 }.adv)))
    (fun env vals hk _ ht hs => ⟨annot hk hD hs ht, fun f s rs hA hx hP hst => progress hk hD hs f hA hx hP hst,
      fun ht0 s rs hA hl => short hk hD hs ht0 hA hl, fun s h1 h2 h3 h4 i hi u0 w0 u w => bar_step hk hD hs h1 h2 h3 h4 i hi u0 w0 u w⟩)
    (by norm_num) (by norm_num) th ?_
  have := bytes_s decodedSkip_s hd launch th.2
  rw [KLaunch.line_cta th.1]; exact this

/-- **The runs are complete**: each thread's `recs`, from its start to its exit, its loads reading what
`NoBar.f` picks (`s` 1, the parameter the pointer). -/
theorem runs_complete (th : Th) : ∃ s, Run (launch.env d th.1 th.2) (launch.env d th.1 th.2).start (recs d th.2) s ∧
    Exited (launch.env d th.1 th.2) s := by
  have hD := KDecoded.is_of decodedSkip hd
  have hf1 : NoBar.f d p8 = .num 4096 := by simp [NoBar.f, NoBar.p8_ne, inits_p hD]
  obtain ⟨han, hpr, hsh, hbar⟩ := th_facts hd th
  have hlen : (launch.env d th.1 th.2).code.length = 14 := by
    simp [(KLaunch.kenv launch d th.1 th.2).code_is hD, bodySkip]
  have hnx : ∀ s, s.pc < 14 → ¬Exited (launch.env d th.1 th.2) s := fun s h hx => by
    have := List.getElem?_eq_none_iff.1 hx; omega
  have hex : ∀ s, Exited (launch.env d th.1 th.2) s → s.pc ≤ 14 → s.pc = 14 := fun s hx hle => by
    have := List.getElem?_eq_none_iff.1 hx; omega
  by_cases h0 : (th.2 : Nat) = 0
  · -- thread 0 runs to its exit, skipping the barrier
    obtain ⟨rs, s, g, hx, ⟨hle, hA⟩, -⟩ := han.exists_complete (ReadsBy fun _ => .num 0)
      fun s rs hA _ hx => hpr _ s rs hA hx (.inl h0) fun hpc => by
        obtain ⟨-, hA'⟩ := hA; rw [hpc] at hA'; simp only [ann] at hA'; exact absurd hA'.2.1 (by omega)
    have h15 := hex s hx hle
    rw [h15] at hA; simp only [ann] at hA
    obtain ⟨-, ⟨-, rfl⟩ | ⟨h, -⟩ | ⟨h, -⟩⟩ := hA
    · exact ⟨s, by simpa [recs, h0, RS0, pre] using g, hx⟩
    · omega
    · exact absurd h0 h
  · -- another thread runs its first 4 lines, its barrier step, then on to its exit
    have key : ∀ n ≤ 3, ∃ rs s, Run (launch.env d th.1 th.2) (launch.env d th.1 th.2).start rs s ∧
        A (launch.env d th.1 th.2) th.2 s rs ∧ rs.length = n := by
      intro n
      induction n with
      | zero => exact fun _ => ⟨[], _, rfl, han.start, rfl⟩
      | succ n ih =>
        intro hn
        obtain ⟨rs, s, g, hA, hl⟩ := ih (by omega)
        have hpc : s.pc ≤ 2 := by
          rcases hsh h0 s rs hA (by omega) with ⟨h, -⟩ | ⟨-, rfl, -⟩
          · omega
          · simp [pre, h0] at hl; omega
        obtain ⟨r, s', hv, -⟩ := hpr (fun _ => .num 0) s rs hA (hnx s (by omega)) (.inr (by omega))
          (fun h => by omega)
        exact ⟨rs ++ [r], s', g.snoc hv, (han.step hA hv).1, by simp [hl]⟩
    obtain ⟨rs, s, g, hA, hl⟩ := key 3 le_rfl
    rcases hsh h0 s rs hA (by omega) with ⟨-, h⟩ | ⟨h6, rfl, hf, hm, hr2⟩
    · omega
    have hpre : pre th.2 = [e, e, e] := by simp [pre, h0]
    have hb : ∃ i, (i.all (·.site == 5) = true ∧ i.all (·.arg == 0) = true) ∧ ∃ u0 w0 u w, bk (launch.env d 0 th.2) th.2 =
        barRec (launch.env d th.1 th.2) 0 5 i u0 w0 u w := by
      rw [KLaunch.line_cta th.1, bk_eq]; exact ⟨_, by unfold insOf; split_ifs <;> decide, _, _, _, _, rfl⟩
    obtain ⟨i, hi, u0, w0, u, w, hbk⟩ := hb
    have g7 := g.snoc (hbar s h6 hf hm hr2 i hi u0 w0 u w)
    rw [← hbk] at g7
    have hA7 := (han.run g7).1
    -- on to the exit, its loads reading what `NoBar.f` picks
    obtain ⟨rest, s', gr, hx, ⟨hle, hA'⟩, hq⟩ := han.exists_until_from (ReadsBy (NoBar.f d))
      (fun _ rs => ¬pre th.2 ++ [bk (launch.env d 0 th.2) th.2] <+: rs)
      (fun s rs' hAs hq hxs (hS : ¬¬pre th.2 ++ [bk (launch.env d 0 th.2) th.2] <+: rs') => by
        obtain ⟨rs, rfl⟩ := not_not.1 hS
        exact hpr _ s _ hAs hxs (.inr fun h6' => by
            obtain ⟨-, hA6⟩ := hAs; rw [h6'] at hA6; simp only [ann] at hA6
            rcases hA6 with ⟨-, -, -, ⟨-, h⟩ | ⟨-, -, i', -, h⟩⟩
            · have := congrArg List.length h; simp at this
            · simp only [List.append_assoc, List.append_cancel_left_eq, List.cons_append, List.nil_append,
                List.cons.injEq] at h
              rw [bk_eq] at h; simp [barRec, badRec] at h)
          fun hpc => by
            obtain ⟨-, hA'⟩ := hAs
            rw [hpc] at hA'; simp only [ann] at hA'
            obtain ⟨-, -, i', u0', w0', u', w', v, n, q, m, -, hm', -, h7, hrs⟩ := hA'
            obtain rfl : q = .num 4096 := (hq (ldP q) (by rw [hrs]; simp) p8 q rfl).trans hf1
            have : m = 4096 := by simp [Loaded] at hm'; omega
            simp [num_disp h7, this, bytes_word hD])
      _ ({ s with meets := s.meets + 1 }.adv) _ le_rfl hA7 (fun r hr => by
        rcases List.mem_append.1 hr with hr | hr
        · rw [hpre] at hr; simp at hr; subst hr; intro fp u h; cases h
        · simp at hr; subst hr; intro fp u h; rw [bk_eq] at h; simp [barRec] at h)
    replace hx := hx.resolve_right (· (List.prefix_append _ _))
    refine ⟨s', ?_, hx⟩
    have h15 := hex s' hx hle
    rw [h15] at hA'; simp only [ann, List.append_nil] at hA'
    have hrest : rest = tl th.2 := by
      rcases hA' with ⟨-, ⟨h, -⟩ | ⟨h32, i', u0', w0', u', w', v, n, q, m, ls, hn, hm', hls, hrs⟩ |
        ⟨-, h32, i', u0', w0', u', w', hrs⟩⟩
      · exact absurd h h0
      · simp only [List.append_assoc, List.append_cancel_left_eq, List.cons_append, List.nil_append,
          List.cons.injEq] at hrs
        obtain ⟨-, rfl⟩ := hrs
        have hmem : ∀ r ∈ [e, e, ldS v, ldP q, e, stG ls n, ex], ReadsBy (NoBar.f d) r := fun r hr =>
          hq r (by simp only [List.append_nil, List.mem_append]; exact .inr hr)
        obtain rfl : v = .num 1 := (hmem (ldS v) (by simp) s4 v rfl).trans (by simp [NoBar.f])
        obtain rfl : q = .num 4096 := (hmem (ldP q) (by simp) p8 q rfl).trans hf1
        have hm'' : m = 4096 := by simp [Loaded] at hm'; omega
        have hn' : n = 1 := by simp [Loaded] at hn; omega
        subst hm'' hn'
        rw [Nat.mod_eq_of_lt (by norm_num : 4096 < 2 ^ 64), bytes_word hD] at hls; cases hls
        simp [tl, h32]
      · simp only [List.append_assoc, List.append_cancel_left_eq, List.cons_append, List.nil_append,
          List.cons.injEq] at hrs
        obtain ⟨-, rfl⟩ := hrs
        simp [tl, h32]
    rw [hrest] at gr
    have := g7.append gr
    simpa [recs, h0, hpre] using this

end

/-! ### Its events -/

/-- Warp `q`'s word of `bar.sync 0`'s first instance, and the CTA's barrier word. -/
def W (q : Nat) : Loc := .meet 0 q 0
def RL : Loc := .bar 0 0

theorem wl_env (d : KDecoded) (t : Nat) : (launch.env d 0 t).meet 0 = W (t / 32) := rfl
theorem rl_env (d : KDecoded) (t : Nat) : (launch.env d 0 t).bar 0 = RL := rfl
/-- The CTA's count: 32 for each of its two warps. -/
theorem size_env (d : KDecoded) (t : Nat) : (launch.env d 0 t).ctaSize = 64 := rfl

/-- Warp 0 has 32 participants, warp 1 one. -/
theorem peers_lo (d : KDecoded) {t : Nat} (h : t < 32) : (launch.env d 0 t).peers = 32 := by
  have h0 : t / 32 = 0 := by omega
  rw [Env.peers, KLaunch.env_lanes]
  show ((List.finRange 32).filter fun k => ((((List.range 32).filter fun k => t / 32 * 32 + k < 33).map
    (2 ^ ·)).sum).testBit k.val).length = 32
  rw [h0]; decide

theorem peers_hi (d : KDecoded) {t : Nat} (h : t / 32 = 1) : (launch.env d 0 t).peers = 1 := by
  rw [Env.peers, KLaunch.env_lanes]
  show ((List.finRange 32).filter fun k => ((((List.range 32).filter fun k => t / 32 * 32 + k < 33).map
    (2 ^ ·)).sum).testBit k.val).length = 1
  rw [h]; decide

theorem peers_32 (d : KDecoded) : (launch.env d 0 32).peers = 1 := peers_hi d (by decide)

/-- Thread 32, warp 1's one lane, weighs 32 (`KLaunch.line_weight`). -/
theorem weight_32 (d : KDecoded) : weight (launch.env d 0 32) = 32 := by
  simpa using KLaunch.line_weight (d := d) (G := 1) (B := 33) (D := 0) (args := [4096]) (allocs := [A0]) 0 ⟨32, by decide⟩

theorem pos_bar (env : Env Reg Loc) (i : Offers) (u0 w0 u w : Val) :
    positions [e, e, e, barRec env 0 5 i u0 w0 u w] =
    [(3, 0, 0, .meet (env.meet 0) { site := 5, arg := 0 } i),
     (3, 0, 1, .acc ⟨[env.meet 0], .rmw .weak .rendezvousArrive none u0⟩),
     (3, 1, 0, .acc ⟨[env.meet 0], .read .weak (.wait (.reached (env.peers))) w0⟩),
     (3, 2, 0, .acc ⟨[env.bar 0], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 env.ctaSize (weight env)) none u⟩),
     (3, 3, 0, .acc ⟨[env.bar 0], .read (.strong .acquire .cta) (.wait (.past u.phase)) w⟩)] :=
  rfl

theorem pos_RS0 : positions RS0 = [(4, 0, 0, .acc ⟨s4, .write .weak 1⟩), (8, 0, 0, .exit)] := rfl

/-- Where a thread's event sits and what it is: thread 0's store and exit; another thread's barrier events. -/
def Pos (d : KDecoded) (t i k j : Nat) (x : Ev Loc) : Prop :=
  (t = 0 ∧ k = 0 ∧ j = 0 ∧ (i = 4 ∧ x = .acc ⟨s4, .write .weak 1⟩ ∨ i = 8 ∧ x = .exit)) ∨
  (t ≠ 0 ∧ i = 3 ∧
    (k = 0 ∧ j = 0 ∧ x = .meet (W (t / 32)) { site := 5, arg := 0 } (insOf t) ∨
     k = 0 ∧ j = 1 ∧ x = .acc ⟨[W (t / 32)], .rmw .weak .rendezvousArrive none (u0Of t)⟩ ∨
     k = 1 ∧ j = 0 ∧ x = .acc ⟨[W (t / 32)], .read .weak (.wait (.reached ((launch.env d 0 t).peers))) (w0Of t)⟩ ∨
     k = 2 ∧ j = 0 ∧ x = .acc ⟨[RL], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 64 (weight (launch.env d 0 t))) none (.bar ⟨[], 0, (0, none), 0⟩)⟩ ∨
     k = 3 ∧ j = 0 ∧ x = .acc ⟨[RL], .read (.strong .acquire .cta) (.wait (.past 0)) (wOf t)⟩))

/-- A thread's event after its barrier step: a load, the store or the exit. -/
def Post (t i k j : Nat) (x : Ev Loc) : Prop :=
  t ≠ 0 ∧ 4 ≤ i ∧ k = 0 ∧ j = 0 ∧
    (x = .exit ∨ (∃ fp v, x = .acc ⟨fp, .read .weak .ret v⟩) ∨ ∃ fp n, x = .acc ⟨fp, .write .weak n⟩)

theorem pos_tl (t : Nat) : posFrom 4 (tl t) = if t = 32 then [(6, 0, 0, .acc ⟨s4, .read .weak .ret (.num 1)⟩),
    (7, 0, 0, .acc ⟨p8, .read .weak .ret (.num 4096)⟩), (9, 0, 0, .acc ⟨word, .write .weak (1 % 2 ^ 32)⟩),
    (10, 0, 0, .exit)] else [(6, 0, 0, .exit)] := by
  unfold tl; split_ifs <;> rfl

theorem pos_recs {d : KDecoded} {t i k j : Nat} {x : Ev Loc} (h : (i, k, j, x) ∈ positions (recs d t)) :
    Pos d t i k j x ∨ Post t i k j x := by
  unfold recs at h
  split_ifs at h with h0
  · left
    rw [pos_RS0] at h; simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at h
    rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;> simp [Pos, h0]
  · rw [bk_eq, positions, posFrom_append] at h
    rcases List.mem_append.1 h with h | h
    · left
      rw [← positions, pos_bar, wl_env, rl_env, size_env] at h
      simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at h
      rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ |
        ⟨rfl, rfl, rfl, rfl⟩ <;> simp [Pos, h0, Val.phase]
    · right
      simp only [List.length_cons, List.length_nil] at h
      rw [pos_tl] at h
      split_ifs at h <;> simp only [List.mem_cons, List.not_mem_nil, Prod.mk.injEq, or_false] at h
      · rcases h with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ <;>
          simp [Post, h0]
      · obtain ⟨rfl, rfl, rfl, rfl⟩ := h; simp [Post, h0]

theorem Pos.bounds {d : KDecoded} {t i k j : Nat} {x : Ev Loc} (h : Pos d t i k j x) : i ≤ 8 ∧ k ≤ 3 ∧ j ≤ 1 := by
  rcases h with ⟨-, rfl, rfl, ⟨rfl, -⟩ | ⟨rfl, -⟩⟩ |
    ⟨-, rfl, ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩ | ⟨rfl, rfl, -⟩⟩ <;> decide

/-- The events done at the stall: the initial values, thread 0's, every other thread's meeting and arrival at its warp
word, and thread 32's wait there and arrival at the CTA's barrier word. -/
def DN : Name Th Loc → Prop
  | .init _ => True
  | .own t i k _ => (t.2 : Nat) = 0 ∨ (i ≤ 3 ∧ (k = 0 ∨ ((t.2 : Nat) = 32 ∧ k ≤ 2)))
  | .unit .. => False

/-- The stall's rank: by position, a thread's index breaking ties (so warp 0's lanes arrive in lane order). -/
def rkN : Name Th Loc → Nat
  | .init _ => 0
  | .own t i k j => 1 + i * 1000 + k * 100 + j * 40 + t.2
  | .unit .. => 0
section Defs

variable (runs : Th → List (StepOut Loc))

/-- The events done. -/
abbrev Sub : Type := {e : Real.Node runs // DN e.1}

/-- The stall's rank of them. -/
def rk (x : Sub runs) : Nat := rkN x.1.1

end Defs


section Stall

variable {d : KDecoded} {runs : Th → List (StepOut Loc)}

set_option quotPrecheck false in
/-- **The stall's execution**: the events done (`Real.On`), each byte read from the write of it ranked last before the
read. -/
local notation "𝔻" => Real.On (launch.prog d) runs (Subtype.val : Sub runs → Real.Node runs) (rk runs)

/-- A read returns the object state of the write of its byte ranked last before it. -/
theorem returns_h {r w₀ : Sub runs} {l₀ : Loc} (hrd : (𝔻).Reads r) (hi : ¬(𝔻).IsInit r)
    (hl : (𝔻).In r l₀) (hw : (𝔻).Writes w₀) (hwl : (𝔻).In w₀ l₀) (hlt : rk runs w₀ < rk runs r)
    (hlast : ∀ w', (𝔻).Writes w' → (𝔻).In w' l₀ → rk runs w' < rk runs r → rk runs w' ≤ rk runs w₀)
    (ho : ((𝔻).wv w₀).obj = true) (hv : (𝔻).rv r = (𝔻).wv w₀) :
    (𝔻).Returns (fun w l => (𝔻).rf w l r) ((𝔻).fp r) ((𝔻).rv r) := by
  rw [hv]; exact Real.returns_obj (l₀ := l₀) ⟨hrd, hi, hl, hw, hwl, hlt, hlast⟩ ho

variable (hr : ∀ th : Th, runs th = recs d th.2)
include hr

theorem ownAt_bar {t : Th} (h0 : (t.2 : Nat) ≠ 0) (k j : Nat) : ownAt runs t 3 k j =
    ((barRec (launch.env d 0 t.2) 0 5 (insOf t.2) (u0Of t.2) (w0Of t.2) (.bar ⟨[], 0, (0, none), 0⟩) (wOf t.2)).own[k]?).bind (·[j]?) := by
  simp [ownAt, hr t, recs, h0, bk_eq]

theorem good_bar {t : Th} (h0 : (t.2 : Nat) ≠ 0) {k j : Nat} (hk : k ≤ 3) (hj : j = 0 ∨ (k = 0 ∧ j = 1)) :
    Real.Good runs (.own t 3 k j) := by
  show (ownAt runs t 3 k j).isSome = true
  rw [ownAt_bar hr h0]
  rcases hj with rfl | ⟨rfl, rfl⟩
  · interval_cases k <;> rfl
  · rfl

/-- The runs start no unit. -/
theorem units : ∀ t, ∀ r ∈ runs t, r.unit = [] := by
  intro t
  rw [hr t]
  unfold recs
  split_ifs
  · simp [RS0, e, stS, ex]
  · unfold tl; split_ifs <;> simp [bk_eq, barRec, e, ldS, ldP, stG, ex]

/-- **What an event is**: an initial value, or a thread's event at its position (`Pos`). -/
theorem node_pos (e : Real.Node runs) :
    (∃ l, e.1 = .init l ∧ (Real.X (launch.prog d) runs).ev e = .init l (launch.init d l)) ∨
    ∃ t i k j x, e.1 = .own t i k j ∧ (Real.X (launch.prog d) runs).ev e = .own t (t, i) k x ∧
      (Pos d t.2 i k j x ∨ Post t.2 i k j x) := by
  obtain ⟨n, hn⟩ := e
  rcases n with l | ⟨t, i, k, j⟩ | ⟨t, i, j⟩
  · exact .inl ⟨l, rfl, rfl⟩
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hn
    have hm := ownAt_mem hx
    rw [hr t] at hm
    exact .inr ⟨t, i, k, j, x, rfl, Real.ev_own hn hx, pos_recs hm⟩
  · exact absurd hn (Real.not_unit (units hr))

theorem sub_pos (x : Sub runs) :
    (∃ l, x.1.1 = .init l ∧ (𝔻).ev x = .init l (launch.init d l)) ∨
    ∃ t i k j y, x.1.1 = .own t i k j ∧ (𝔻).ev x = .own t (t, i) k y ∧ Pos d t.2 i k j y ∧
      ((t.2 : Nat) = 0 ∨ k = 0 ∨ ((t.2 : Nat) = 32 ∧ k ≤ 2)) := by
  obtain ⟨⟨n, hn⟩, hD⟩ := x
  rcases n with l | ⟨t, i, k, j⟩ | ⟨t, i, j⟩
  · exact .inl ⟨l, rfl, rfl⟩
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hn
    have hm := ownAt_mem hy
    rw [hr t] at hm
    have hD' : (t.2 : Nat) = 0 ∨ (i ≤ 3 ∧ (k = 0 ∨ ((t.2 : Nat) = 32 ∧ k ≤ 2))) := hD
    rcases pos_recs hm with hp | ⟨ht0, hi5, -⟩
    swap
    · exfalso; omega
    exact .inr ⟨t, i, k, j, y, rfl, Real.On.ev_own rfl hy, hp, by omega⟩
  · exact absurd hn (Real.not_unit (units hr))


/-- Distinct overlapping events of the stall have distinct ranks. -/
theorem h_ne : ∀ a b, (𝔻).Overlap a b → a ≠ b → rk runs a ≠ rk runs b := by
  intro a b ⟨l, hla, hlb⟩ hne heq
  apply hne
  rcases sub_pos hr a with ⟨la, hna, hea⟩ | ⟨ta, ia, ka, ja, ya, hna, hea, hpa, -⟩ <;>
    rcases sub_pos hr b with ⟨lb, hnb, heb⟩ | ⟨tb, ib, kb, jb, yb, hnb, heb, hpb, -⟩
  · have h1 : l = la := by simpa [Exec.In, Exec.fp, hea] using hla
    have h2 : l = lb := by simpa [Exec.In, Exec.fp, heb] using hlb
    exact Subtype.ext (Subtype.ext (hna.trans (by rw [← h1, h2, ← hnb])))
  · simp only [rk, hna, hnb, rkN] at heq; omega
  · simp only [rk, hna, hnb, rkN] at heq; omega
  · simp only [rk, hna, hnb, rkN] at heq
    obtain ⟨hi1, hk1, hj1⟩ := hpa.bounds
    obtain ⟨hi2, hk2, hj2⟩ := hpb.bounds
    have ht1 : (ta.2 : Nat) < 33 := ta.2.isLt
    have ht2 : (tb.2 : Nat) < 33 := tb.2.isLt
    have e1 : ia = ib := by
      rcases Nat.lt_trichotomy ia ib with h | h | h
      · omega
      · exact h
      · omega
    subst e1
    have e2 : ka = kb := by
      rcases Nat.lt_trichotomy ka kb with h | h | h
      · omega
      · exact h
      · omega
    subst e2
    have e3 : ja = jb := by
      rcases Nat.lt_trichotomy ja jb with h | h | h
      · omega
      · exact h
      · omega
    subst e3
    obtain rfl := KLaunch.line_th_eq (by omega : (ta.2 : Nat) = tb.2)
    exact Subtype.ext (Subtype.ext (hna.trans hnb.symm))

theorem h_po : ∀ a b, (𝔻).po a b → rk runs a < rk runs b := by
  rintro a b ⟨t, r, r', k, k', x, y, ha, hb, hor⟩
  rcases sub_pos hr a with ⟨la, -, hea⟩ | ⟨ta, ia, ka, ja, ya, hna, hea, hpa, -⟩
  · rw [hea] at ha; cases ha
  rcases sub_pos hr b with ⟨lb, -, heb⟩ | ⟨tb, ib, kb, jb, yb, hnb, heb, hpb, -⟩
  · rw [heb] at hb; cases hb
  rw [hea] at ha; rw [heb] at hb
  obtain ⟨rfl, rfl, rfl, -⟩ := Event.own.inj ha
  obtain ⟨rfl, rfl, rfl, -⟩ := Event.own.inj hb
  have hor' : ia < ib ∨ (ia = ib ∧ ka < kb) := by simpa [Real.On, Real.G0] using hor
  obtain ⟨-, hk1, hj1⟩ := hpa.bounds
  obtain ⟨-, hk2, hj2⟩ := hpb.bounds
  simp only [rk, hna, hnb, rkN]
  omega

/-- The stall's writes at a location: its initial value, thread 0's store (at `s`), an arrival at a warp word, or
thread 32's arrival at the CTA's barrier word. -/
theorem sub_writes {w : Sub runs} {l : Loc} (hw : (𝔻).Writes w) (hl : (𝔻).In w l) :
    (w.1.1 = .init l ∧ (𝔻).wv w = launch.init d l) ∨ l ∈ s4 ∨
    (∃ t : Th, (t.2 : Nat) ≠ 0 ∧ w.1.1 = .own t 3 0 1 ∧ l = W (t.2 / 32) ∧
      (𝔻).wv w = .arrived (if (t.2 : Nat) < 32 then t.2 else 1)) ∨
    (∃ t : Th, (t.2 : Nat) = 32 ∧ w.1.1 = .own t 3 2 0 ∧ l = RL ∧ (𝔻).wv w = .bar ⟨[], 32, (0, none), 0⟩) := by
  rcases sub_pos hr w with ⟨l', hn, he⟩ | ⟨t, i, k, j, y, hn, he, hp, hD⟩
  · have : l = l' := by simpa [Exec.In, Exec.fp, Ev.fp, he] using hl
    subst this
    exact .inl ⟨hn, by simp [Exec.wv, he, Exec.acc?]⟩
  · rcases hp with ⟨h0, rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨h0, rfl, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
    · exact .inr (.inl (by simpa [Exec.In, Exec.fp, Ev.fp, he] using hl))
    · simp [Exec.Writes, Exec.acc?, he] at hw
    · simp [Exec.Writes, Exec.acc?, he] at hw
    · refine .inr (.inr (.inl ⟨t, h0, hn, by simpa [Exec.In, Exec.fp, Ev.fp, he] using hl, ?_⟩))
      simp only [Exec.wv, he, u0Of, Exec.acc?, Op.mapR]
      split_ifs with h
      · simp [Upd.eval]; omega
      · simp [Upd.eval]
    · simp [Exec.Writes, Exec.acc?, he, Op.writes] at hw
    · have h32 : (t.2 : Nat) = 32 := by omega
      exact .inr (.inr (.inr ⟨t, h32, hn, by simpa [Exec.In, Exec.fp, Ev.fp, he] using hl,
        by simp [Exec.wv, he, Upd.eval, BarState.arrive, h32, weight_32, Exec.acc?]⟩))
    · omega


theorem bar_at {t : Th} (h0 : (t.2 : Nat) ≠ 0) :
    ownAt runs t 3 0 1 = some (.acc ⟨[W (t.2 / 32)], .rmw .weak .rendezvousArrive none (u0Of t.2)⟩) ∧
    ownAt runs t 3 1 0 =
      some (.acc ⟨[W (t.2 / 32)], .read .weak (.wait (.reached ((launch.env d 0 t.2).peers))) (w0Of t.2)⟩) ∧
    ownAt runs t 3 2 0 = some (.acc ⟨[RL], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 64 (weight (launch.env d 0 t.2))) none (.bar ⟨[], 0, (0, none), 0⟩)⟩) ∧
    ownAt runs t 3 3 0 = some (.acc ⟨[RL], .read (.strong .acquire .cta) (.wait (.past 0)) (wOf t.2)⟩) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> rw [ownAt_bar hr h0] <;> rfl

theorem h_rv_wf (r : Sub runs) (hrd : (𝔻).Reads r) (hi : ¬(𝔻).IsInit r) :
    (𝔻).Returns (fun w l => (𝔻).rf w l r) ((𝔻).fp r) ((𝔻).rv r) := by
  rcases sub_pos hr r with ⟨l, -, he⟩ | ⟨t, i, k, j, y, hn, he, hp, hD⟩
  · exact absurd ⟨l, _, he⟩ hi
  have ht : (t.2 : Nat) < 33 := t.2.isLt
  rcases hp with ⟨h0, rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
    ⟨h0, rfl, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩
  · simp [Exec.Reads, Exec.acc?, he, Op.reads] at hrd
  · simp [Exec.Reads, Exec.acc?, he] at hrd
  · simp [Exec.Reads, Exec.acc?, he] at hrd
  · -- an arrival at its warp word: it reads the arrival before it there, or the word's initial value
    have hkr : rk runs r = 1 + 3 * 1000 + 0 * 100 + 1 * 40 + t.2 := by simp only [rk, hn, rkN]
    have hl : (𝔻).In r (W (t.2 / 32)) := by simp [Exec.In, Exec.fp, Ev.fp, he]
    have hrv : (𝔻).rv r = u0Of t.2 := by simp [Exec.rv, he, Op.rv?, Exec.acc?]
    by_cases hmid : 2 ≤ (t.2 : Nat) ∧ (t.2 : Nat) < 32
    · let t' : Th := (⟨0, by decide⟩, ⟨t.2 - 1, by omega⟩)
      have h0' : (t'.2 : Nat) ≠ 0 := by show (t.2 : Nat) - 1 ≠ 0; omega
      have hg : Real.Good runs (.own t' 3 0 1) := good_bar hr h0' (by decide) (.inr ⟨rfl, rfl⟩)
      let w₀ : Sub runs := ⟨⟨.own t' 3 0 1, hg⟩, Or.inr ⟨le_rfl, Or.inl rfl⟩⟩
      have hev : (𝔻).ev w₀ = .own t' (t', 3) 0 (.acc ⟨[W (t'.2 / 32)], .rmw .weak .rendezvousArrive none (u0Of t'.2)⟩) :=
        Real.On.ev_own rfl (bar_at hr h0').1
      have hq : (t'.2 : Nat) / 32 = (t.2 : Nat) / 32 := by show ((t.2 : Nat) - 1) / 32 = _; omega
      have hk0 : rk runs w₀ = 1 + 3 * 1000 + 0 * 100 + 1 * 40 + t'.2 := rfl
      have ht' : (t'.2 : Nat) = t.2 - 1 := rfl
      refine returns_h (w₀ := w₀) hrd hi hl (by simp [Exec.Writes, Exec.acc?, hev, Op.writes])
        (by simp [Exec.In, Exec.fp, Ev.fp, hev, hq]) (by omega) (fun w' hw' hl' hlt => ?_) ?_ ?_
      · rcases sub_writes hr hw' hl' with ⟨hn', -⟩ | h | ⟨t'', -, hn', hW, -⟩ | ⟨t'', -, -, hW, -⟩
        · simp [rk, hn', rkN]
        · simp [W, s4] at h
        · have hk' : rk runs w' = 1 + 3 * 1000 + 0 * 100 + 1 * 40 + t''.2 := by simp only [rk, hn', rkN]
          omega
        · simp [W, RL] at hW
      · have : (t'.2 : Nat) < 32 := by omega
        simp [Exec.wv, hev, u0Of, this, Upd.eval, Val.obj, Exec.acc?]
      · have : (t'.2 : Nat) < 32 := by omega
        rw [hrv]; simp [Exec.wv, hev, u0Of, this, hmid.2, Upd.eval, Exec.acc?]; omega
    · -- the first arrival at its word (thread 1's at warp 0's, thread 32's at warp 1's): the initial value
      have hfirst : (t.2 : Nat) = 1 ∨ (t.2 : Nat) = 32 := by omega
      let w₀ : Sub runs := ⟨⟨.init (W (t.2 / 32)), trivial⟩, trivial⟩
      have hwv : (𝔻).wv w₀ = .arrived 0 := rfl
      refine returns_h (w₀ := w₀) hrd hi hl trivial (List.mem_singleton_self _) (by simp only [hkr]; show 0 < _; omega) (fun w' hw' hl' hlt => ?_)
        (by rw [hwv]; rfl) ?_
      · rcases sub_writes hr hw' hl' with ⟨hn', -⟩ | h | ⟨t'', h0'', hn', hW, -⟩ | ⟨t'', -, -, hW, -⟩
        · simp [rk, hn', rkN]
        · simp [W, s4] at h
        · have hk' : rk runs w' = 1 + 3 * 1000 + 0 * 100 + 1 * 40 + t''.2 := by simp only [rk, hn', rkN]
          have ht'' : (t''.2 : Nat) < 33 := t''.2.isLt
          simp [W] at hW
          omega
        · simp [W, RL] at hW
      · rw [hrv, hwv]; rcases hfirst with h | h <;> simp [u0Of, h]
  · -- thread 32's wait at its warp word reads its own arrival
    have h32 : (t.2 : Nat) = 32 := by omega
    have hkr : rk runs r = 1 + 3 * 1000 + 1 * 100 + 0 * 40 + t.2 := by simp only [rk, hn, rkN]
    have hl : (𝔻).In r (W (t.2 / 32)) := by simp [Exec.In, Exec.fp, Ev.fp, he]
    have hg : Real.Good runs (.own t 3 0 1) := good_bar hr h0 (by decide) (.inr ⟨rfl, rfl⟩)
    let w₀ : Sub runs := ⟨⟨.own t 3 0 1, hg⟩, Or.inr ⟨le_rfl, Or.inl rfl⟩⟩
    have hev : (𝔻).ev w₀ = .own t (t, 3) 0 (.acc ⟨[W (t.2 / 32)], .rmw .weak .rendezvousArrive none (u0Of t.2)⟩) :=
      Real.On.ev_own rfl (bar_at hr h0).1
    have hk0 : rk runs w₀ = 1 + 3 * 1000 + 0 * 100 + 1 * 40 + t.2 := rfl
    refine returns_h (w₀ := w₀) hrd hi hl (by simp [Exec.Writes, Exec.acc?, hev, Op.writes])
      (by simp [Exec.In, Exec.fp, Ev.fp, hev]) (by omega) (fun w' hw' hl' hlt => ?_) ?_ ?_
    · rcases sub_writes hr hw' hl' with ⟨hn', -⟩ | h | ⟨t'', -, hn', hW, -⟩ | ⟨t'', -, -, hW, -⟩
      · simp [rk, hn', rkN]
      · simp [W, s4] at h
      · have hk' : rk runs w' = 1 + 3 * 1000 + 0 * 100 + 1 * 40 + t''.2 := by simp only [rk, hn', rkN]
        have ht'' : (t''.2 : Nat) < 33 := t''.2.isLt
        simp [W] at hW
        omega
      · simp [W, RL] at hW
    · simp [Exec.wv, hev, u0Of, h32, Upd.eval, Val.obj, Exec.acc?]
    · simp [Exec.rv, Exec.wv, he, hev, u0Of, w0Of, h32, Upd.eval, Op.rv?, Exec.acc?]
  · -- thread 32's arrival at the CTA's barrier word reads the word's initial value
    have h32 : (t.2 : Nat) = 32 := by omega
    have hkr : rk runs r = 1 + 3 * 1000 + 2 * 100 + 0 * 40 + t.2 := by simp only [rk, hn, rkN]
    have hl : (𝔻).In r RL := by simp [Exec.In, Exec.fp, Ev.fp, he]
    let w₀ : Sub runs := ⟨⟨.init RL, trivial⟩, trivial⟩
    have hwv : (𝔻).wv w₀ = .bar ⟨[], 0, (0, none), 0⟩ := rfl
    refine returns_h (w₀ := w₀) hrd hi hl trivial (List.mem_singleton_self _) (by simp only [hkr]; show 0 < _; omega) (fun w' hw' hl' hlt => ?_)
      (by rw [hwv]; rfl) ?_
    · rcases sub_writes hr hw' hl' with ⟨hn', -⟩ | h | ⟨t'', -, -, hW, -⟩ | ⟨t'', h32', hn', -, -⟩
      · simp [rk, hn', rkN]
      · simp [RL, s4] at h
      · simp [W, RL] at hW
      · have hk' : rk runs w' = 1 + 3 * 1000 + 2 * 100 + 0 * 40 + t''.2 := by simp only [rk, hn', rkN]
        omega
    · rw [hwv]; simp [Exec.rv, he, Op.rv?, Exec.acc?]
  · omega

/-- **The stall's execution performs the events done and is admitted** (`Exec.HangAt`'s `RestrictsTo` and `Admitted`):
`Real.performs`, and `Real.On.admitted` from the stall's rank's facts (`h_ne`, `h_po`), that no event done is a
`fence.sc`, that its one blocking read done answers (thread 32's warp wait, on its warp's one arrival) and its reads'
values (`h_rv_wf`). -/
theorem h_admitted : (Real.X (launch.prog d) runs).RestrictsTo (fun e => DN e.1) (𝔻) ∧ (𝔻).Admitted := by
  have hsub := sub_pos hr
  refine ⟨Real.performs _ _ fun e i b _ he => (Real.no_unit (units hr) e i b he).elim, Real.On.admitted (fun x hi => ?_)
    (fun x hi => ?_) (fun l => ⟨⟨⟨.init l, trivial⟩, trivial⟩, rfl⟩) (h_ne hr) (h_po hr)
    (fun _ _ h => (Real.UnitOrder.none (Real.On.no_unit (units hr)) h).elim) (fun x ⟨t, r, k, s, h⟩ => ?_)
    (fun r a ha hb => ?_) (h_rv_wf hr)⟩
  · obtain ⟨l, hl⟩ := Real.On.isInit hi
    show rkN x.1.1 = 0
    rw [hl]; rfl
  · rcases hsub x with ⟨l', -, he⟩ | ⟨t, i, k, j, y, hn, -, -, -⟩
    · exact absurd ⟨l', _, he⟩ hi
    · show 0 < rkN x.1.1
      simp only [hn, rkN]; omega
  · rcases hsub x with ⟨l, -, h'⟩ | ⟨t', i, k', j, y, -, h', hp, -⟩ <;> rw [h'] at h <;> cases h
    rcases hp with ⟨-, -, -, ⟨-, h⟩ | ⟨-, h⟩⟩ | ⟨-, -, ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩ | ⟨-, -, h⟩⟩ <;>
      cases h
  · rcases hsub r with ⟨l, -, he⟩ | ⟨t, i, k, j, y, -, he, hp, hD⟩
    · simp [he, Exec.acc?] at ha
    rcases hp with ⟨h0, rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨h0, rfl, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ <;>
      simp [he, Exec.acc?] at ha <;> subst ha <;> simp [Op.blocks] at hb
    · have h32 : (t.2 : Nat) = 32 := by omega
      simp [h32, peers_32, w0Of, Op.answers, Cond.eval]
    · omega

/-- What waits for what here: a blocking event, for its thread's later events. -/
theorem g_waits_for {a e : Real.Node runs} (h : (Real.X (launch.prog d) runs).Enables a e) :
    (Real.X (launch.prog d) runs).blocks a = true ∧ (Real.X (launch.prog d) runs).po a e := by
  have hu : ∀ e i b, (Real.X (launch.prog d) runs).ev e ≠ .unit i b := Real.no_unit (units hr)
  rcases h with ⟨hw, hpo, -⟩ | h | ⟨ha, -⟩
  · rcases hw with hb | ⟨x, hx⟩
    · exact ⟨hb, hpo⟩
    · exact absurd hx.edge (Decided.not_access hu x)
  · rw [Decided.unitOf_none hu] at h; cases h
  · exact absurd ha.edge (Decided.not_access hu a)

/-- A barrier wait of a thread but 0 is where its thread waits once its earlier events are done. -/
theorem g_waitsAt {t : Th} {k : Nat} (h0 : (t.2 : Nat) ≠ 0) (hk : k = 1 ∨ k = 3)
    (hg : Real.Good runs (.own t 3 k 0)) (hD : ¬DN (.own t 3 k 0)) (hpre : ∀ k' j', k' < k → DN (.own t 3 k' j')) :
    (Real.X (launch.prog d) runs).WaitsAt (fun e => DN e.1) ⟨.own t 3 k 0, hg⟩ := by
  refine ⟨hD, ?_, fun a hpo => ?_⟩
  · rcases hk with rfl | rfl
    · simp [Exec.blocks, Real.ev_own hg (bar_at hr h0).2.1, Op.blocks, Exec.acc?]
    · simp [Exec.blocks, Real.ev_own hg (bar_at hr h0).2.2.2, Op.blocks, Exec.acc?]
  · obtain ⟨t', r, r', k1, k2, x, y, ha, hb, hor⟩ := hpo
    obtain ⟨rfl, rfl, rfl, -⟩ := Event.own.inj hb
    rcases node_pos hr a with ⟨la, -, hea⟩ | ⟨ta, ia, ka, ja, xa, hna, hea, hpa⟩
    · rw [hea] at ha; cases ha
    rw [hea] at ha
    obtain ⟨rfl, rfl, rfl, -⟩ := Event.own.inj ha
    have hor' : ia < 3 ∨ (ia = 3 ∧ ka < k) := by simpa [Real.X, Real.On, Real.G0] using hor
    have hia : ia = 3 := by
      rcases hpa with hpa | hpa
      · exact hpa.elim (fun h => absurd h.1 h0) (fun h => h.2.1)
      · exact absurd hpa.2.1 (by omega)
    show DN a.1
    rw [hna, hia]
    exact hpre ka ja (by omega)

/-- **The stall hangs**: with the events done `DN` (the initial values, thread 0's events, every other thread's meeting
and arrival at its warp word, and thread 32's wait there and arrival at the CTA's barrier word), warp 0's lanes 1–31
wait at their warp word and thread 32 at the barrier word. The execution of the events done performs them and is
admitted (`h_admitted`), and each wait fails on its word's last arrival done (`Real.waits_fail`): warp 0's word counts
31 arrivals of its 32 participants, the barrier word holds thread 32's weight, 32 of the count 64, in phase 0. -/
theorem hang : (Real.X (launch.prog d) runs).HangAt (fun e => DN e.1) := by
  have hu : ∀ e i b, (Real.X (launch.prog d) runs).ev e ≠ .unit i b := Real.no_unit (units hr)
  have hsw := @sub_writes d runs hr
  have h1 : ((⟨1, by decide⟩ : Fin launch.nthreads) : Nat) ≠ 0 := by decide
  have noGrant (e : Real.Node runs) : (Real.X (launch.prog d) runs).grant? e = none := by
    rcases node_pos hr e with ⟨l, -, he⟩ | ⟨t, i, k, j, x, -, he, hp⟩
    · simp [Exec.grant?,he]
    unfold Pos Post at hp
    cases_type* Or And Exists
    all_goals subst_vars; simp [Exec.grant?,he]
  refine ⟨fun e ⟨l, v, h⟩ => ?_, fun a e he hw => ?_, fun u e _ h => ?_, fun e ht hd => ?_,
    ⟨⟨.own (⟨0, by decide⟩, ⟨1, by decide⟩) 3 1 0, good_bar hr h1 (by decide) (.inl rfl)⟩, ⟨_, _, 1, _, rfl⟩,
      by simp [DN]⟩, (fun _ e _ h => by simp [noGrant e] at h), 𝔻, (h_admitted hr).1, (h_admitted hr).2, fun b hb => ?_⟩
  · -- the initial values are done
    rcases node_pos hr e with ⟨l', hn, -⟩ | ⟨t, i, k, j, x, -, he, -⟩
    · show DN e.1; rw [hn]; trivial
    · rw [he] at h; cases h
  · -- what a done event waits for is done: only thread 32's wait at its warp word holds a done event
    obtain ⟨hb, t, r, r', k, k', x, y, ha, he', hor⟩ := g_waits_for hr hw
    rcases node_pos hr a with ⟨la, -, hea⟩ | ⟨ta, ia, ka, ja, xa, hna, hea, hpa⟩
    · rw [hea] at ha; cases ha
    rcases node_pos hr e with ⟨le, -, hee⟩ | ⟨te, ie, ke, je, xe, hne, hee, hpe⟩
    · rw [hee] at he'; cases he'
    rw [hea] at ha; rw [hee] at he'
    obtain ⟨rfl, rfl, rfl, -⟩ := Event.own.inj ha
    obtain ⟨rfl, rfl, rfl, -⟩ := Event.own.inj he'
    have hor' : ia < ie ∨ (ia = ie ∧ ka < ke) := by simpa [Real.X, Real.On, Real.G0] using hor
    have he2 : DN e.1 := he
    rw [hne] at he2
    show DN a.1
    rw [hna]
    rcases hpa with hpa | ⟨-, -, -, -, hx⟩
    swap
    · rcases hx with rfl | ⟨fp, v, rfl⟩ | ⟨fp, n, rfl⟩ <;> simp [Exec.blocks, hea, Op.blocks, Exec.acc?] at hb
    rcases hpa with ⟨h0, rfl, rfl, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ |
      ⟨h0, rfl, ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩⟩ <;>
      simp [Exec.blocks, hea, Op.blocks, Exec.acc?] at hb
    all_goals
      simp only [DN] at he2 ⊢
      omega
  · rw [Decided.unitOf_none hu] at h; cases h
  · -- every event not done lies at or after a wait of its thread
    rcases node_pos hr e with ⟨l, -, he⟩ | ⟨t, i, k, j, x, hn, he, hp⟩
    · obtain ⟨t, r, k, x, h⟩ := ht; rw [he] at h; cases h
    have hd' : ¬DN (.own t i k j) := by rw [← hn]; exact hd
    simp only [DN] at hd'
    have h0 : (t.2 : Nat) ≠ 0 := fun h => hd' (.inl h)
    have ht33 : (t.2 : Nat) < 33 := t.2.isLt
    obtain ⟨n, hgood⟩ := e
    simp only at hn
    subst hn
    -- where `e` lies: at its barrier record, at a wait or after it, or after that record
    have hpos : (i = 3 ∧ j = 0 ∧ 1 ≤ k ∧ k ≤ 3 ∧ ¬((t.2 : Nat) = 32 ∧ k ≤ 2)) ∨ 3 < i := by
      rcases hp with hp | ⟨-, hi5, -⟩
      · have hi : i = 3 := hp.elim (fun h => absurd h.1 h0) (fun h => h.2.1)
        subst hi
        have hk : k ≤ 3 := hp.bounds.2.1
        have hk0 : k ≠ 0 := by omega
        have hj : j = 0 := by
          rcases hp with ⟨-, -, rfl, -⟩ | ⟨-, -, ⟨rfl, -⟩ | ⟨rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩⟩ <;>
            first | rfl | exact absurd rfl hk0
        exact .inl ⟨rfl, hj, by omega, hk, by omega⟩
      · exact .inr (by omega)
    by_cases h32 : (t.2 : Nat) = 32
    · -- thread 32 waits at the barrier word
      refine ⟨⟨.own t 3 3 0, good_bar hr h0 (by decide) (.inl rfl)⟩, g_waitsAt hr h0 (.inr rfl) _
        (by simp [DN]; omega) (fun k' j' hk' => by simp only [DN]; omega), ?_⟩
      rcases hpos with ⟨rfl, rfl, -, hk, hk3⟩ | hi
      · obtain rfl : k = 3 := by omega
        exact .inl rfl
      · exact .inr ⟨t, (t, 3), (t, i), 3, k, _, x, rfl, he, .inl ⟨rfl, hi⟩⟩
    · -- another thread at its warp word
      refine ⟨⟨.own t 3 1 0, good_bar hr h0 (by decide) (.inl rfl)⟩, g_waitsAt hr h0 (.inl rfl) _
        (by simp [DN]; omega) (fun k' j' hk' => by simp only [DN]; omega), ?_⟩
      rcases hpos with ⟨rfl, rfl, hk1, -, -⟩ | hi
      · rcases (by omega : k = 1 ∨ 1 < k) with rfl | hk1
        · exact .inl rfl
        · exact .inr ⟨t, (t, 3), (t, 3), 1, k, _, x, rfl, he, .inr ⟨rfl, hk1⟩⟩
      · exact .inr ⟨t, (t, 3), (t, i), 1, k, _, x, rfl, he, .inl ⟨rfl, hi⟩⟩
  · -- each waiting event's condition fails on what its own word's coherence-last write wrote
    simp only [Exec.Blocked, noGrant b, Option.elim]
    obtain ⟨hbD, hbb, hpre⟩ := hb
    rcases node_pos hr b with ⟨l, -, he⟩ | ⟨t, i, k, j, y, hn, he, hp⟩
    · simp [Exec.blocks, Exec.acc?, he] at hbb
    have hd' : ¬DN (.own t i k j) := by rw [← hn]; exact hbD
    simp only [DN] at hd'
    have h0 : (t.2 : Nat) ≠ 0 := fun h => hd' (.inl h)
    have ht : (t.2 : Nat) < 33 := t.2.isLt
    rcases hp with hp | ⟨-, -, -, -, hx⟩
    swap
    · rcases hx with rfl | ⟨fp, v, rfl⟩ | ⟨fp, n, rfl⟩ <;> simp [Exec.blocks, he, Op.blocks, Exec.acc?] at hbb
    rcases hp with ⟨h0', -⟩ | ⟨-, rfl, hp⟩
    · exact absurd h0' h0
    have h32' : ¬((t.2 : Nat) = 32 ∧ k ≤ 2) := by omega
    rcases hp with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;>
      simp [Exec.blocks, he, Op.blocks, Exec.acc?] at hbb
    · -- a lane of warp 0 at its warp word. The value the wait fails on is read from its own word `W 0`
      -- (`G.In b (W 0)`): the coherence-last write of `W 0`, thread 31's arrival, the 31st (so this holds with
      -- `Exec.HangAt`'s sources restricted to the bytes `b` reads)
      have hlo : (t.2 : Nat) < 32 := by have := h32' ; omega
      have hq : (t.2 : Nat) / 32 = 0 := by omega
      have h31 : ((⟨31, by decide⟩ : Fin launch.nthreads) : Nat) ≠ 0 := by decide
      let t31 : Th := (⟨0, by decide⟩, ⟨31, by decide⟩)
      have hg : Real.Good runs (.own t31 3 0 1) := good_bar hr h31 (by decide) (.inr ⟨rfl, rfl⟩)
      let w₀ : Sub runs := ⟨⟨.own t31 3 0 1, hg⟩, Or.inr ⟨le_rfl, Or.inl rfl⟩⟩
      have hev : (𝔻).ev w₀ = .own t31 (t31, 3) 0 (.acc ⟨[W 0], .rmw .weak .rendezvousArrive none (.arrived 30)⟩) := by
        rw [show (𝔻).ev w₀ = _ from Real.On.ev_own rfl (bar_at hr h31).1]
        simp [t31, u0Of]
      have hk0' : rkN w₀.1.1 = 1 + 3 * 1000 + 0 * 100 + 1 * 40 + 31 := rfl
      have hwv : (𝔻).wv w₀ = .arrived 31 := by simp [Exec.wv, hev, Upd.eval, Exec.acc?]
      have hw : (𝔻).Writes w₀ := by simp [Exec.Writes, Exec.acc?, hev, Op.writes]
      have hwl : (𝔻).In w₀ (W 0) := by simp [Exec.In, Exec.fp, Ev.fp, hev]
      have hbl : (Real.X (launch.prog d) runs).In b (W 0) := by simp [Exec.In, Exec.fp, Ev.fp, he, hq]
      refine Real.waits_fail hbl hw hwl (fun w' hw' hl' hlt => ?_) (by rw [hwv]; rfl) ?_
      · change rkN w₀.1.1 < rkN w'.1.1 at hlt
        rcases hsw hw' hl' with ⟨hn', -⟩ | h | ⟨t'', -, hn', hW, -⟩ | ⟨t'', -, -, hW, -⟩
        · simp [hn', rkN] at hlt
        · simp [W, s4] at h
        · have hk' : rkN w'.1.1 = 1 + 3 * 1000 + 0 * 100 + 1 * 40 + t''.2 := by simp only [hn', rkN]
          simp [W] at hW
          omega
        · simp [W, RL] at hW
      · rw [hwv]
        simp [Exec.acc?, he, Op.withVal, Op.answers, Cond.eval, peers_lo d hlo]
    · -- thread 32 at the barrier word (another thread's wait there follows its own warp wait, not done). The value
      -- the wait fails on is read from its own word `RL` (`G.In b RL`): the coherence-last write of `RL`, thread
      -- 32's arrival, the word's only one
      have h32 : (t.2 : Nat) = 32 := by
        by_contra h32
        have hg1 : Real.Good runs (.own t 3 1 0) := good_bar hr h0 (by decide) (.inl rfl)
        have := hpre ⟨.own t 3 1 0, hg1⟩ ⟨t, (t, 3), (t, 3), 1, 3, _, _, rfl, he, .inr ⟨rfl, by decide⟩⟩
        simp only [DN] at this
        omega
      have hg : Real.Good runs (.own t 3 2 0) := good_bar hr h0 (by decide) (.inl rfl)
      let w₀ : Sub runs := ⟨⟨.own t 3 2 0, hg⟩, Or.inr ⟨le_rfl, Or.inr ⟨h32, by decide⟩⟩⟩
      have hev : (𝔻).ev w₀ = .own t (t, 3) 2 (.acc ⟨[RL], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 64 (weight (launch.env d 0 t.2))) none (.bar ⟨[], 0, (0, none), 0⟩)⟩) :=
        Real.On.ev_own rfl (bar_at hr h0).2.2.1
      have hk0' : rkN w₀.1.1 = 1 + 3 * 1000 + 2 * 100 + 0 * 40 + t.2 := rfl
      have hwv : (𝔻).wv w₀ = .bar ⟨[], 32, (0, none), 0⟩ := by simp [Exec.wv, hev, Upd.eval, BarState.arrive, h32, weight_32, Exec.acc?]
      have hw : (𝔻).Writes w₀ := by simp [Exec.Writes, Exec.acc?, hev, Op.writes]
      have hwl : (𝔻).In w₀ RL := by simp [Exec.In, Exec.fp, Ev.fp, hev]
      have hbl : (Real.X (launch.prog d) runs).In b RL := by simp [Exec.In, Exec.fp, Ev.fp, he]
      refine Real.waits_fail hbl hw hwl (fun w' hw' hl' hlt => ?_) (by rw [hwv]; rfl) ?_
      · change rkN w₀.1.1 < rkN w'.1.1 at hlt
        rcases hsw hw' hl' with ⟨hn', -⟩ | h | ⟨t'', -, -, hW, -⟩ | ⟨t'', h32'', hn', -, -⟩
        · simp [hn', rkN] at hlt
        · simp [RL, s4] at h
        · simp [W, RL] at hW
        · have hk' : rkN w'.1.1 = 1 + 3 * 1000 + 2 * 100 + 0 * 40 + t''.2 := by simp only [hn', rkN]
          omega
      · rw [hwv]
        simp [Exec.acc?, he, Op.withVal, Op.answers, Cond.eval]


/-- **The warp instances**, read off the runs: warp 0's lanes 1–31 meet at its word (lane 0, thread 0, skips it),
thread 32 alone at warp 1's. -/
theorem met : (launch.prog d).Met runs := by
  intro t i k j l x ins h q o
  have hm := ownAt_mem h
  rw [hr t] at hm
  have ht : (t.2 : Nat) < 33 := t.2.isLt
  rcases pos_recs hm with (⟨-, -, -, ⟨-, hx⟩ | ⟨-, hx⟩⟩ |
    ⟨h0, -, ⟨-, -, hx⟩ | ⟨-, -, hx⟩ | ⟨-, -, hx⟩ | ⟨-, -, hx⟩ | ⟨-, -, hx⟩⟩) |
    ⟨-, -, -, -, hx | ⟨fp, v, hx⟩ | ⟨fp, n, hx⟩⟩ <;> cases hx
  constructor
  · intro hq
    by_cases hlo : (t.2 : Nat) < 32
    · simp only [insOf, hlo, ↓reduceIte, ins0] at hq
      split_ifs at hq with hq0
      obtain rfl := (Option.some.inj hq)
      have hqlt : q.val < 33 := by omega
      have h0' : ((⟨q.val, hqlt⟩ : Fin launch.nthreads) : Nat) ≠ 0 := hq0
      refine ⟨(⟨0, by decide⟩, ⟨q.val, hqlt⟩), 3, 0, 0, insOf q.val, ?_, Fin.ext (by show q.val % 32 = q.val; omega)⟩
      rw [ownAt_bar hr h0']
      have hq32 : q.val / 32 = (t.2 : Nat) / 32 := by omega
      show some (Ev.meet ((launch.env d 0 q.val).meet 0) { site := 5, arg := 0 } (insOf q.val)) = _
      rw [wl_env, hq32]
    · have h32 : (t.2 : Nat) = 32 := by omega
      simp only [insOf, hlo, ↓reduceIte, ins1] at hq
      split_ifs at hq with hq0
      obtain rfl := (Option.some.inj hq)
      refine ⟨t, 3, 0, 0, insOf t.2, ?_, Fin.ext (by show (t.2 : Nat) % 32 = q.val; omega)⟩
      rw [ownAt_bar hr h0]
      rfl
  · rintro ⟨t', i', k', j', y, h', hl⟩
    have hm' := ownAt_mem h'
    rw [hr t'] at hm'
    have ht' : (t'.2 : Nat) < 33 := t'.2.isLt
    have hq : (t'.2 : Nat) % 32 = q.val := congrArg Fin.val hl
    rcases pos_recs hm' with (⟨-, -, -, ⟨-, hx'⟩ | ⟨-, hx'⟩⟩ |
      ⟨h0', -, ⟨-, -, hx'⟩ | ⟨-, -, hx'⟩ | ⟨-, -, hx'⟩ | ⟨-, -, hx'⟩ | ⟨-, -, hx'⟩⟩) |
      ⟨-, -, -, -, hx' | ⟨fp', v', hx'⟩ | ⟨fp', n', hx'⟩⟩ <;> try cases hx'
    obtain ⟨hW, rfl, -⟩ := Ev.meet.inj hx'
    simp only [W, Loc.meet.injEq, true_and, and_true] at hW
    by_cases hlo : (t.2 : Nat) < 32
    · have hq0 : q.val ≠ 0 := by omega
      simp [insOf, hlo, ins0, hq0]
    · have hq0 : q.val = 0 := by omega
      simp [insOf, hlo, ins1, hq0]

end Stall

/-- **The twin whose thread 0 skips the barrier hangs** (`Prog.Hangs`): complete runs of every thread (`recs`), meeting
as `Prog.Met` reads off them, have an execution (`Real.X`) that hangs (`Exec.HangAt`): with the events `DN` done (none after a wait),
warp 0's lanes 1–31 wait at their warp word and thread 32 at the CTA's barrier word, and each wait's condition fails on
what its own word's coherence-last write in the admitted execution of the events done wrote (warp 0's word 31 arrivals
of 32, the barrier word 32 of 64 in phase 0). `G.Admitted` is not claimed: no execution of these runs is admitted,
since `Exec.WaitsSatisfied` asks every blocking read of it to answer, and no value warp 0's word or the barrier word can hold
answers their waits. -/
theorem skip_hang {d : KDecoded} (hd : decodeKernelText textSkip = .ok d) : launch.Admits d ∧ (launch.prog d).Hangs :=
  have hc : (launch.prog d).Complete (fun th : Th => recs d th.2) := Prog.complete_of fun th => runs_complete hd th
  have hn := (KDecoded.is_of decodedSkip hd).noCancel (ℓ := launch) (by simp [bodySkip])
  ⟨admits (KDecoded.is_of decodedSkip hd)
     (KDecoded.dirs_of (by native_decide : (decodeKernelText textSkip).toOption.map (·.dirs) = some []) hd),
    hc.hangs (met (fun _ => rfl)) (Prog.scheduled_of hn hc.valid)
    (hc.not_cancels hn) (Real.executes (fun t r h => StepOut.Closed.of_nil (units (fun _ => rfl) t r h))) (hang (fun _ => rfl))⟩

#print axioms skip_hang

end Skip

/-! ## The toy on a two-dimensional block: bad -/

namespace TwoD

/-- One CTA of 32 × 2 threads, its argument 4096, the address of `A0`'s word: a launch the contract admits that
`BarHandoff`'s statements leave out (theirs, `BarHandoff.launch`, is a one-dimensional block). Thread `t` of the CTA
has `%tid = (t % 32, t / 32, 0)`. -/
def L2D : KLaunch := { grid := (1, 1, 1), block := (32, 2, 1), dyn := 0, args := [4096], allocs := [A0] }

abbrev T2D : Type := Fin L2D.nctas × Fin L2D.nthreads

theorem cta (th : T2D) : (th.1 : Nat) = 0 := by
  have h := th.1.isLt; have h1 : L2D.nctas = 1 := rfl; omega

/-- **The contract admits it** (`admits`' argument, for this launch). -/
theorem admits {d : KDecoded} {c : List (Guard Reg × Instr Reg)} (hD : d.Is c [.tid .x] params)
    (hdirs : d.dirs = []) : L2D.Admits d := by
  refine ⟨by simp [L2D], by simp [L2D], by simp [L2D, hD.params, params], fun q n h => ?_, by simp [L2D, A0],
    fun k k' A A' hk hk' hne => ?_, fun A hA c' t' n h1 h2 => ?_, by simp [L2D], by simp [L2D], KLaunch.single rfl hD.peers (by rw [hdirs]; decide)⟩
  · simp only [hD.params, params, L2D, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton,
      Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    norm_num
  · rcases k with _ | k <;> rcases k' with _ | k' <;> simp_all [L2D]
  · simp only [L2D, List.mem_singleton] at hA
    subst hA
    simp only [A0] at h1 h2
    rw [hD.locateIn_eq (.inl rfl) (by rfl), if_neg (by simp only [sharedGeneric]; omega)]

/-- A record no barrier step makes. -/
def NoBar (env : Env Reg Loc) (r : StepOut Loc) : Prop :=
  ¬((∃ m c i u0 w0 u w, r = barRec env m c i u0 w0 u w) ∨ ∃ i, r = badRec env 0 5 i)

/-- **An annotated run at or past the barrier's line that made no barrier step** holds the records before it. -/
theorem stop_pre {env : Env Reg Loc} {t : Nat} {s : TState Reg} {rs : List (StepOut Loc)} (hA : A env t s rs)
    (h6 : 5 ≤ s.pc) (hq : ∀ r ∈ rs, NoBar env r) : rs = pre t := by
  obtain ⟨hle, hA⟩ := hA
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle h6
  interval_cases k <;> simp only [ann] at hA
  · rcases hA with ⟨-, -, ⟨-, h⟩ | ⟨-, i, -, rfl⟩⟩
    · exact h
    · exact ((hq (badRec env 0 5 i) (by simp)) (.inr ⟨i, rfl⟩)).elim
  all_goals
    obtain ⟨i, u0, w0, u, w, hb⟩ : ∃ i u0 w0 u w, barRec env 0 5 i u0 w0 u w ∈ rs := by
      casesm* _ ∧ _, _ ∨ _, ∃ _, _ <;> subst_vars <;>
        exact ⟨_, _, _, _, _, List.mem_append_right _ (List.mem_cons_self ..)⟩
    exact ((hq _ hb) (.inl ⟨0, 5, i, u0, w0, u, w, rfl⟩)).elim

/-- The runs stopped at the barrier: each thread's records before it, at its `%tid.x`. -/
def recs (th : T2D) : List (StepOut Loc) := pre (th.2 % 32)

/-- Their records are data. -/
theorem data_pre (t : Nat) : ∀ r ∈ pre t, r.Data 0 := by
  unfold pre; split_ifs <;> simp [e, stS, StepOut.Data, Ev.Data, s4]

/-- Their one event: a `%tid.x = 0` thread's store of `s`. -/
theorem pos_pre {t i k j : Nat} {x : Ev Loc} (h : (i, k, j, x) ∈ positions (pre t)) :
    t = 0 ∧ i = 4 ∧ k = 0 ∧ j = 0 ∧ x = .acc ⟨s4, .write .weak 1⟩ := by
  unfold pre at h
  split_ifs at h with h0
  · rw [show positions [e, e, e, e, stS] = [(4, 0, 0, .acc ⟨s4, .write .weak 1⟩)] from rfl] at h
    simp only [List.mem_singleton, Prod.mk.injEq] at h
    exact ⟨h0, h⟩
  · rw [show positions [e, e, e] = ([] : List (Nat × Nat × Nat × Ev Loc)) from rfl] at h
    simp at h

/-- Threads 0 and 32. -/
def th0 : T2D := (⟨0, by decide⟩, ⟨0, by decide⟩)
def th32 : T2D := (⟨0, by decide⟩, ⟨32, by decide⟩)

section

variable {d : KDecoded} (hd : decodeKernelText BarHandoff.text = .ok d)
include hd

/-- **Every thread runs to the barrier**: from its start to the barrier's line, its records `recs` (`BarHandoff.annot`,
`BarHandoff.progress` before the barrier, `stop_pre`). -/
theorem to_bar (th : T2D) : ∃ s, Run (L2D.env d th.1 th.2) (L2D.env d th.1 th.2).start (recs th) s := by
  have hD := KDecoded.is_of BarHandoff.decoded hd
  have hk := KLaunch.kenv L2D d th.1 th.2
  let vals := sregOf (L2D.clusters) L2D.block L2D.gridid th.1 (L2D.env d th.1 th.2)
  have hv : vals (.tid .x) = th.2 % 32 := rfl
  have hs : (L2D.env d th.1 th.2).bytes (.sp .shared) 4 4 ((L2D.env d th.1 th.2).window + 1024) = some s4 := by
    rw [cta th]; exact bytes_s decoded_s hd L2D th.2
  have ht : vals (.tid .x) < 2 ^ 32 := by rw [hv]; omega
  have hins : Offers.all (fun _ => some ({ site := 5, arg := 0 } : Offer)) (·.site == 5) = true ∧
      Offers.all (fun _ => some ({ site := 5, arg := 0 } : Offer)) (·.arg == 0) = true := by decide
  obtain ⟨rs, s, g, hstop, hA, hq⟩ := (BarHandoff.annot hk hD hs ht).exists_until (NoBar (L2D.env d th.1 th.2))
    (fun s _ => 5 ≤ s.pc) fun s rs hA _ hx h6 => by
      obtain ⟨r, s', hv', -, -, hbar⟩ := BarHandoff.progress hk hD hs ht (fun _ => .num 0) _ hins (.num 0) (.num 0)
        (.num 0) (.num 0) hA hx (fun h => absurd h (by omega)) (fun h => absurd h (by omega))
      exact ⟨r, s', hv', fun hb => absurd (hbar hb) (by omega)⟩
  have h6 : 5 ≤ s.pc := by
    rcases hstop with hx | h
    · have hlen : (L2D.env d th.1 th.2).code.length = 14 := by rw [hk.code_is hD]; simp [body]
      have := List.getElem?_eq_none_iff.1 hx
      omega
    · exact h
  rw [stop_pre hA h6 hq] at g
  change Run _ _ (pre (vals (.tid .x))) s at g
  rw [hv] at g
  exact ⟨s, g⟩

/-- **On a two-dimensional block the toy races**, for the code `BarHandoff.text` decodes to: on one CTA of 32 × 2
threads, which the contract admits, threads 0 and 32 both have `%tid.x = 0`. Every thread's run stopped at the barrier
(threads 0 and 32 each with its store of 1 to `s`) meets no instance, and the runs have an admitted execution
(`Finish.realizable`, at the round order) in which the two stores, weak 4-byte writes in one round, race at `s`'s first
byte (`Finish.race`; S:7116–7119). So `BarHandoff.no_fault`'s conclusion fails on this block. -/
theorem twoD_bad :
    L2D.Admits d ∧ ∃ runs : T2D → List (StepOut Loc),
      (∀ th, ∃ s, Run ((L2D.prog d).env th) ((L2D.prog d).env th).start (runs th) s) ∧ (L2D.prog d).Met runs ∧
      ∃ (E : Type) (G : Exec (ids T2D Nat Nat Loc) E), (L2D.prog d).Executes runs G ∧ G.Admitted ∧ G.Race := by
  have hD := KDecoded.is_of BarHandoff.decoded hd
  have hph : ∀ th : T2D, Phased (L2D.env d th.1 th.2) th.1 ((fun _ _ _ => 0 : Nat → Nat → Nat → Nat) th.1 (th.2 / 32))
      ((fun _ => 0 : Nat → Nat) th.1) (recs th) := fun th => by
    simpa using Finish.ph_data (env := L2D.env d th.1 th.2) (c := th.1) (site := fun _ => 0) (rs := []) .nil
      (tl := recs th) fun r hr => by rw [cta th]; exact data_pre _ r hr
  have hcan : Finish.Canon L2D d (fun _ _ _ => 0) recs := fun th m c i u0 w0 u w hm => by
    have h1 := (data_pre _ _ hm).isBar
    rw [Phased.launch_bar] at h1; cases h1
  have hev : ∀ {t : T2D} {i k j : Nat} {x : Ev Loc} (hg : Real.Good recs (.own t i k j)), ownAt recs t i k j = some x →
      (Real.X (L2D.prog d) recs (Finish.rank recs)).ev ⟨.own t i k j, hg⟩ = .own t (t, i) k x ∧
      (t.2 : Nat) % 32 = 0 ∧ i = 4 ∧ k = 0 ∧ j = 0 ∧ x = .acc ⟨s4, .write .weak 1⟩ :=
    fun hg hx => ⟨Real.ev_own hg hx, pos_pre (ownAt_mem hx)⟩
  have hweak : ∀ e, (∀ l ∈ (Real.X (L2D.prog d) recs (Finish.rank recs)).fp e, ∃ p, l.ByteAt p) →
      (Real.X (L2D.prog d) recs (Finish.rank recs)).strong e = false := by
    rintro ⟨n, hg⟩ -
    cases n with
    | init l => simp [Exec.strong, Exec.scope?, Real.X, Real.On, Real.G0, Real.ev, Exec.acc?]
    | unit _ _ _ => exact absurd hg (Real.not_unit (Finish.units (M := fun _ => 0) hph hcan))
    | own t i k j =>
      obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hg
      obtain ⟨he, -, -, -, -, rfl⟩ := hev hg hx
      simp [Exec.strong, Exec.scope?, he, Op.scope?, Exec.acc?]
  have ha : ownAt recs th0 4 0 0 = some (.acc ⟨s4, .write .weak 1⟩) := rfl
  have hb : ownAt recs th32 4 0 0 = some (.acc ⟨s4, .write .weak 1⟩) := rfl
  have hga : Real.Good recs (.own th0 4 0 0) := by simp [Real.Good, ha]
  have hgb : Real.Good recs (.own th32 4 0 0) := by simp [Real.Good, hb]
  have hea := (hev hga ha).1
  have heb := (hev hgb hb).1
  have hrace : (Real.X (L2D.prog d) recs (Finish.rank recs)).Race :=
    Finish.race (M := fun _ => 0) hph hcan hweak hea heb (by simp [Ev.Data, s4, th0]) (by simp [Ev.Data, s4, th32])
      (by decide) (.inr (by simp only [recs, Phased.rnd_nil fun r hr => (data_pre _ r hr).isBar])) (l := .byte "s" (some (0, none)) 0)
      (by simp [Exec.In, Exec.fp, hea, Ev.fp, s4]) (by simp [Exec.In, Exec.fp, heb, Ev.fp, s4])
      (.inr (by simp [Exec.Writes, Exec.acc?, hea, Op.writes]))
      (.inr (by simp [Exec.Writes, Exec.acc?, heb, Op.writes]))
      (.inl (by simp [Exec.Writes, Exec.acc?, hea, Op.writes]))
  refine (fun ⟨hmet, hex, hadm⟩ => ⟨admits hD
    (KDecoded.dirs_of (by native_decide : (decodeKernelText BarHandoff.text).toOption.map (·.dirs) = some []) hd),
    recs, fun th => to_bar hd th, hmet, _, _, hex, hadm, hrace⟩)
    (Finish.realizable (M := fun _ => 0) hph hcan fun r hrd hri _ => ?_)
  -- no thread reads
  obtain ⟨n, hg⟩ := r
  cases n with
  | init l => exact absurd ⟨l, _, rfl⟩ hri
  | unit _ _ _ => exact absurd hg (Real.not_unit (Finish.units (M := fun _ => 0) hph hcan))
  | own t i k j =>
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hg
    obtain ⟨he, -, -, -, -, rfl⟩ := hev hg hx
    simp [Exec.Reads, Exec.acc?, he, Op.reads] at hrd

end

end TwoD

#print axioms TwoD.twoD_bad

end Lachesis.BarHandoffTwins
