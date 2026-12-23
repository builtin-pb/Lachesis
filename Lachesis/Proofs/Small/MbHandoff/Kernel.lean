import Proofs.Kit.Finish
import Proofs.Kit.Shape
import Proofs.Kit.Warp.Later

/-!
# An mbarrier hand-off, proved from the text for every one-dimensional block of one CTA

The kernel (`text`, `mbar-handoff.ptx` with `%tid.x` read through `mov`, as PTX reads a special register,
S:46520–46521; `ptxas` builds it for `sm_90`, `sm_90a`, `sm_100a` and `sm_103a`): thread 0 initializes a shared mbarrier
`flag` of count 1; every thread meets at `bar.sync 0`; thread 0 stores 1 to a shared word `slot` and arrives on `flag`
with `.release`; every other thread waits for `flag`'s first phase in a `try_wait.parity.acquire` retry loop (one step,
`Instr.waitLoop`) and loads `slot`. Its decode (`decoded`, one `native_decide`) and each thread's runs (`annot`) are the
kernel's own; the orders are `LemSync.mb_handoff`'s (the phase hand-off) and `Exec.BarWord.publish`'s (the barrier
orders the initialization before every wait), with the warps' words counted (`Exec.Counted`) and the CTA barrier's word
an `Exec.BarWord` (`Proofs/Kit/Round.lean`).

**The facts** proved here, for the code `decodeKernelText` gives the text and every launch of a one-dimensional block of
one CTA, 1 to 1,024 threads (`launch`, `KLaunch.line 1 B`), that the contract admits (`KLaunch.Admits`):
* `defined`: nothing is stuck (`¬Prog.Undefined`): under `Met` the barrier's meeting never fails, and every other line,
  the wait loop's one step included, steps for any value its reads return;
* `output`: in every admitted execution of complete runs, every reader (a thread whose `%tid.x` is not 0) loads 1 from
  `slot`, thread 0's store: the reader's wait of parity 0 acquires and returned, thread 0's arrive after its store
  releases and is the one arrival `flag`'s count asks, and the barrier orders the init before every reader's attempt
  (`publish`, `init_cause`). The kernel stores nothing to global memory, so this is what its readers load; a launch of
  one thread has no reader, and there `output` says nothing;
* `no_fault`: no admitted execution of runs stopped anywhere is faulty (`fault_free`, `Exec.Faulty`'s arms as
  `BarHandoff.no_fault`'s, with the mbarrier's own: every read of `flag` reads an object's state, the init's or the
  arrive's, so each wait is defined, and the arrive reads the fresh state, in phase 0, `flag_obj`, `arrive_rv`).

`ends` (no run past 27 steps, and no execution of complete runs hangs) is `Ends.lean`'s; realizability
(complete runs with `Met` and an admitted execution exist, `Realizable.of_safe`) is `Theorem.lean`'s `claim`'s.

The twin whose arrive is `.relaxed` (`Twin.lean`) is bad: complete runs of its code race in an admitted
execution (`relaxed_bad`); `body`, `arr` and `ann` here take the arrive's `.sem`, so that one annotation serves both
texts.

**Launches left out.** A block whose `ntid.y` or `ntid.z` exceeds 1 has several threads with `%tid.x = 0`, each
initializing `flag`, storing `slot` and arriving, so it races. Not proved here: the checker, an unproved witness search,
judges a stand-in bad (`litmus/mbarrier/mb-handoff-2d-block-races-bad.litmus`: the text with `%tid.x` taken mod 32 on a
block of 64 threads, threads 0, 1 and 32 listed). A grid of more than one CTA, each CTA running the hand-off on its own
`flag` and `slot`, is left out too.
-/

namespace Lachesis.MbHandoff

open Lachesis Lachesis.Front Lachesis.Exec

set_option linter.unusedSectionVars false

/-- The kernel's text. -/
def text : String := ".version 9.0
.target sm_90
.address_size 64

.visible .entry mbar_handoff()
{
    .reg .pred %reader, %ready;
    .reg .b64 %token;
    .reg .b32 %id, %value;
    .shared .align 8 .b64 flag;
    .shared .align 4 .u32 slot;

    mov.u32 %id, %tid.x;
    setp.ne.u32 %reader, %id, 0;
    @!%reader mbarrier.init.shared::cta.b64 [flag], 1;
    bar.sync 0;
    @%reader bra READ;
    st.shared.u32 [slot], 1;
    mbarrier.arrive.release.cta.shared::cta.b64 %token, [flag];
    ret;

READ:
    mbarrier.try_wait.parity.acquire.cta.shared::cta.b64 %ready, [flag], 0;
    @!%ready bra READ;
    ld.shared.u32 %value, [slot];
    ret;
}
"

/-- The code (`%tid.x` in register 0): line 3 thread 0's `mbarrier.init`, line 4 the `bar.sync`,
lines 6 and 7 thread 0's store and arrive (of `.sem` `sem`: `text`'s `.release`, its twin's `.relaxed`), line 9 the
readers' wait loop, line 10 their load. -/
def body (sem : Wr) : List (Guard Reg × Instr Reg) :=
  [(none, .alu .mov 1 [.reg 0]), (none, .alu (.setp .ne 32 false) 2 [.reg 1, .imm 0]),
   (some (2, false), .mbInit (.shared 1024) (.imm 1)),
   (none, .bar (.imm 0) (.imm 0) .sync), (some (2, true), .bra 8), (none, .st .weak (.sp .shared) 4 (.shared 1032) [.imm 1]),
   (none, .arrive (.strong (.relaxed, sem) .cta) (.sp .shared) 3 (.shared 1024) (.imm 1) (.imm 0)), (none, .exit),
   (none, .waitLoop .acquire .cta 4 (.shared 1024) .parity (.imm 0) [] 4 false none),
   (none, .ld .weak (.sp .shared) 4 [5] (.shared 1032)), (none, .exit), (none, .exit)]

/-- The mbarrier's and the word's bytes in CTA 0. -/
def f8 : List Loc := (List.range 8).map (.byte "flag" (some (0, none)))
def s4 : List Loc := (List.range 4).map (.byte "slot" (some (0, none)))

theorem decoded : checkText text (body .release) [.tid .x] [] = true := by native_decide
/-- The decode names no `.extern .shared` array. -/
theorem decoded_ext : (decodeKernelText text).toOption.map (·.ext) = some none := by native_decide
theorem decoded_s : (decodeKernelText text).toOption.map (fun d =>
    ((d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .shared) 8 1024).isSome,
      (List.range 8).mapM fun j => d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .shared) 1 (1024 + j),
      (d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .shared) 4 1032).isSome,
      (List.range 4).mapM fun j => d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .shared) 1 (1032 + j))) =
    some (true, some f8, true, some s4) := by
  native_decide

/-! ## A thread -/

/-- The mbarrier's count. -/
def c1 : MbCount := ⟨1, by decide⟩

/-- The records: a register-only line's, thread 0's `mbarrier.init`, thread 0's store and arrive, a reader's wait loop
(its relaxed first attempt, then its acquiring wait) and load, the exit; the `bar.sync`'s at line 4 are
`barRec env 0 3` and, its meeting failed, `badRec env 0 3` (`Phased`). -/
def e : StepOut Loc := ⟨[], []⟩
def ini : StepOut Loc := ⟨[[.acc ⟨f8, .fresh c1⟩]], []⟩
def stS : StepOut Loc := ⟨[[.acc ⟨s4, .write .weak 1⟩]], []⟩
def arr (sem : Wr) (v : Val) : StepOut Loc := ⟨[[.acc ⟨f8, .rmw (.strong (.relaxed, sem) .cta) (.mb 1 0) (some .ret) v⟩]], []⟩
def wt (v w : Val) : StepOut Loc :=
  ⟨[[.acc ⟨f8, .read (.strong .relaxed .cta) (.test (.parity false)) v⟩],
    [.acc ⟨f8, .read (.strong .acquire .cta) (.wait (.parity false)) w⟩]], []⟩
def ldS (v : Val) : StepOut Loc := ⟨[[.acc ⟨s4, .read .weak .ret v⟩]], []⟩
def ex : StepOut Loc := ⟨[[.exit]], []⟩

/-- The records before the barrier: thread 0's with its `mbarrier.init`. -/
def pre (t : Nat) : List (StepOut Loc) := if t = 0 then [e, e, ini] else [e, e, e]

/-- **The code's annotation**, line by line, for the thread whose `%tid.x` is `t`: the records so far and the registers
later lines read. At the barrier's line the thread is before its meeting or after a meeting whose checks failed, where it
stays. Line 13 is the exited state. -/
def ann (sem : Wr) (env : Env Reg Loc) (t : Nat) : Nat → TState Reg → List (StepOut Loc) → Prop
  | 0, s, rs => s.fault = false ∧ s.meets = 0 ∧ rs = [] ∧ s.regs 0 = some t
  | 1, s, rs => s.fault = false ∧ s.meets = 0 ∧ rs = [e] ∧ s.regs 1 = some t
  | 2, s, rs => s.fault = false ∧ s.meets = 0 ∧ rs = [e, e] ∧
      s.regs 2 = some (if t = 0 then 0 else 1)
  | 3, s, rs => s.meets = 0 ∧ s.regs 2 = some (if t = 0 then 0 else 1) ∧
      ((s.fault = false ∧ rs = pre t) ∨ (s.fault = true ∧ ∃ i, (i.all (·.site == 3) && i.all (·.arg == 0)) = false ∧ rs = pre t ++ [badRec env 0 3 i]))
  | 4, s, rs => s.fault = false ∧ s.regs 2 = some (if t = 0 then 0 else 1) ∧
      ∃ i u0 w0 u w, rs = pre t ++ [barRec env 0 3 i u0 w0 u w]
  | 5, s, rs => s.fault = false ∧ t = 0 ∧ ∃ i u0 w0 u w, rs = pre t ++ [barRec env 0 3 i u0 w0 u w, e]
  | 6, s, rs => s.fault = false ∧ t = 0 ∧ ∃ i u0 w0 u w, rs = pre t ++ [barRec env 0 3 i u0 w0 u w, e, stS]
  | 7, s, rs => s.fault = false ∧ t = 0 ∧ ∃ i u0 w0 u w v, rs = pre t ++ [barRec env 0 3 i u0 w0 u w, e, stS, arr sem v]
  | 8, s, rs => s.fault = false ∧ t ≠ 0 ∧ ∃ i u0 w0 u w, rs = pre t ++ [barRec env 0 3 i u0 w0 u w, e]
  | 9, s, rs => s.fault = false ∧ t ≠ 0 ∧ ∃ i u0 w0 u w v w', rs = pre t ++ [barRec env 0 3 i u0 w0 u w, e, wt v w']
  | 10, s, rs => s.fault = false ∧ t ≠ 0 ∧ ∃ i u0 w0 u w v w' x,
      rs = pre t ++ [barRec env 0 3 i u0 w0 u w, e, wt v w', ldS x]
  | 12, s, rs => s.fault = false ∧
      ((t = 0 ∧ ∃ i u0 w0 u w v, rs = pre t ++ [barRec env 0 3 i u0 w0 u w, e, stS, arr sem v, ex]) ∨
       (t ≠ 0 ∧ ∃ i u0 w0 u w v w' x, rs = pre t ++ [barRec env 0 3 i u0 w0 u w, e, wt v w', ldS x, ex]))
  | _, _, _ => False

/-- The annotation at the state's line, no line past the exited one. -/
def A (sem : Wr) (env : Env Reg Loc) (t : Nat) (s : TState Reg) (rs : List (StepOut Loc)) : Prop :=
  s.pc ≤ 12 ∧ ann sem env t s.pc s rs

/-- Twice the lines left, less one after a failed meeting. -/
def μ (s : TState Reg) : Nat := 2 * (12 - s.pc) + (if s.fault then 0 else 1)

/-- The guard: unsigned `setp.ne` of two numbers below `2^32` is zero exactly where they are equal. -/
theorem flag {a b : Nat} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    AluOp.apply (.setp .ne 32 false) [a, b] = if a = b then 0 else 1 := by
  simp only [AluOp.apply, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb, Cmp.on, Cmp.test]
  by_cases h : a = b
  · subst h; simp
  · simp [h]

/-- The shared words' bytes, in a thread environment of CTA 0 of any launch, of a text whose decode places them as
`text`'s and names no `.extern .shared` array. -/
theorem bytes_sh_of {tx : String} (hs : (decodeKernelText tx).toOption.map (fun d =>
    ((d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .shared) 8 1024).isSome,
      (List.range 8).mapM fun j => d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .shared) 1 (1024 + j),
      (d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .shared) 4 1032).isSome,
      (List.range 4).mapM fun j => d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .shared) 1 (1032 + j))) =
    some (true, some f8, true, some s4)) (he : (decodeKernelText tx).toOption.map (·.ext) = some none) {d : KDecoded}
    (hd : decodeKernelText tx = .ok d) (ℓ : KLaunch) (t : Nat) :
    (ℓ.env d 0 t).bytes (.sp .shared) 8 8 ((ℓ.env d 0 t).window + 1024) = some f8 ∧
    (ℓ.env d 0 t).bytes (.sp .shared) 4 4 ((ℓ.env d 0 t).window + 1032) = some s4 := by
  have h := hs
  rw [hd] at h he
  simp only [Except.toOption, Option.map_some, Option.some.injEq, Prod.mk.injEq] at h he
  have ht : ∀ (K : Clusters) al n, d.V.locateIn K 0 t (.sp .shared) al n = d.V.locateIn ⟨(1, 1, 1), (1, 1, 1)⟩ 0 0 (.sp .shared) al n := fun K al n => by
    simp only [Vars.locateIn, Clusters.rank_zero, Vars.locate_shared_tid d.V 0 t 0]
  constructor
  · simp only [Env.bytes, KLaunch.env, Front.threadEnv, KLaunch.locate, KDecoded.vars_none he, Clusters.rank_zero, Nat.zero_mul, Nat.zero_add, ht, h.1, h.2.1, guard,
      ite_true, pure_bind]
  · simp only [Env.bytes, KLaunch.env, Front.threadEnv, KLaunch.locate, KDecoded.vars_none he, Clusters.rank_zero, Nat.zero_mul, Nat.zero_add, ht, h.2.2.1, h.2.2.2, guard,
      ite_true, pure_bind]

/-- The shared words' bytes, in a thread environment of CTA 0. -/
theorem bytes_sh {d : KDecoded} (hd : decodeKernelText text = .ok d) (ℓ : KLaunch) (t : Nat) :
    (ℓ.env d 0 t).bytes (.sp .shared) 8 8 ((ℓ.env d 0 t).window + 1024) = some f8 ∧
    (ℓ.env d 0 t).bytes (.sp .shared) 4 4 ((ℓ.env d 0 t).window + 1032) = some s4 :=
  bytes_sh_of decoded_s decoded_ext hd ℓ t

section Thread

variable {env : Env Reg Loc} {d : KDecoded} {vals : PTX.SReg → Nat} {sem : Wr} (hk : KEnv env d vals)
  (hD : d.Is (body sem) [.tid .x] []) (hf8 : env.bytes (.sp .shared) 8 8 (env.window + 1024) = some f8)
  (hs4 : env.bytes (.sp .shared) 4 4 (env.window + 1032) = some s4)
include hk hD hf8 hs4

set_option maxHeartbeats 1000000 in
/-- **The annotation holds of every run**, each step lowering the measure. -/
theorem annot (ht : vals (.tid .x) < 2 ^ 32) : Annot env (A sem env (vals (.tid .x))) μ := by
  have hcode := hk.code_is hD
  refine ⟨⟨by simp [Env.start, hk.entry], by simp [Env.start, hk.entry, ann, hk.initial_is hD]⟩, ?_⟩
  rintro s rs r s' ⟨hle, hA⟩ hv
  have hf := Valid.fault hv
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle
  by_cases h3 : k = 3
  · subst h3
    simp only [ann] at hA
    obtain ⟨hm, hr1, hA⟩ := hA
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
    have hid : s.barId env (.imm 0) = some 0 := by simp [TState.barId, TState.num, TState.val]
    simp [Guard.eval, Instr.step, hid, Env.barCount, TState.num, TState.val, meetStep, Instr.mask, full, MeetOk, ArgOk, hb] at hp
    obtain ⟨i, u0, w0, u, w, hp⟩ := hp
    split_ifs at hp with hok
    · simp only [Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      refine ⟨⟨by simp [TState.adv, hpc], ?_⟩, by simp [μ, TState.adv, hpc, hf]⟩
      simp only [ann, TState.adv, hpc, hf, hr1, true_and]
      exact ⟨i, u0, w0, u, w, by simp [barRec, syncEvs, barEvs, meetEv, hm, hpc]⟩
    · simp only [Prod.mk.injEq] at hp
      obtain ⟨rfl, rfl⟩ := hp
      refine ⟨⟨by simp [hpc], ?_⟩, by simp [μ, hpc, hf]⟩
      simp only [ann, hpc, hm, hr1, true_and]
      exact .inr ⟨i, by simpa [hpc] using hok, by simp [badRec, meetEv, hm, hpc]⟩
  interval_cases k
  all_goals try (simp [ann] at hA; done)
  all_goals kstep hcode hpc hv [A, ann, μ, TState.adv, TState.set, TState.num, TState.val, e, ini, stS, arr, wt, ldS,
    ex, pre, body, hf, flag ht, c1, mbCount, iter, Exits, runBody]

/-- **Progress**: at every annotated state not exited a step is valid, its loads reading what `f` picks: at the
barrier's line, where no meeting failed, the meeting of an instance `ins` offering line 4 everywhere (`MeetOk`). -/
theorem progress (ht : vals (.tid .x) < 2 ^ 32) (f : List Loc → Val) (ins : Offers) (hins : (ins.all (·.site == 3) = true ∧ ins.all (·.arg == 0) = true))
    (u0 w0 u w : Val) {s : TState Reg} {rs : List (StepOut Loc)} (hA : A sem env (vals (.tid .x)) s rs) (hx : ¬Exited env s)
    (h3 : s.pc = 3 → s.fault = false) : ∃ r s', Valid env s r s' ∧ ReadsBy f r := by
  have hcode := hk.code_is hD
  obtain ⟨hle, hA⟩ := hA
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle h3
  by_cases hk3 : k = 3
  · subst hk3
    have hf := h3 rfl
    simp only [ann] at hA
    obtain ⟨hm, -, -⟩ := hA
    have hb : full.testBit env.lane.val = true := by
      simp only [full, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]; exact env.lane.isLt
    refine ⟨barRec env 0 3 ins u0 w0 u w, { s with meets := s.meets + 1 }.adv, ?_, by simp [ReadsBy, barRec]⟩
    unfold Valid
    simp only [hcode, hpc, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.getElem?_cons_succ,
      List.getElem?_cons_zero, body]
    refine ⟨((ins, u0, w0), u, w), ?_⟩
    simp [step, hf, Guard.eval, TState.num, TState.val, Instr.step, meetStep,
      Instr.mask, full, MeetOk, ArgOk, hb, hins, hpc, barRec, syncEvs, barEvs, meetEv, hm, TState.barId, Env.barCount]
  · interval_cases k
    all_goals try (simp [ann] at hA; done)
    all_goals kprog hcode hpc (ReadsBy f) [A, ann, Exited, body, pre, flag ht, c1, mbCount, iter, Exits, runBody, TState.set]

end Thread

/-! ## The records and events of a thread -/

/-- **A thread's record at each position**: a register-only line's (0, 1, 2, 5, and 3 off thread 0), thread 0's
`mbarrier.init` (3), the `bar.sync`'s (4), thread 0's store (6) and arrive (7), a reader's wait loop (6) and load (7),
the exit (8). -/
def RecAt (sem : Wr) (env : Env Reg Loc) (t : Nat) : Nat → StepOut Loc → Prop
  | 0, r | 1, r | 4, r => r = e
  | 2, r => r = if t = 0 then ini else e
  | 3, r => ∃ ins u0 w0 u w, r = barRec env 0 3 ins u0 w0 u w
  | 5, r => (t = 0 ∧ r = stS) ∨ (t ≠ 0 ∧ ∃ v w, r = wt v w)
  | 6, r => (t = 0 ∧ ∃ v, r = arr sem v) ∨ (t ≠ 0 ∧ ∃ v, r = ldS v)
  | 7, r => r = ex
  | _, _ => False

/-- A failed meeting's record, at the barrier's position. -/
def BadAt (env : Env Reg Loc) (i : Nat) (r : StepOut Loc) : Prop := i = 3 ∧ ∃ ins, r = badRec env 0 3 ins

/-- **An annotated thread's records**, by position (`RecShape`'s premise). -/
theorem recAt_of {sem : Wr} {env : Env Reg Loc} {t : Nat} {s : TState Reg} {rs : List (StepOut Loc)} (hA : A sem env t s rs)
    {i : Nat} {r : StepOut Loc} (hr : rs[i]? = some r) : RecAt sem env t i r ∨ (i + 1 = rs.length ∧ BadAt env i r) := by
  have hlen := (List.getElem?_eq_some_iff.1 hr).1
  obtain ⟨hle, hA⟩ := hA
  obtain ⟨c, hpc⟩ : ∃ c, s.pc = c := ⟨_, rfl⟩
  rw [hpc] at hA hle
  have hpre : pre t = [e, e, if t = 0 then ini else e] := by unfold pre; split <;> rfl
  interval_cases c <;> simp only [ann, hpre] at hA
  all_goals try casesm* _ ∨ _, _ ∧ _, ∃ _, _
  all_goals subst_vars
  all_goals simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil] at hlen hr ⊢
  all_goals interval_cases i <;> simp only [List.getElem?_cons_zero, List.getElem?_cons_succ, Option.some.injEq] at hr
  all_goals subst hr
  all_goals first
    | exact .inl ⟨_, _, _, _, _, rfl⟩
    | exact .inr ⟨rfl, rfl, _, rfl⟩
    | simp_all [RecAt, BadAt]

/-- A thread's records start no unit. -/
theorem recAt_unit {sem : Wr} {env : Env Reg Loc} {t i : Nat} {r : StepOut Loc} (h : RecAt sem env t i r) : r.unit = [] := by
  match i, h with
  | 0, h | 1, h | 4, h | 7, h | 2, h => subst h; (try split) <;> rfl
  | 3, ⟨_, _, _, _, _, h⟩ => subst h; rfl
  | 5, h => rcases h with ⟨-, rfl⟩ | ⟨-, _, _, rfl⟩ <;> rfl
  | 6, h => rcases h with ⟨-, _, rfl⟩ | ⟨-, _, rfl⟩ <;> rfl

/-- **What a thread's event is**, by its position: thread 0's `mbarrier.init`; the barrier's meeting, its warp arrival
and wait, its arrival at the barrier's word and its wait for a phase (record 4); thread 0's store and arrive; a reader's
first attempt and wait, and its load; the exit. -/
def Shape (env : Env Reg Loc) (t : Nat) (i k j : Nat) (x : Ev Loc) : Prop :=
  (t = 0 ∧ i = 2 ∧ k = 0 ∧ j = 0 ∧ x = .acc ⟨f8, .fresh c1⟩) ∨
  (i = 3 ∧ k = 0 ∧ j = 0 ∧ ∃ ins, x = .meet (env.meet 0) { site := 3, arg := 0 } ins) ∨
  (i = 3 ∧ k = 0 ∧ j = 1 ∧ ∃ u0, x = .acc ⟨[env.meet 0], .rmw .weak .rendezvousArrive none u0⟩) ∨
  (i = 3 ∧ k = 1 ∧ j = 0 ∧ ∃ w0, x = .acc ⟨[env.meet 0], .read .weak (.wait (.reached (env.peers))) w0⟩) ∨
  (i = 3 ∧ k = 2 ∧ j = 0 ∧ ∃ u, x = .acc ⟨[env.bar 0], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 env.ctaSize (weight env)) none u⟩) ∨
  (i = 3 ∧ k = 3 ∧ j = 0 ∧ ∃ q w, x = .acc ⟨[env.bar 0], .read (.strong .acquire .cta) (.wait (.past q)) w⟩) ∨
  (t = 0 ∧ i = 5 ∧ k = 0 ∧ j = 0 ∧ x = .acc ⟨s4, .write .weak 1⟩) ∨
  (t = 0 ∧ i = 6 ∧ k = 0 ∧ j = 0 ∧ ∃ v, x = .acc ⟨f8, .rmw (.strong (.relaxed, .release) .cta) (.mb 1 0) (some .ret) v⟩) ∨
  (t ≠ 0 ∧ i = 5 ∧ k = 0 ∧ j = 0 ∧ ∃ v, x = .acc ⟨f8, .read (.strong .relaxed .cta) (.test (.parity false)) v⟩) ∨
  (t ≠ 0 ∧ i = 5 ∧ k = 1 ∧ j = 0 ∧ ∃ w, x = .acc ⟨f8, .read (.strong .acquire .cta) (.wait (.parity false)) w⟩) ∨
  (t ≠ 0 ∧ i = 6 ∧ k = 0 ∧ j = 0 ∧ ∃ v, x = .acc ⟨s4, .read .weak .ret v⟩) ∨
  x = .exit

/-- The events of a thread's records, by their positions (`RecAt`, `BadAt`). -/
theorem shape_of {env : Env Reg Loc} {t i : Nat} {r : StepOut Loc} (h : RecAt .release env t i r ∨ BadAt env i r)
    {k j : Nat} {x : Ev Loc} (hx : (r.own[k]?).bind (·[j]?) = some x) : Shape env t i k j x := by
  rcases h with h | ⟨rfl, ins, rfl⟩
  · match i, h with
    | 0, h | 1, h | 4, h => subst h; simp [e] at hx
    | 2, h => subst h; by_cases h0 : t = 0 <;> simp [h0, ini, e] at hx; obtain ⟨rfl, rfl, rfl⟩ := hx; simp [Shape, h0]
    | 3, ⟨ins, u0, w0, u, w, h⟩ =>
      subst h
      rcases k with _ | _ | _ | _ | k <;> rcases j with _ | _ | j <;> simp [barRec] at hx <;> subst hx <;> simp [Shape]
    | 5, h =>
      rcases h with ⟨h0, rfl⟩ | ⟨h0, v, w, rfl⟩ <;> simp only [stS, wt, StepOut.own_one, StepOut.own_two] at hx
      · obtain ⟨rfl, rfl, rfl⟩ := hx; simp [Shape, h0]
      · rcases hx with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ <;> simp [Shape, h0]
    | 6, h =>
      rcases h with ⟨h0, v, rfl⟩ | ⟨h0, v, rfl⟩ <;> simp only [arr, ldS, StepOut.own_one] at hx <;>
        obtain ⟨rfl, rfl, rfl⟩ := hx <;> simp [Shape, h0]
    | 7, h => subst h; simp only [ex, StepOut.own_one] at hx; obtain ⟨rfl, rfl, rfl⟩ := hx; simp [Shape]
  · simp only [badRec, StepOut.own_one] at hx; obtain ⟨rfl, rfl, rfl⟩ := hx; simp [Shape]

/-- An access's index in its stage: 1 for the barrier's warp arrival, else 0. -/
theorem shape_acc_j {env : Env Reg Loc} {t : Nat} {i k j : Nat} {a : Access Loc Empty .thread}
    (h : Shape env t i k j (.acc a)) : j = if i = 3 ∧ k = 0 then 1 else 0 := by
  simp only [Shape] at h
  rcases h with ⟨-, rfl, rfl, rfl, -⟩ | ⟨-, -, -, ins, h⟩ | ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩ |
    ⟨rfl, rfl, rfl, -⟩ | ⟨rfl, rfl, rfl, -⟩ | ⟨-, rfl, rfl, rfl, -⟩ | ⟨-, rfl, rfl, rfl, -⟩ |
    ⟨-, rfl, rfl, rfl, -⟩ | ⟨-, rfl, rfl, rfl, -⟩ | ⟨-, rfl, rfl, rfl, -⟩ | h
  all_goals first | cases h | simp

/-! ## The launch -/

/-- The launches: a one-dimensional block of one CTA, `B` threads (`KLaunch.line`), no argument. -/
abbrev launch (B : Nat) (allocs : List Alloc) : KLaunch := KLaunch.line 1 B 0 [] allocs

/-- A launch's thread. -/
abbrev Th (B : Nat) (allocs : List Alloc) := Fin (launch B allocs).nctas × Fin (launch B allocs).nthreads

/-- Barrier 0's word. -/
abbrev R : Loc := .bar 0 0

/-- A thread's warp instance word. -/
abbrev W {B : Nat} {allocs : List Alloc} (th : Th B allocs) : Loc := .meet 0 (th.2 / 32) 0

/-- A thread's arrival at a word: an update of it alone that returns nothing (`Step.syncEvs`, `Step.barEvs`). -/
def Arrival {B : Nat} {allocs : List Alloc} {E : Type} (X : Exec (ids (Th B allocs) Nat Nat Loc) E) (l : Loc)
    (t : Th B allocs) (a : E) : Prop :=
  ∃ i k s up u, X.ev a = .own t (t, i) k (.acc ⟨[l], .rmw s up none u⟩)

section Launch

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {B : Nat} {allocs : List Alloc}
include hd

omit hd in
/-- **Every thread's annotation**, at its `%tid.x`, for a decode of `body sem` placing the shared words as `text`'s. -/
theorem th_annot_of {sem : Wr} (hD : d.Is (body sem) [.tid .x] [])
    (hsh : ∀ t, ((launch B allocs).env d 0 t).bytes (.sp .shared) 8 8 (((launch B allocs).env d 0 t).window + 1024) =
      some f8 ∧ ((launch B allocs).env d 0 t).bytes (.sp .shared) 4 4 (((launch B allocs).env d 0 t).window + 1032) =
      some s4) (hB : B ≤ 1024) (th : Th B allocs) :
    Annot ((launch B allocs).env d th.1 th.2) (A sem ((launch B allocs).env d th.1 th.2) th.2) μ := by
  have h0 : (th.1 : Nat) = 0 := by have := th.1.isLt; simp [KLaunch.nctas, KLaunch.line] at this; omega
  refine KLaunch.line_th (Q := fun env _ t => env.bytes (.sp .shared) 8 8 (env.window + 1024) = some f8 →
    env.bytes (.sp .shared) 4 4 (env.window + 1032) = some s4 → Annot env (A sem env t) μ)
    (fun _ _ hk _ ht hf hs => annot hk hD hf hs ht) (by norm_num) hB th ?_ ?_
  · rw [h0]; exact (hsh _).1
  · rw [h0]; exact (hsh _).2

/-- **Every thread's annotation**, at its `%tid.x`. -/
theorem th_annot (hB : B ≤ 1024) (th : Th B allocs) :
    Annot ((launch B allocs).env d th.1 th.2) (A .release ((launch B allocs).env d th.1 th.2) th.2) μ :=
  th_annot_of (KDecoded.is_of decoded hd) (fun _ => bytes_sh hd _ _) hB th

/-- **Every thread's progress**, at its `%tid.x` (`progress`). -/
theorem th_progress (hB : B ≤ 1024) (th : Th B allocs) (f : List Loc → Val) (ins : Offers)
    (hins : (ins.all (·.site == 3) = true ∧ ins.all (·.arg == 0) = true)) (u0 w0 u w : Val) {s : TState Reg} {rs : List (StepOut Loc)}
    (hAs : A .release ((launch B allocs).env d th.1 th.2) th.2 s rs)
    (hx : ¬Exited ((launch B allocs).env d th.1 th.2) s)
    (h3 : s.pc = 3 → s.fault = false) :
    ∃ r s', Valid ((launch B allocs).env d th.1 th.2) s r s' ∧ ReadsBy f r := by
  have h0 : (th.1 : Nat) = 0 := by have := th.1.isLt; simp [KLaunch.nctas, KLaunch.line] at this; omega
  refine KLaunch.line_th (Q := fun env _ t => env.bytes (.sp .shared) 8 8 (env.window + 1024) = some f8 →
    env.bytes (.sp .shared) 4 4 (env.window + 1032) = some s4 → ∀ s rs, A .release env t s rs → ¬Exited env s →
      (s.pc = 3 → s.fault = false) → ∃ r s', Valid env s r s' ∧ ReadsBy f r)
    (fun _ _ hk _ ht hf hs _ _ hA hx h3 =>
      progress hk (KDecoded.is_of decoded hd) hf hs ht f ins hins u0 w0 u w hA hx h3)
    (by norm_num) hB th ?_ ?_ s rs hAs hx h3
  · rw [h0]; exact (bytes_sh hd _ _).1
  · rw [h0]; exact (bytes_sh hd _ _).2

omit hd in
/-- Every thread's code has 13 lines: its exited state is line 13, for a decode of `body sem`. -/
theorem th_exited_of {sem : Wr} (hD : d.Is (body sem) [.tid .x] []) (hB : B ≤ 1024) (th : Th B allocs)
    {s : TState Reg} (hs : s.pc ≤ 12) (hx : Exited ((launch B allocs).env d th.1 th.2) s) : s.pc = 12 := by
  have hlen := KLaunch.line_th (Q := fun env _ _ => env.code.length = 12)
    (fun _ _ hk _ _ => by rw [hk.code_is hD]; simp [body]) (by norm_num) hB th
  have := List.getElem?_eq_none_iff.1 hx
  simp only [hlen] at this
  omega

/-- Every thread's code has 13 lines: its exited state is line 13. -/
theorem th_exited (hB : B ≤ 1024) (th : Th B allocs) {s : TState Reg} (hs : s.pc ≤ 12)
    (hx : Exited ((launch B allocs).env d th.1 th.2) s) : s.pc = 12 :=
  th_exited_of (KDecoded.is_of decoded hd) hB th hs hx

omit hd in
/-- A launch thread's words: its warp's instance word, barrier 0's word, and the threads its CTA's barrier counts, its
`B` threads in whole warps. -/
theorem env_words (th : Th B allocs) : ((launch B allocs).env d th.1 th.2).meet 0 = W th ∧
    ((launch B allocs).env d th.1 th.2).bar 0 = R ∧ ((launch B allocs).env d th.1 th.2).ctaSize = 32 * ((B + 31) / 32) := by
  have : (th.1 : Nat) = 0 := by have := th.1.isLt; simp [KLaunch.nctas, KLaunch.line] at this; omega
  simp [W, KLaunch.env, Front.threadEnv, KLaunch.nthreads, KLaunch.line, this]

section Exec

variable (hB : B ≤ 1024) {runs : Th B allocs → List (StepOut Loc)}
  (hrun : ∀ th, ∃ s, Run (((launch B allocs).prog d).env th) (((launch B allocs).prog d).env th).start (runs th) s)
  {E : Type} {X : Exec (ids (Th B allocs) Nat Nat Loc) E}
include hB hrun

/-- **Every thread's records by position** (`recAt_of`). -/
theorem rec_shape : RecShape (fun t i r => RecAt .release ((launch B allocs).env d t.1 t.2) t.2 i r)
    (fun t i r => BadAt ((launch B allocs).env d t.1 t.2) i r) runs := fun t i r hr => by
  obtain ⟨s, g⟩ := hrun t
  exact recAt_of ((th_annot hd hB t).run g).1 hr

/-- No record starts a unit. -/
theorem th_units : ∀ (t : Th B allocs) (i : Nat) (r : StepOut Loc), (runs t)[i]? = some r → r.unit = [] :=
  (rec_shape hd hB hrun).units (fun _ _ _ h => recAt_unit h) fun _ _ _ ⟨_, _, h⟩ => h ▸ rfl

/-- **What each event of the runs is**, by its position (`shape_of`). -/
theorem ev_shape : EvShape (fun (t : Th B allocs) i k j x => Shape ((launch B allocs).env d t.1 t.2) t.2 i k j x) runs where
  shape t i k j x h := by
    rw [ownAt, Option.bind_eq_some_iff] at h
    obtain ⟨r, hr, hev⟩ := h
    exact shape_of (((rec_shape hd hB hrun) t i r hr).imp_right And.right) hev
  index h h' := (shape_acc_j h).trans (shape_acc_j h').symm

section UpTo

variable (hx : ((launch B allocs).prog d).ExecutesUpTo runs X)
include hx

/-- **The barrier's record** stands at position 3 of a thread with an event past its meeting. -/
theorem bar_at {e : E} {t : Th B allocs} {i k : Nat} {y : Ev Loc} (he : X.ev e = .own t (t, i) k y)
    (hi : 3 < i ∨ (i = 3 ∧ 0 < k)) :
    ∃ ins u0 w0 u w, (runs t)[3]? = some (barRec ((launch B allocs).env d t.1 t.2) 0 3 ins u0 w0 u w) := by
  rcases hi with hi | ⟨rfl, hk⟩
  · obtain ⟨r, hr, ins, u0, w0, u, w, rfl⟩ := (rec_shape hd hB hrun).before_ev hx he hi
    exact ⟨ins, u0, w0, u, w, hr⟩
  · obtain ⟨i, j, r, h, hr, hev⟩ := hx.own_at he
    obtain ⟨-, rfl⟩ := Prod.mk.inj h
    rcases rec_shape hd hB hrun t 3 r hr with ⟨ins, u0, w0, u, w, rfl⟩ | ⟨-, -, ins, rfl⟩
    · exact ⟨ins, u0, w0, u, w, hr⟩
    · simp only [badRec, StepOut.own_one] at hev; omega

/-- A thread's arrival at a word: its warp's instance word at the barrier's first stage, the barrier's word at its
third. -/
theorem arrival_pos {e : E} {t : Th B allocs} {i k : Nat} {l : Loc} {s : Strength (Rd × Wr)} {up : Upd} {u : Val}
    (he : X.ev e = .own t (t, i) k (.acc ⟨[l], .rmw s up none u⟩)) : (l = W t ∧ i = 3 ∧ k = 0) ∨ (l = R ∧ i = 3 ∧ k = 2) := by
  obtain ⟨i', j, h', hsh⟩ := (ev_shape hd hB hrun).own hx he
  obtain ⟨-, rfl⟩ := Prod.mk.inj h'
  obtain ⟨hw1, hw2, hw3⟩ := env_words (d := d) t
  simp only [Shape, hw1, hw2, hw3] at hsh
  rcases hsh with ⟨-, -, -, -, h⟩ | ⟨-, -, -, ins, h⟩ | ⟨rfl, rfl, rfl, u0, h⟩ | ⟨-, -, -, w0, h⟩ | ⟨rfl, rfl, rfl, u', h⟩ |
    ⟨-, -, -, q₀, w, h⟩ | ⟨-, -, -, -, h⟩ | ⟨-, -, -, -, v, h⟩ | ⟨-, -, -, -, v, h⟩ | ⟨-, -, -, -, w, h⟩ |
    ⟨-, -, -, -, v, h⟩ | h
  all_goals first
    | exact .inl ⟨by simpa using (Access.mk.inj (Ev.acc.inj h)).1, rfl, rfl⟩
    | exact .inr ⟨by simpa using (Access.mk.inj (Ev.acc.inj h)).1, rfl, rfl⟩
    | cases h
    | cases (Access.mk.inj (Ev.acc.inj h)).2

end UpTo

variable (hx : ((launch B allocs).prog d).Executes runs X)
include hx

/-- **Thread 0's `mbarrier.init`**, where it has an event past it. -/
theorem init_ev {e : E} {t : Th B allocs} (ht : (t.2 : Nat) = 0) {i k : Nat} {y : Ev Loc}
    (he : X.ev e = .own t (t, i) k y) (hi : 2 < i) : ∃ i0, X.ev i0 = .own t (t, 2) 0 (.acc ⟨f8, .fresh c1⟩) := by
  obtain ⟨r, hr, h⟩ := (rec_shape hd hB hrun).before_ev hx.upTo he hi
  simp only [RecAt, ht, ↓reduceIte] at h
  subst h
  exact hx.own_of hr (j := 0) rfl

/-- **A thread's wait for the barrier's phase**, where it has an event past the barrier. -/
theorem bar_wait {e : E} {t : Th B allocs} {i k : Nat} {y : Ev Loc} (he : X.ev e = .own t (t, i) k y) (hi : 3 < i) :
    ∃ b q w, X.ev b = .own t (t, 3) 3 (.acc ⟨[R], .read (.strong .acquire .cta) (.wait (.past q)) w⟩) := by
  obtain ⟨ins, u0, w0, u, w, h4⟩ := bar_at hd hB hrun hx.upTo he (.inl hi)
  obtain ⟨b, hb⟩ := hx.own_of h4 (k := 3) (j := 0) rfl
  rw [(env_words (d := d) t).2.1] at hb
  exact ⟨b, _, _, hb⟩

/-- **What touches a location**: its initial value; thread 0's `mbarrier.init` and arrive of `flag`, a reader's first
attempt and wait at it; thread 0's store and a reader's load of `slot`; a warp's meeting, arrival and wait at its
instance word; a thread's arrival at the barrier's word, of its weight at the CTA's count, and its wait for a phase. -/
theorem at_loc {e : E} {l : Loc} (hl : X.In e l) :
    (∃ v, X.ev e = .init l v) ∨
    (∃ t, (t.2 : Nat) = 0 ∧ l ∈ f8 ∧ X.ev e = .own t (t, 2) 0 (.acc ⟨f8, .fresh c1⟩)) ∨
    (∃ t v, (t.2 : Nat) = 0 ∧ l ∈ f8 ∧
      X.ev e = .own t (t, 6) 0 (.acc ⟨f8, .rmw (.strong (.relaxed, .release) .cta) (.mb 1 0) (some .ret) v⟩)) ∨
    (∃ t v, (t.2 : Nat) ≠ 0 ∧ l ∈ f8 ∧
      X.ev e = .own t (t, 5) 0 (.acc ⟨f8, .read (.strong .relaxed .cta) (.test (.parity false)) v⟩)) ∨
    (∃ t w, (t.2 : Nat) ≠ 0 ∧ l ∈ f8 ∧
      X.ev e = .own t (t, 5) 1 (.acc ⟨f8, .read (.strong .acquire .cta) (.wait (.parity false)) w⟩)) ∨
    (∃ t, (t.2 : Nat) = 0 ∧ l ∈ s4 ∧ X.ev e = .own t (t, 5) 0 (.acc ⟨s4, .write .weak 1⟩)) ∨
    (∃ t v, (t.2 : Nat) ≠ 0 ∧ l ∈ s4 ∧ X.ev e = .own t (t, 6) 0 (.acc ⟨s4, .read .weak .ret v⟩)) ∨
    (∃ t, l = W t ∧ ((∃ ins, X.ev e = .own t (t, 3) 0 (.meet (W t) { site := 3, arg := 0 } ins)) ∨
      (∃ u0, X.ev e = .own t (t, 3) 0 (.acc ⟨[W t], .rmw .weak .rendezvousArrive none u0⟩)) ∨
      (∃ w0, X.ev e = .own t (t, 3) 1
        (.acc ⟨[W t], .read .weak (.wait (.reached (((launch B allocs).env d t.1 t.2).peers))) w0⟩)))) ∨
    (l = R ∧ ∃ t, (∃ u, X.ev e = .own t (t, 3) 2
        (.acc ⟨[R], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 (32 * ((B + 31) / 32)) (weight ((launch B allocs).env d t.1 t.2))) none u⟩)) ∨
      (∃ q w, X.ev e = .own t (t, 3) 3 (.acc ⟨[R], .read (.strong .acquire .cta) (.wait (.past q)) w⟩))) := by
  rcases (ev_shape hd hB hrun).ev_cases hx.upTo (th_units hd hB hrun) e with ⟨l', h⟩ | ⟨t, i, k, j, x, h, hsh⟩
  · have : l = l' := by simpa [Exec.In, Exec.fp, h] using hl
    subst this; exact .inl ⟨_, h⟩
  · obtain ⟨hw1, hw2, hw3⟩ := env_words (d := d) t
    simp only [Shape, hw1, hw2, hw3] at hsh
    have hl' : l ∈ x.fp := by simpa [Exec.In, Exec.fp, h] using hl
    rcases hsh with ⟨h0, rfl, rfl, -, rfl⟩ | ⟨rfl, rfl, -, ins, rfl⟩ | ⟨rfl, rfl, -, u0, rfl⟩ | ⟨rfl, rfl, -, w0, rfl⟩ |
      ⟨rfl, rfl, -, u, rfl⟩ | ⟨rfl, rfl, -, q₀, w, rfl⟩ | ⟨h0, rfl, rfl, -, rfl⟩ | ⟨h0, rfl, rfl, -, v, rfl⟩ |
      ⟨h0, rfl, rfl, -, v, rfl⟩ | ⟨h0, rfl, rfl, -, w, rfl⟩ | ⟨h0, rfl, rfl, -, v, rfl⟩ | rfl
    · exact .inr (.inl ⟨t, h0, hl', h⟩)
    · simp only [Ev.fp, List.mem_singleton] at hl'; subst hl'
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨t, rfl, .inl ⟨ins, h⟩⟩)))))))
    · simp only [Ev.fp, List.mem_singleton] at hl'; subst hl'
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨t, rfl, .inr (.inl ⟨u0, h⟩)⟩)))))))
    · simp only [Ev.fp, List.mem_singleton] at hl'; subst hl'
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨t, rfl, .inr (.inr ⟨w0, h⟩)⟩)))))))
    · simp only [Ev.fp, List.mem_singleton] at hl'; subst hl'
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, t, .inl ⟨u, h⟩⟩)))))))
    · simp only [Ev.fp, List.mem_singleton] at hl'; subst hl'
      exact .inr (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, t, .inr ⟨q₀, w, h⟩⟩)))))))
    · exact .inr (.inr (.inr (.inr (.inr (.inl ⟨t, h0, hl', h⟩)))))
    · exact .inr (.inr (.inl ⟨t, v, h0, hl', h⟩))
    · exact .inr (.inr (.inr (.inl ⟨t, v, h0, hl', h⟩)))
    · exact .inr (.inr (.inr (.inr (.inl ⟨t, w, h0, hl', h⟩))))
    · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨t, v, h0, hl', h⟩))))))
    · simp [Ev.fp] at hl'

omit hd hB hrun hx in
/-- An event is the arrival of one thread at most. -/
theorem arrival_fun {l : Loc} {t t' : Th B allocs} {a : E} (h : Arrival X l t a) (h' : Arrival X l t' a) : t = t' := by
  obtain ⟨i, k, s, up, u, he⟩ := h
  obtain ⟨i', k', s', up', u', he'⟩ := h'
  rw [he] at he'; exact (Event.own.inj he').1

/-- A thread arrives at a word once at most. -/
theorem arrival_uniq {l : Loc} {t : Th B allocs} {e e' : E} (h : Arrival X l t e) (h' : Arrival X l t e') :
    e = e' := by
  obtain ⟨i, k, s, up, u, he⟩ := h
  obtain ⟨i', k', s', up', u', he'⟩ := h'
  rcases arrival_pos hd hB hrun hx.upTo he with ⟨h1, rfl, rfl⟩ | ⟨h1, rfl, rfl⟩ <;>
    rcases arrival_pos hd hB hrun hx.upTo he' with ⟨h2, rfl, rfl⟩ | ⟨h2, rfl, rfl⟩
  · exact (ev_shape hd hB hrun).acc_unique hx.upTo he he'
  · exact absurd (h1.symm.trans h2) (by simp)
  · exact absurd (h2.symm.trans h1) (by simp)
  · exact (ev_shape hd hB hrun).acc_unique hx.upTo he he'

/-- An update of a word alone that returns nothing is its thread's arrival there (`Exec.Arrival`'s event). -/
theorem arrival_of_ev {l : Loc} {t : Th B allocs} {r : Th B allocs × Nat} {k : Nat} {s : Strength (Rd × Wr)} {up : Upd}
    {u : Val} {a : E} (he : X.ev a = .own t r k (.acc ⟨[l], .rmw s up none u⟩)) : Arrival X l t a := by
  obtain ⟨i, j, rfl, -⟩ := (ev_shape hd hB hrun).own hx.upTo he
  exact ⟨i, k, s, up, u, he⟩

/-- **A thread's arrival at the barrier's word** is its barrier record's third stage, of its weight at the CTA's
count. -/
theorem bar_arrival {t : Th B allocs} {a : E} (h : Arrival X R t a) :
    X.ev a = .own t (t, 3) 2 (.acc ⟨[R], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 (32 * ((B + 31) / 32)) (weight ((launch B allocs).env d t.1 t.2))) none (X.rv a)⟩) := by
  obtain ⟨i, k, s, up, u, he⟩ := h
  obtain ⟨i', j, h', hsh⟩ := (ev_shape hd hB hrun).own hx.upTo he
  obtain ⟨-, rfl⟩ := Prod.mk.inj h'
  obtain ⟨hw1, hw2, hw3⟩ := env_words (d := d) t
  simp only [Shape, hw1, hw2, hw3] at hsh
  rcases hsh with ⟨-, -, -, -, h⟩ | ⟨-, -, -, ins, h⟩ | ⟨-, -, -, u0, h⟩ | ⟨-, -, -, w0, h⟩ | ⟨rfl, rfl, -, u', h⟩ |
    ⟨-, -, -, q₀, w, h⟩ | ⟨-, -, -, -, h⟩ | ⟨-, -, -, -, v, h⟩ | ⟨-, -, -, -, v, h⟩ | ⟨-, -, -, -, w, h⟩ |
    ⟨-, -, -, -, v, h⟩ | h
  all_goals try (first | (cases h; done) | (cases (Access.mk.inj (Ev.acc.inj h)).2; done) | (cases (Access.mk.inj (Ev.acc.inj h)).1; done))
  cases h
  rw [he]; simp [Exec.rv, he, Op.rv?, Exec.acc?]

/-- **A warp's instance word is counted** (`Exec.Counted`): its initial value counts no arrival, and its other events
are a lane's meeting, arrival and wait there (`at_loc`). -/
theorem word_counted {l : Loc} (hl : ∃ t : Th B allocs, l = W t) : X.Counted l := by
  refine ⟨fun w ⟨l', v, h⟩ hwl => ?_, fun e hel hi => ?_⟩
  · obtain rfl : l = l' := by simpa [Exec.In, Exec.fp, h] using hwl
    obtain ⟨t, rfl⟩ := hl
    simp [Exec.wv, h, hx.initial_value h, KLaunch.prog, KLaunch.init, Loc.init, Exec.acc?]
  rcases at_loc hd hB hrun hx hel with ⟨v, h⟩ | ⟨t, -, hl', -⟩ | ⟨t, v, -, hl', -⟩ | ⟨t, v, -, hl', -⟩ |
      ⟨t, w, -, hl', -⟩ | ⟨t, -, hl', -⟩ | ⟨t, v, -, hl', -⟩ | ⟨t, rfl, ⟨ins, h⟩ | ⟨u0, h⟩ | ⟨w0, h⟩⟩ |
      ⟨rfl, t, ⟨u, h⟩ | ⟨q₀, w, h⟩⟩
  · exact absurd ⟨_, _, h⟩ hi
  all_goals try (obtain ⟨t', rfl⟩ := hl; simp [f8, s4] at hl'; done)
  all_goals try (obtain ⟨t', ht'⟩ := hl; simp at ht'; done)
  · exact .inr (.inl ⟨_, _, _, _, _, h⟩)
  · exact .inl ⟨_, _, _, _, _, h⟩
  · exact .inr (.inr ⟨_, _, _, _, _, _, h⟩)

/-- A thread's arrival at the barrier's word as the word reads it (`Exec.Arrives`): its barrier record's third stage
(`bar_arrival`). -/
theorem arrives_of {t : Th B allocs} {a : E} (h : Arrival X R t a) :
    X.Arrives R 0 (32 * ((B + 31) / 32)) (weight ((launch B allocs).env d t.1 t.2)) t a :=
  ⟨_, _, _, bar_arrival hd hB hrun hx h⟩

/-- An arrival at the barrier's word (`Exec.Arrives`) is a thread's arrival there. -/
theorem arrival_of {q n w : Nat} {t : Th B allocs} {a : E} (h : X.Arrives R q n w t a) : Arrival X R t a := by
  obtain ⟨r, k, u, he⟩ := h
  rcases (ev_shape hd hB hrun).ev_cases hx.upTo (th_units hd hB hrun) a with ⟨l, h'⟩ | ⟨th, i, k', j, x, h', -⟩ <;> rw [he] at h'
  · cases h'
  · obtain ⟨rfl, rfl, -, -⟩ := Event.own.inj h'
    exact ⟨i, k, _, _, u, he⟩

/-- **The barrier's word** (`Exec.BarWord`): every event at it but its initial value, the first phase with none, is a
thread's arrival or wait (`at_loc`), each thread arriving once (its one barrier, index 0) with its weight at the CTA's
count, the CTA's weights summing to it (`KLaunch.line_one_weight_sum`). -/
theorem bar_word :
    X.BarWord R 0 0 (32 * ((B + 31) / 32)) (fun t => weight ((launch B allocs).env d t.1 t.2)) (fun _ => 0) := by
  have hct : ∀ t : Th B allocs, X.cta t = 0 := fun t => by
    obtain ⟨-, -, -, -, -, hcta, -⟩ := hx; rw [hcta]; exact KLaunch.one_cta t
  refine ⟨?_, ?_, ⟨1, fun _ _ _ => Nat.one_pos⟩, fun t a a' ha ha' _ =>
    arrival_uniq hd hB hrun hx (arrival_of hd hB hrun hx ha) (arrival_of hd hB hrun hx ha'),
    fun _ _ _ h => absurd h (lt_irrefl 0), fun _ _ => weight_pos _, ?_⟩
  · rintro w ⟨l', v, h⟩ hl'
    have : R = l' := by simpa [Exec.In, Exec.fp, h] using hl'
    rw [← this] at h
    simp [Exec.wv, h, hx.initial_value h, KLaunch.prog, KLaunch.init, Loc.init, Exec.acc?]
  · intro e hl hi
    rcases at_loc hd hB hrun hx hl with ⟨v, h⟩ | ⟨t, -, hl', -⟩ | ⟨t, v, -, hl', -⟩ | ⟨t, v, -, hl', -⟩ |
      ⟨t, w, -, hl', -⟩ | ⟨t, -, hl', -⟩ | ⟨t, v, -, hl', -⟩ | ⟨t, hl', -⟩ | ⟨-, t, ⟨u, h⟩ | ⟨q, w, h⟩⟩
    · exact absurd ⟨_, _, h⟩ hi
    all_goals try (simp [f8, s4] at hl'; done)
    · exact ⟨t, hct t, .inl ⟨_, _, _, h⟩⟩
    · exact ⟨t, hct t, .inr ⟨q, _, _, _, h⟩⟩
  · simp only [hct, eq_self, Finset.filter_true]; exact KLaunch.line_one_weight_sum

/-- **Every thread event is ordinary**: the kernel has no `tcgen05` instruction (`Shape`). -/
theorem own_plain {e : E} {t : Th B allocs} {r : Th B allocs × Nat} {k : Nat} {x : Ev Loc}
    (he : X.ev e = .own t r k x) : X.tcgen05 e = false := by
  obtain ⟨i, j, -, hsh⟩ := (ev_shape hd hB hrun).own hx.upTo he
  simp only [Shape] at hsh
  casesm* _ ∨ _, _ ∧ _, ∃ _, _
  all_goals (subst x; simp [Exec.tcgen05, he])

/-- **`bar.sync` orders thread 0's `mbarrier.init` before every reader's attempt and wait**: thread 0 arrives at the
barrier's word after its init; the reader waits there, before its loop, for a phase its arrival's (0) is at most; a
thread's arrival is caused before every access after such a wait (`Exec.BarWord.publish`). -/
theorem init_cause (hadm : X.Admitted) {i0 a0 b : E} {t0 t : Th B allocs}
    (hi0 : X.ev i0 = .own t0 (t0, 2) 0 (.acc ⟨f8, .fresh c1⟩)) (ha0 : Arrival X R t0 a0)
    {k : Nat} {y : Op Empty .thread} (hb : X.ev b = .own t (t, 5) k (.acc ⟨f8, y⟩)) : X.Cause i0 b := by
  obtain ⟨bw, q, w, hbw⟩ := bar_wait hd hB hrun hx hb (by norm_num)
  exact (bar_word hd hB hrun hx).publish hadm (arrives_of hd hB hrun hx ha0) ⟨_, _, _, hbw⟩ (Nat.zero_le _)
    (hx.access_order hi0 (bar_arrival hd hB hrun hx ha0) (.inl (by norm_num))
      ((own_plain hd hB hrun hx hi0).trans (own_plain hd hB hrun hx (bar_arrival hd hB hrun hx ha0)).symm))
    (hx.access_order hbw hb (.inl (by norm_num)) ((own_plain hd hB hrun hx hbw).trans (own_plain hd hB hrun hx hb).symm)
      (hn := Exec.not_allocator (own_plain hd hB hrun hx hbw)))
    (proxy_own hi0) (proxy_own hb)

/-! ### The hand-off, in complete runs -/

/-- The writes of `slot`'s bytes: initial values and thread 0's store. -/
theorem s4_write {w : E} {l : Loc} (hw : X.Writes w) (hi : ¬X.IsInit w) (hl : X.In w l) (hs : l ∈ s4) :
    ∃ t : Th B allocs, (t.2 : Nat) = 0 ∧ X.ev w = .own t (t, 5) 0 (.acc ⟨s4, .write .weak 1⟩) := by
  have hf : l ∉ f8 := by simp only [s4, List.mem_map] at hs; obtain ⟨j, -, rfl⟩ := hs; simp [f8]
  rcases at_loc hd hB hrun hx hl with ⟨v, h⟩ | ⟨t, -, hl', -⟩ | ⟨t, v, -, hl', -⟩ | ⟨t, v, -, hl', -⟩ |
    ⟨t, v, -, hl', -⟩ | ⟨t, ht, -, h⟩ | ⟨t, v, -, -, h⟩ | ⟨t, rfl, -⟩ | ⟨rfl, -⟩
  · exact absurd ⟨_, _, h⟩ hi
  all_goals try exact absurd hl' hf
  · exact ⟨t, ht, h⟩
  · simp [Exec.Writes, Exec.acc?, h, Op.writes] at hw
  all_goals simp [s4] at hs

/-- The writes of `flag`'s bytes: initial values, thread 0's `mbarrier.init` and its arrive. -/
theorem f8_write {w : E} {l : Loc} (hw : X.Writes w) (hi : ¬X.IsInit w) (hl : X.In w l) (hs : l ∈ f8) :
    ∃ t : Th B allocs, (t.2 : Nat) = 0 ∧ (X.ev w = .own t (t, 2) 0 (.acc ⟨f8, .fresh c1⟩) ∨
      ∃ v, X.ev w = .own t (t, 6) 0 (.acc ⟨f8, .rmw (.strong (.relaxed, .release) .cta) (.mb 1 0) (some .ret) v⟩)) := by
  have hf : l ∉ s4 := by simp only [f8, List.mem_map] at hs; obtain ⟨j, -, rfl⟩ := hs; simp [s4]
  rcases at_loc hd hB hrun hx hl with ⟨v, h⟩ | ⟨t, ht, -, h⟩ | ⟨t, v, ht, -, h⟩ | ⟨t, v, -, -, h⟩ |
    ⟨t, v, -, -, h⟩ | ⟨t, -, hl', -⟩ | ⟨t, v, -, hl', -⟩ | ⟨t, rfl, -⟩ | ⟨rfl, -⟩
  · exact absurd ⟨_, _, h⟩ hi
  · exact ⟨t, ht, .inl h⟩
  · exact ⟨t, ht, .inr ⟨v, h⟩⟩
  · simp [Exec.Writes, Exec.acc?, h, Op.writes] at hw
  · simp [Exec.Writes, Exec.acc?, h, Op.writes] at hw
  · exact absurd hl' hf
  · exact absurd hl' hf
  all_goals simp [f8] at hs

/-- `flag`'s and `slot`'s initial bytes are leftover contents. -/
theorem init_sh {e : E} {l : Loc} {v : Val} (h : X.ev e = .init l v) (hl : l ∈ f8 ∨ l ∈ s4) : v = .leftover := by
  rw [hx.initial_value h]
  rcases hl with hl | hl <;> simp only [f8, s4, List.mem_map] at hl <;> obtain ⟨j, -, rfl⟩ := hl <;> rfl

/-- **Every thread arrived at the barrier's word** where a thread's wait there returned (`Exec.BarWord.arrived`). -/
theorem all_bar (hadm : X.Admitted) {b : E} {t : Th B allocs} {p : Nat} {w : Val}
    (hb : X.ev b = .own t (t, 3) 3 (.acc ⟨[R], .read (.strong .acquire .cta) (.wait (.past p)) w⟩))
    (t' : Th B allocs) : ∃ a', Arrival X R t' a' := by
  have hct : X.cta t' = 0 := by obtain ⟨-, -, -, -, -, hcta, -⟩ := hx; rw [hcta]; exact KLaunch.one_cta t'
  obtain ⟨a', ha', -⟩ := (bar_word hd hB hrun hx).arrived hadm ⟨_, _, _, hb⟩ t' hct
  exact ⟨a', arrival_of hd hB hrun hx ha'⟩

/-- **Thread 0's init is caused before every read of `flag`**: before its arrive by program order; before a reader's
attempt and wait by the barrier, at whose word the reader's wait saw every thread arrive (`all_bar`, `init_cause`). -/
theorem init_before (hadm : X.Admitted) {b : E} (hr : X.Reads b) (hi : ¬X.IsInit b) {l : Loc} (hl : X.In b l)
    (hl8 : l ∈ f8) :
    ∃ (i0 : E) (t0 : Th B allocs), (t0.2 : Nat) = 0 ∧ X.ev i0 = .own t0 (t0, 2) 0 (.acc ⟨f8, .fresh c1⟩) ∧
      X.Cause i0 b := by
  have hro : X.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2 := by obtain ⟨-, -, -, -, hro, -⟩ := hx; exact hro
  have hs4 : l ∉ s4 := by simp only [f8, List.mem_map] at hl8; obtain ⟨j, -, rfl⟩ := hl8; simp [s4]
  have reader : ∀ {t : Th B allocs} {k : Nat} {y : Op Empty .thread}, X.ev b = .own t (t, 5) k (.acc ⟨f8, y⟩) →
      ∃ (i0 : E) (t0 : Th B allocs), (t0.2 : Nat) = 0 ∧ X.ev i0 = .own t0 (t0, 2) 0 (.acc ⟨f8, .fresh c1⟩) ∧
        X.Cause i0 b := by
    intro t k y h
    obtain ⟨bw, q, w, hbw⟩ := bar_wait hd hB hrun hx h (by norm_num)
    have hB0 : 0 < B := by have := t.2.isLt; simp [KLaunch.nthreads, KLaunch.line] at this; omega
    obtain ⟨t0, ht0⟩ : ∃ t0 : Th B allocs, (t0.2 : Nat) = 0 :=
      ⟨(⟨0, by simp [KLaunch.nctas, KLaunch.line]⟩, ⟨0, by simpa [KLaunch.nthreads, KLaunch.line] using hB0⟩), rfl⟩
    obtain ⟨a0, ha0⟩ := all_bar hd hB hrun hx hadm hbw t0
    obtain ⟨i0, hi0⟩ := init_ev hd hB hrun hx ht0 (bar_arrival hd hB hrun hx ha0) (by norm_num)
    exact ⟨i0, t0, ht0, hi0, init_cause hd hB hrun hx hadm hi0 ha0 h⟩
  rcases at_loc hd hB hrun hx hl with ⟨v', h⟩ | ⟨t, -, -, h⟩ | ⟨t, v, ht, -, h⟩ | ⟨t, v, -, -, h⟩ |
    ⟨t, v, -, -, h⟩ | ⟨t, -, hl', -⟩ | ⟨t, v, -, hl', -⟩ | ⟨t, rfl, -⟩ | ⟨rfl, -⟩
  · exact absurd ⟨_, _, h⟩ hi
  · simp [Exec.Reads, Exec.acc?, h, Op.reads] at hr
  · -- thread 0's arrive
    obtain ⟨i0, hi0⟩ := init_ev hd hB hrun hx ht h (by norm_num)
    exact ⟨i0, t, ht, hi0, cause_of_po hro hi0 h (.inl (by norm_num))⟩
  · exact reader h
  · exact reader h
  · exact absurd hl' hs4
  · exact absurd hl' hs4
  · simp [f8] at hl8
  · simp [f8] at hl8

/-- **Thread 0's arrive reads the init's fresh state** (`LemLast.rv_last`: the init is caused before it, and `flag` has
no other non-initial write but the arrive, `f8_write`). -/
theorem arrive_rv (hadm : X.Admitted) {am : E} {t0 : Th B allocs} {v : Val} (ht0 : (t0.2 : Nat) = 0)
    (ham : X.ev am = .own t0 (t0, 6) 0 (.acc ⟨f8, .rmw (.strong (.relaxed, .release) .cta) (.mb 1 0) (some .ret) v⟩)) :
    v = .mbar (MbState.fresh 1) := by
  have hro : X.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2 := by obtain ⟨-, -, -, -, hro, -⟩ := hx; exact hro
  obtain ⟨i0, hi0⟩ := init_ev hd hB hrun hx ht0 ham (by norm_num)
  have hlast : ∀ w', X.Writes w' → X.Overlap w' am → ¬X.IsInit w' → w' ≠ i0 → w' ≠ am →
      X.Cause w' i0 ∨ X.Cause am w' := by
    rintro w' hw' ⟨l, hl', hl⟩ hi' hne hne'
    have hl8 : l ∈ f8 := by simpa [Exec.In, Exec.fp, ham, Ev.fp] using hl
    obtain ⟨t', ht', h' | ⟨v', h'⟩⟩ := f8_write hd hB hrun hx hw' hi' hl' hl8 <;>
      obtain rfl := KLaunch.line_th_eq (ht'.trans ht0.symm)
    · exact absurd ((ev_shape hd hB hrun).acc_unique hx.upTo h' hi0) hne
    · exact absurd ((ev_shape hd hB hrun).acc_unique hx.upTo h' ham) hne'
  have h := LemLast.rv_last hadm (by simp [Exec.Reads, Exec.acc?, ham, Op.reads]) (not_init_own ham)
    (not_nc_acc ham) (by simp [Exec.Writes, Exec.acc?, hi0, Op.writes]) (by simp [Exec.fp, hi0, ham, Ev.fp])
    (not_init_own hi0) (fun e => by subst e; rw [hi0] at ham; simp at ham)
    (cause_of_po hro hi0 ham (.inl (by norm_num))) hlast
    (Or.inl ⟨by simp [Exec.wv, hi0, Exec.acc?, Val.obj], by simp [Exec.fp, ham, Ev.fp, f8]⟩)
  simpa [Exec.rv, Exec.wv, ham, hi0, Op.rv?, c1, Exec.acc?] using h

/-- **Every read of `flag` reads an object's state**: its bytes' sources are the init and the arrive, not the leftover
initial bytes, which the init caused before it overwrote (`init_before`, `Admitted.no_read_init`). -/
theorem flag_obj (hadm : X.Admitted) {b : E} {t : Th B allocs} {r : (ids (Th B allocs) Nat Nat Loc).Rec} {k : Nat} {y : Op Empty .thread}
    (hb : X.ev b = .own t r k (.acc ⟨f8, y⟩)) (hy : ∀ v, y ≠ .nc v) (hr : X.Reads b) : ∃ s, X.rv b = .mbar s := by
  have hi := not_init_own hb
  have hl0 : X.In b (.byte "flag" (some (0, none)) 0) := by simp [Exec.In, Exec.fp, hb, Ev.fp, f8]
  obtain ⟨i0, t0, -, hi0, hc⟩ := init_before hd hB hrun hx hadm hr hi hl0 (by simp [f8])
  have hsrc : ∀ w l, X.rf w l b → ∃ s, X.wv w = .mbar s := by
    intro w l hrf
    obtain ⟨hw, -, hwl, hbl⟩ := hadm.wf.rf_wf w l b hrf
    have hl8 : l ∈ f8 := by simpa [Exec.In, Exec.fp, hb, Ev.fp] using hbl
    by_cases hwi : X.IsInit w
    · refine (hadm.no_read_init hrf (not_nc_acc hb hy) hwi (x := i0)
        (by simp [Exec.Writes, Exec.acc?, hi0, Op.writes]) (by simpa [Exec.In, Exec.fp, hi0, Ev.fp] using hl8)
        (not_init_own hi0) (fun e => ?_) hc).elim
      subst e; simp [Exec.Reads, Exec.acc?, hi0, Op.reads] at hr
    · obtain ⟨t', ht', h | ⟨v', h⟩⟩ := f8_write hd hB hrun hx hw hwi hwl hl8
      · exact ⟨MbState.fresh c1.1, by simp [Exec.wv, h, Exec.acc?]⟩
      · obtain rfl := arrive_rv hd hB hrun hx hadm ht' h
        exact ⟨(MbState.fresh 1).step 1 0, by simp [Exec.wv, h, Upd.eval, Upd.mbStep, MbState.fresh, c1, MbState.txOk, Exec.acc?]⟩
  obtain ⟨w, hrf⟩ := hadm.wf.rf_total b _ hr hl0
  obtain ⟨s, hs⟩ := hsrc w _ hrf
  have ret := hadm.wf.rv_wf b hr
  obtain ⟨w', l', hrf', hv⟩ := ret.object_source (ret.obj_of hrf (by simp [hs, Val.obj]))
  obtain ⟨s', hs'⟩ := hsrc w' l' hrf'
  exact ⟨s', hv.symm.trans hs'⟩

/-- **A reader's wait that returned read thread 0's arrive**: the wait answered (`WaitsSatisfied`) on parity 0, so it read
an object's state past phase 0 (`Returns`), which neither `flag`'s leftover initial bytes nor the init's fresh state is,
only the arrive's (`f8_write`). -/
theorem wait_arrive (hadm : X.Admitted) {q : E} {t : Th B allocs} {w : Val}
    (hq : X.ev q = .own t (t, 5) 1 (.acc ⟨f8, .read (.strong .acquire .cta) (.wait (.parity false)) w⟩)) :
    ∃ (am : E) (t0 : Th B allocs) (v : Val), (t0.2 : Nat) = 0 ∧
      X.ev am = .own t0 (t0, 6) 0 (.acc ⟨f8, .rmw (.strong (.relaxed, .release) .cta) (.mb 1 0) (some .ret) v⟩) := by
  have hr : X.Reads q := by simp [Exec.Reads, Exec.acc?, hq, Op.reads]
  have hi : ¬X.IsInit q := not_init_own hq
  have hans := hadm.blocks_answers hq (by simp [Op.blocks])
  have hret := hadm.wf.rv_wf q hr
  have hrv : X.rv q = w := by simp [Exec.rv, hq, Op.rv?, Exec.acc?]
  rw [hrv] at hret
  simp only [Exec.acc?, hq, Option.map_some, Option.getD_some, Op.answers, Op.mapR] at hans
  rcases hret with ⟨hso,s,l,hrf,rfl⟩ | ⟨⟨n,rfl,-⟩,-⟩
  · obtain ⟨hw, -, hsl, hql⟩ := hadm.wf.rf_wf s l q hrf
    have hl8 : l ∈ f8 := by simpa [Exec.In, Exec.fp, hq, Ev.fp] using hql
    by_cases hsi : X.IsInit s
    · obtain ⟨l', v', h'⟩ := hsi
      have : l = l' := by simpa [Exec.In, Exec.fp, h'] using hsl
      subst this
      rw [show X.wv s = v' by simp [Exec.wv, h', Exec.acc?], init_sh hd hB hrun hx h' (.inl hl8)] at hso
      simp [Val.obj] at hso
    · obtain ⟨t', ht', h | ⟨v', h⟩⟩ := f8_write hd hB hrun hx hw hsi hsl hl8
      · simp [Exec.wv, h, Cond.eval, MbState.fresh, Exec.acc?] at hans
      · exact ⟨s, t', v', ht', h⟩
  · simp [Cond.eval] at hans

/-- **The mbarrier publishes thread 0's store to every reader's load**, in runs stopped anywhere: the reader's wait of
parity 0 acquires and returned, so it read thread 0's arrive (`wait_arrive`), which after its store releases and is the
one arrival `flag`'s count of 1 asks; `flag`'s writes are its initial value, the init and that arrive (`f8_write`); the
barrier orders the init before every reader's attempt (`init_cause`); so `LemSync.mb_handoff`. -/
theorem publish (hadm : X.Admitted) {ld : E} {t : Th B allocs}
    {v : Val} (hld : X.ev ld = .own t (t, 6) 0 (.acc ⟨s4, .read .weak .ret v⟩)) :
    ∃ st : E, ∃ t0 : Th B allocs, (t0.2 : Nat) = 0 ∧ X.ev st = .own t0 (t0, 5) 0 (.acc ⟨s4, .write .weak 1⟩) ∧
      X.Cause st ld := by
  classical
  have hro : X.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2 := by obtain ⟨-, -, -, -, hro, -⟩ := hx; exact hro
  -- the reader and its wait
  obtain ⟨i', j, h', hsh⟩ := (ev_shape hd hB hrun).own hx.upTo hld
  obtain ⟨-, rfl⟩ := Prod.mk.inj h'
  have ht : (t.2 : Nat) ≠ 0 := by
    unfold Shape at hsh
    rcases hsh with ⟨-, h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨h, -⟩ | ⟨-, h, -⟩ | ⟨-, -, -, -, v', h⟩ |
      ⟨-, h, -⟩ | ⟨-, h, -⟩ | ⟨ht, -⟩ | h
    all_goals first | exact ht | omega | cases h | cases (Access.mk.inj (Ev.acc.inj h)).2
  obtain ⟨r6, hr6, h6⟩ := (rec_shape hd hB hrun).before_ev hx.upTo hld (by norm_num : 5 < 6)
  simp only [RecAt, ht, false_and, false_or] at h6
  obtain ⟨-, v6, w, rfl⟩ := h6
  obtain ⟨q, hq⟩ := hx.own_of hr6 (k := 1) (j := 0) rfl
  -- the wait returned, so thread 0 arrived (`wait_arrive`), after its init, its arrival at the barrier's word and its
  -- store
  obtain ⟨am, t0, va, ht0, ham⟩ := wait_arrive hd hB hrun hx hadm hq
  obtain ⟨i0, hi0⟩ := init_ev hd hB hrun hx ht0 ham (by norm_num)
  obtain ⟨ins, u0, w0, u, w', h4⟩ := bar_at hd hB hrun hx.upTo ham (.inl (by norm_num))
  obtain ⟨a0, ha0⟩ := hx.own_of h4 (k := 2) (j := 0) rfl
  rw [(env_words (d := d) t0).2.1] at ha0
  obtain ⟨r6', hr6', h6'⟩ := (rec_shape hd hB hrun).before_ev hx.upTo ham (by norm_num : 5 < 6)
  simp only [RecAt, ht0, true_and, ne_eq, not_true_eq_false, false_and, or_false] at h6'
  obtain ⟨st, hst⟩ := hx.own_of (h6' ▸ hr6') (k := 0) (j := 0) rfl
  -- `flag`'s non-initial reads: thread 0's arrive, a reader's attempt and wait
  have hreads : ∀ b, X.Reads b → X.SameFp b i0 → ¬X.IsInit b → b = am ∨
      ∃ (t' : Th B allocs) (k : Nat) (y : Op Empty .thread), (t'.2 : Nat) ≠ 0 ∧ y.scope? = some .cta ∧
        X.ev b = .own t' (t', 5) k (.acc ⟨f8, y⟩) := by
    intro b hr hl hi
    have hl0 : X.In b (.byte "flag" (some (0, none)) 0) := (hl _).2 (by simp [Exec.In, Exec.fp, hi0, Ev.fp, f8])
    rcases at_loc hd hB hrun hx hl0 with ⟨v', h⟩ | ⟨t', -, -, h⟩ | ⟨t', v', ht', -, h⟩ | ⟨t', v', ht', -, h⟩ |
      ⟨t', v', ht', -, h⟩ | ⟨t', -, hl', -⟩ | ⟨t', v', -, hl', -⟩ | ⟨t', hl', -⟩ | ⟨hl', -⟩
    · exact absurd ⟨_, _, h⟩ hi
    · simp [Exec.Reads, Exec.acc?, h, Op.reads] at hr
    · obtain rfl := KLaunch.line_th_eq (ht'.trans ht0.symm)
      exact .inl ((ev_shape hd hB hrun).acc_unique hx.upTo h ham)
    · exact .inr ⟨t', 0, _, ht', rfl, h⟩
    · exact .inr ⟨t', 1, _, ht', rfl, h⟩
    all_goals simp [s4] at hl'
  have hsame : ∀ {b t' r k y}, X.ev b = .own t' r k (.acc ⟨f8, y⟩) → X.SameFp b i0 := fun hb l => by
    simp [Exec.In, Exec.fp, hb, hi0, Ev.fp]
  -- `flag`'s writes: its initial value, the init and the arrive
  have hw : ∀ w, X.Writes w → X.Overlap w i0 → X.IsInit w ∨ w = i0 ∨ w ∈ ({am} : Finset E) := by
    rintro w hw ⟨l, hl, hl0⟩
    by_cases hi : X.IsInit w
    · exact .inl hi
    have hl8 : l ∈ f8 := by simpa [Exec.In, Exec.fp, hi0, Ev.fp] using hl0
    obtain ⟨t', ht', h | ⟨v', h⟩⟩ := f8_write hd hB hrun hx hw hi hl hl8 <;> obtain rfl := KLaunch.line_th_eq (ht'.trans ht0.symm)
    · exact .inr (.inl ((ev_shape hd hB hrun).acc_unique hx.upTo h hi0))
    · exact .inr (.inr (Finset.mem_singleton.2 ((ev_shape hd hB hrun).acc_unique hx.upTo h ham)))
  -- the init is caused before each read of `flag`
  have hci : ∀ b, X.Reads b → X.SameFp b i0 → ¬X.IsInit b → X.Cause i0 b := by
    intro b hr hl hi
    rcases hreads b hr hl hi with rfl | ⟨t', k, y, -, -, h⟩
    · exact cause_of_po hro hi0 ham (.inl (by norm_num))
    · exact init_cause hd hB hrun hx hadm hi0 ⟨_, _, _, _, _, ha0⟩ h
  -- thread 0's arrive is morally strong with each read of `flag`
  have hs : ∀ a ∈ ({am} : Finset E), ∀ b, X.Reads b → X.SameFp b i0 → ¬X.IsInit b → X.MorallyStrong a b := by
    intro a ha b hr hl hi
    rw [Finset.mem_singleton.1 ha]
    have hc0 := (hx.own_cta ham).trans (KLaunch.one_cta _)
    rcases hreads b hr hl hi with rfl | ⟨t', k, y, -, hy, h⟩
    · exact MorallyStrong.of_acc ham ham (.inl rfl)
    · exact MorallyStrong.of_cta ham h (hc0.trans ((hx.own_cta h).trans (KLaunch.one_cta _)).symm) rfl (by simp [hy])
  exact ⟨st, t0, ht0, hst, LemSync.mb_handoff (A := {am}) hadm hw hi0 hci
    (fun a ha => by rw [Finset.mem_singleton.1 ha]; exact LemSync.arrival ham (hsame ham))
    hs (by simp [c1]) (fun a ha => by rw [Finset.mem_singleton.1 ha]; simp [Exec.rel, ham, Op.rel, Exec.acc?])
    hq (hsame hq) (by simp [Exec.acq, hq, Op.acq, Exec.acc?]) (Finset.mem_singleton_self am)
    (hx.access_order hst ham (.inl (by norm_num))) (hx.access_order hq hld (.inl (by norm_num)))
    (proxy_own hst) (proxy_own hld)⟩

/-- **The output**, for a reader's records ending at its exit: its load of `slot` returns thread 0's 1 (`publish`,
`LemLast.rv_last`). -/
theorem output_of (hadm : X.Admitted) (hc : ((launch B allocs).prog d).Complete runs) {t : Th B allocs}
    (ht : (t.2 : Nat) ≠ 0) : ∃ ld, X.ev ld = .own t (t, 6) 0 (.acc ⟨s4, .read .weak .ret (.num 1)⟩) := by
  obtain ⟨s, g, hxs⟩ := hc.run (hc.not_cancels ((KDecoded.is_of decoded hd).noCancel (by simp [body]))) t
  obtain ⟨hle, hann⟩ := ((th_annot hd hB t).run g).1
  rw [th_exited hd hB t hle hxs] at hann
  simp only [ann] at hann
  obtain ⟨-, ⟨h, -⟩ | ⟨-, i, u0, w0, u, w, v, w', x, hrs⟩⟩ := hann
  · exact absurd h ht
  have p6 : ownAt runs t 6 0 0 = some (.acc ⟨s4, .read .weak .ret x⟩) := by simp [ownAt, hrs, pre, ht, barRec, wt, ldS]
  obtain ⟨ld, hld⟩ := hx.own_event p6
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
    have hls4 : l ∈ s4 := by simpa [Exec.In, Exec.fp, hld, Ev.fp] using hl
    obtain ⟨t', ht', h'⟩ := s4_write hd hB hrun hx hw' hi' hl' hls4
    obtain rfl := KLaunch.line_th_eq (ht'.trans h0.symm)
    exact absurd ((ev_shape hd hB hrun).acc_unique hx.upTo h' hst) hne
  simp only [Exec.rv, Exec.wv, hld, hst, Op.rv?, Option.getD_some, Exec.acc?, Op.mapR, Option.bind_some, Option.bind_none, Option.getD_none] at hv
  subst hv
  exact ⟨ld, hld⟩

/-! ### No fault, in runs stopped anywhere -/

/-- No thread event is `ld.global.nc`'s. -/
theorem no_nc {e : E} {t : Th B allocs} {r : (ids (Th B allocs) Nat Nat Loc).Rec} {k : Nat} {fp : List Loc}
    {v : Val} (h : X.ev e = .own t r k (.acc ⟨fp, .nc v⟩)) : False := by
  rcases (ev_shape hd hB hrun).ev_cases hx.upTo (th_units hd hB hrun) e with ⟨l, h'⟩ | ⟨t', i, k', j, x, h', hsh⟩ <;> rw [h] at h'
  · cases h'
  · simp only [Event.own.injEq] at h'
    obtain ⟨-, -, -, rfl⟩ := h'
    simp [Shape] at hsh

/-- A warp's instance word's reads return an arrival count (`Exec.Counted.rv_arrived`). -/
theorem word_rv (hadm : X.Admitted) {l : Loc} (hl : ∃ t : Th B allocs, l = W t) {b : E} (hb : X.Reads b)
    (hbi : ¬X.IsInit b) (hbl : X.In b l) : ∃ k, X.rv b = .arrived k := by
  classical
  obtain ⟨A, hA, -⟩ := arrivals (fun t a => ∃ r k s u, X.ev a = .own t r k (.acc ⟨[l], .rmw s .rendezvousArrive none u⟩))
    fun _ _ _ ⟨_, _, _, _, h⟩ ⟨_, _, _, _, h'⟩ => arrival_uniq hd hB hrun hx (arrival_of_ev hd hB hrun hx h) (arrival_of_ev hd hB hrun hx h')
  exact (word_counted hd hB hrun hx hl).rv_arrived hadm hA hb hbl

/-- The barrier's word's reads return a state its arrivals are defined on (`Exec.BarWord.rv_bar`). -/
theorem bar_word_rv (hadm : X.Admitted) {b : E} (hb : X.Reads b) (hbi : ¬X.IsInit b) (hbl : X.In b R) :
    ∃ s, X.rv b = .bar s ∧ (s.arrived = 0 ∨ s.form = (0, none)) :=
  (bar_word hd hB hrun hx).rv_bar hadm hb hbl

/-- A read of `slot` returns a number: its sources are `slot`'s leftover initial bytes and thread 0's store of 1. -/
theorem slot_num (hadm : X.Admitted) {r : E} (hr : X.Reads r) (hfp : X.fp r = s4) :
    ∃ n, X.rv r = .num n := by
  refine (hadm.wf.rv_wf r hr).number fun w l hrf => ?_
  obtain ⟨hw, -, hwl, hrl⟩ := hadm.wf.rf_wf w l r hrf
  have hl4 : l ∈ s4 := by simpa [Exec.In, hfp] using hrl
  by_cases hwi : X.IsInit w
  · obtain ⟨l', v, h⟩ := hwi
    have : l = l' := by simpa [Exec.In, Exec.fp, h] using hwl
    subst this
    simp [Exec.wv, h, init_sh hd hB hrun hx h (.inr hl4), Val.obj, Exec.acc?]
  · obtain ⟨t, -, h⟩ := s4_write hd hB hrun hx hw hwi hwl hl4
    simp [Exec.wv, h, Val.obj, Exec.acc?]

/-- **No race**: the barrier's and the warps' words' accesses are atomic with each other, and so are thread 0's arrive and the
readers' attempts and waits (strong, at the CTA's scope); thread 0's init is caused before every read of `flag`
(`init_before`) and its store before every reader's load (`publish`); thread 0's accesses are ordered by program
order; no other pair shares a byte with a write. -/
theorem no_race (hadm : X.Admitted) : ¬X.Race := by
  have hx' := hx
  obtain ⟨-, -, -, -, hro, -⟩ := hx'
  have hdis : ∀ {l : Loc}, l ∈ f8 → l ∉ s4 := by
    intro l hl; simp only [f8, List.mem_map] at hl; obtain ⟨j, -, rfl⟩ := hl; simp [s4]
  rintro ⟨l, e1, e2, hwr, hm2, hi1, hi2, hl1, hl2, hu, hat, hc1, hc2, -⟩
  have hne := Exec.ne_of_conflict hi1 hu hat
  by_cases hw : l = R ∨ ∃ t : Th B allocs, l = W t
  · have hobj : ∀ e, X.IsMemOp e → X.In e l → ¬X.IsInit e →
        ∃ t i k x, X.ev e = .own t (t, i) k (.acc ⟨[l], x⟩) ∧ x.obj = true := by
      intro e hm hl hi
      rcases at_loc hd hB hrun hx hl with ⟨v, h⟩ | ⟨t, -, hl', -⟩ | ⟨t, v, -, hl', -⟩ | ⟨t, v, -, hl', -⟩ |
        ⟨t, v, -, hl', -⟩ | ⟨t, -, hl', -⟩ | ⟨t, v, -, hl', -⟩ | ⟨t, rfl, ⟨ins, h⟩ | ⟨u0, h⟩ | ⟨w0, h⟩⟩ |
        ⟨rfl, t, ⟨u, h⟩ | ⟨q₀, w, h⟩⟩
      · exact absurd ⟨_, _, h⟩ hi
      all_goals try (rcases hw with rfl | ⟨t', rfl⟩ <;> simp [f8, s4] at hl'; done)
      · simp [Exec.IsMemOp, Exec.Reads, Exec.Writes, Exec.acc?, h] at hm
      all_goals exact ⟨t, _, _, _, h, rfl⟩
    obtain ⟨t, i, k, x, h, hx1⟩ := hobj e1 (.inr hwr) hl1 hi1
    obtain ⟨t', i', k', y, h', hy1⟩ := hobj e2 hm2 hl2 hi2
    exact hat (AtomicWith.of_obj h h' hx1 hy1)
  · have hloc := fun {e : E} (h : X.In e l) => at_loc hd hB hrun hx h
    rcases hloc hl1 with ⟨v, h1⟩ | ⟨t, ht, hm, h1⟩ | ⟨t, v, ht, hm, h1⟩ | ⟨t, v, ht, hm, h1⟩ | ⟨t, v, ht, hm, h1⟩ |
      ⟨t, ht, hm, h1⟩ | ⟨t, v, ht, hm, h1⟩ | ⟨t, hm, -⟩ | ⟨hm, -⟩ <;>
    rcases hloc hl2 with ⟨v', h2⟩ | ⟨t', ht', hm', h2⟩ | ⟨t', v', ht', hm', h2⟩ | ⟨t', v', ht', hm', h2⟩ |
      ⟨t', v', ht', hm', h2⟩ | ⟨t', ht', hm', h2⟩ | ⟨t', v', ht', hm', h2⟩ | ⟨t', hm', -⟩ | ⟨hm', -⟩
    all_goals first
      | exact hi1 ⟨_, _, h1⟩ | exact hi2 ⟨_, _, h2⟩
      | exact hw (.inr ⟨_, hm⟩) | exact hw (.inl hm) | exact hw (.inr ⟨_, hm'⟩) | exact hw (.inl hm')
      | exact hdis hm hm' | exact hdis hm' hm
      | (simp [Exec.Writes, Exec.acc?, h1, h2, Op.writes] at hwr; done)
      | (obtain rfl := KLaunch.line_th_eq (ht.trans ht'.symm); exact hne ((ev_shape hd hB hrun).acc_unique hx.upTo h1 h2))
      | (obtain rfl := KLaunch.line_th_eq (ht.trans ht'.symm); refine hc1 (cause_of_po hro h1 h2 (.inl ?_)); decide)
      | (obtain rfl := KLaunch.line_th_eq (ht.trans ht'.symm); refine hc2 (cause_of_po hro h2 h1 (.inl ?_)); decide)
      | (obtain ⟨i0, t0, h0, hi0, hc⟩ := init_before hd hB hrun hx hadm
            (by simp [Exec.Reads, Exec.acc?, h2, Op.reads]) hi2 hl2 hm'
         obtain rfl := KLaunch.line_th_eq (h0.trans ht.symm)
         obtain rfl := (ev_shape hd hB hrun).acc_unique hx.upTo hi0 h1
         exact hc1 hc)
      | (obtain ⟨i0, t0, h0, hi0, hc⟩ := init_before hd hB hrun hx hadm
            (by simp [Exec.Reads, Exec.acc?, h1, Op.reads]) hi1 hl1 hm
         obtain rfl := KLaunch.line_th_eq (h0.trans ht'.symm)
         obtain rfl := (ev_shape hd hB hrun).acc_unique hx.upTo hi0 h2
         exact hc2 hc)
      | exact hat (MorallyStrong.of_cta h1 h2 (by rw [hx.own_cta h1, hx.own_cta h2, KLaunch.one_cta, KLaunch.one_cta])
          rfl rfl).atomic
      | (obtain ⟨st, th0, h0, hst, hc⟩ := publish hd hB hrun hx hadm h2
         obtain rfl := KLaunch.line_th_eq (h0.trans ht.symm)
         obtain rfl := (ev_shape hd hB hrun).acc_unique hx.upTo hst h1
         exact hc1 hc)
      | (obtain ⟨st, th0, h0, hst, hc⟩ := publish hd hB hrun hx hadm h1
         obtain rfl := KLaunch.line_th_eq (h0.trans ht'.symm)
         obtain rfl := (ev_shape hd hB hrun).acc_unique hx.upTo hst h2
         exact hc2 hc)

/-- **No access outside its CTA's lifetime**: the shared variables are CTA 0's, and every thread is CTA 0's. -/
theorem no_lifetime (hc : ∀ y l, ¬X.CancelIn y l) : ¬X.OutsideLifetime := by
  have hx' := hx
  obtain ⟨-, -, -, -, -, -, -, hsp, hhome, -⟩ := hx'
  rintro ⟨y, l, hr, -⟩
  have remote := hr.resolve_right (hc y l)
  have hi := remote.not_init
  obtain ⟨-, hl, hsh, hor⟩ := remote
  rcases at_loc hd hB hrun hx hl with ⟨v, h⟩ | ⟨t, -, hl', h⟩ | ⟨t, v, -, hl', h⟩ | ⟨t, v, -, hl', h⟩ |
    ⟨t, v, -, hl', h⟩ | ⟨t, -, hl', h⟩ | ⟨t, v, -, hl', h⟩ | ⟨t, rfl, -⟩ | ⟨rfl, -⟩
  · exact hi ⟨_, _, h⟩
  all_goals try
    simp only [f8, s4, List.mem_map] at hl'
    obtain ⟨j, -, rfl⟩ := hl'
    exact hor (by simp [Exec.originCta, h, (hx.own_cta h).trans (KLaunch.one_cta _), hhome, KLaunch.prog, Loc.home])
  all_goals simp [hsp, KLaunch.prog, Vars.spaceOf] at hsh

/-- **No read of leftover contents**: a reader's load of `slot` reads thread 0's store (`publish`,
`Admitted.no_read_init`); every other read is an object's operation. -/
theorem no_leftover (hadm : X.Admitted) (i : E) : ¬X.ReadsLeftover i := by
  rintro ⟨hobj, w, l, hrf, hwv⟩
  obtain ⟨hw, hr, hwl, hil⟩ := hadm.wf.rf_wf w l i hrf
  have hi := hr.not_init
  rcases at_loc hd hB hrun hx hil with ⟨v, h⟩ | ⟨t, -, hl', h⟩ | ⟨t, v, -, hl', h⟩ | ⟨t, v, -, hl', h⟩ |
    ⟨t, v, -, hl', h⟩ | ⟨t, -, hl', h⟩ | ⟨t, v, -, hl', h⟩ | ⟨t, rfl, ⟨ins, h⟩ | ⟨u0, h⟩ | ⟨w0, h⟩⟩ |
    ⟨rfl, t, ⟨u, h⟩ | ⟨q₀, w', h⟩⟩
  all_goals first
    | exact hi ⟨_, _, h⟩
    | (simp [Exec.Reads, Exec.acc?, h, Op.reads] at hr; done)
    | (simp [Exec.obj, h, Op.obj, Upd.obj, Cond.obj, Exec.acc?] at hobj; done)
    | skip
  -- a reader's load of `slot`
  obtain ⟨st, th0, -, hst, hc⟩ := publish hd hB hrun hx hadm h
  by_cases hwi : X.IsInit w
  · refine hadm.no_read_init hrf (not_nc_acc h) hwi (x := st) (by simp [Exec.Writes, Exec.acc?, hst, Op.writes])
      (by simpa [Exec.In, Exec.fp, hst, Ev.fp] using hl') (not_init_own hst) (fun e => ?_) hc
    subst e; rw [hst] at h; simp at h
  · obtain ⟨t', -, h'⟩ := s4_write hd hB hrun hx hw hwi hwl hl'
    simp [Exec.wv, h', Exec.acc?] at hwv

/-- **No update outside its phase window**: the one mbarrier update is thread 0's arrive, which reads the init's fresh
state (`arrive_rv`), in phase 0. -/
theorem no_window (hadm : X.Admitted) : ¬X.UnwaitedPhase := by
  rintro ⟨e, hu, hph, -⟩
  rcases (ev_shape hd hB hrun).ev_cases hx.upTo (th_units hd hB hrun) e with ⟨l, h⟩ | ⟨t, i, k, j, x, h, hsh⟩
  · simp [Exec.mbUpdate, Exec.upd?, h, Exec.acc?] at hu
  · simp only [Shape] at hsh
    rcases hsh with ⟨-, -, -, -, rfl⟩ | ⟨-, -, -, ins, rfl⟩ | ⟨-, -, -, u0, rfl⟩ | ⟨-, -, -, w0, rfl⟩ |
      ⟨-, -, -, u', rfl⟩ | ⟨-, -, -, q₀, w, rfl⟩ | ⟨-, -, -, -, rfl⟩ | ⟨ht, rfl, rfl, -, v, rfl⟩ | ⟨-, -, -, -, v, rfl⟩ |
      ⟨-, -, -, -, w, rfl⟩ | ⟨-, -, -, -, v, rfl⟩ | rfl
    all_goals simp [Exec.mbUpdate, Exec.upd?, h, Exec.acc?] at hu
    obtain rfl := arrive_rv hd hB hrun hx hadm ht h
    simp [Exec.rv, h, Op.rv?, Val.phase, MbState.fresh, Exec.acc?] at hph

/-- **Every access within its definition**: each arrival and wait at a warp's word reads an arrival count (`word_rv`),
at the barrier's word a state its arrival is defined on (`bar_word_rv`); thread 0's arrive reads the fresh state, on which it is defined (`arrive_rv`); each attempt and wait on
`flag` reads a state (`flag_obj`); each load of `slot` a number (`slot_num`); no unit, no `ld.global.nc`; a plain
write overwrites an object's state only where it is the init over `flag`'s leftover bytes, and the arrive, `flag`'s
one other state, is coherence-after the init (`CohCause`). -/
theorem valid (hadm : X.Admitted) : ¬X.Invalid := by
  have hx' := hx
  obtain ⟨name, -, -, hn, -, -, -, hsp, -⟩ := hx'
  have hro : X.ro = fun a b => a.1 = b.1 ∧ a.2 < b.2 := by obtain ⟨-, -, -, -, hro, -⟩ := hx; exact hro
  rintro (⟨e, x', hx1, hdef⟩ | ⟨w, w', hco, -, hobj, hrw'⟩ | ⟨w, l, hst, hin, hpar⟩)
  · rcases (ev_shape hd hB hrun).ev_cases hx.upTo (th_units hd hB hrun) e with ⟨l, h⟩ | ⟨t, i, k, j, x, h, hsh⟩
    · simp [Exec.acc?, h] at hx1
    · obtain ⟨hw1, hw2, hw3⟩ := env_words (d := d) t
      simp only [Shape, hw1, hw2, hw3] at hsh
      have hword : ∀ l, (∃ t : Th B allocs, l = W t) → X.Reads e → X.In e l → ∃ k, X.rv e = .arrived k :=
        fun l hl hr hel => word_rv hd hB hrun hx hadm hl hr (not_init_own h) hel
      have hbar : X.Reads e → X.In e R → ∃ s, X.rv e = .bar s ∧ (s.arrived = 0 ∨ s.form = (0, none)) :=
        fun hr hel => bar_word_rv hd hB hrun hx hadm hr (not_init_own h) hel
      rcases hsh with ⟨-, -, -, -, rfl⟩ | ⟨-, -, -, ins, rfl⟩ | ⟨-, -, -, u0, rfl⟩ | ⟨-, -, -, w0, rfl⟩ |
        ⟨-, -, -, u', rfl⟩ | ⟨-, -, -, q₀, w, rfl⟩ | ⟨-, -, -, -, rfl⟩ | ⟨ht, rfl, rfl, -, v, rfl⟩ |
        ⟨-, -, -, -, v, rfl⟩ | ⟨-, -, -, -, w, rfl⟩ | ⟨-, -, -, -, v, rfl⟩ | rfl
      all_goals simp [Exec.acc?, h] at hx1
      all_goals subst hx1
      all_goals try (simp [Op.defined] at hdef; done)
      -- the barrier's arrivals and waits read a count
      · obtain ⟨k, hk⟩ := hword _ ⟨t, rfl⟩ (by simp [Exec.Reads, Exec.acc?, h, Op.reads])
          (by simp [Exec.In, Exec.fp, h, Ev.fp])
        simp [Exec.rv, h, Op.rv?, Exec.acc?] at hk; subst hk; simp [Op.defined, Upd.eval] at hdef
      · obtain ⟨k, hk⟩ := hword _ ⟨t, rfl⟩ (by simp [Exec.Reads, Exec.acc?, h, Op.reads])
          (by simp [Exec.In, Exec.fp, h, Ev.fp])
        simp [Exec.rv, h, Op.rv?, Exec.acc?] at hk; subst hk; simp [Op.defined, Cond.eval] at hdef
      · obtain ⟨st, hk, hst⟩ := hbar (by simp [Exec.Reads, Exec.acc?, h, Op.reads])
          (by simp [Exec.In, Exec.fp, h, Ev.fp])
        simp [Exec.rv, h, Op.rv?, Exec.acc?] at hk; subst hk; simp [Op.defined, Upd.eval, BarState.arrive, hst] at hdef
      · obtain ⟨st, hk, -⟩ := hbar (by simp [Exec.Reads, Exec.acc?, h, Op.reads])
          (by simp [Exec.In, Exec.fp, h, Ev.fp])
        simp [Exec.rv, h, Op.rv?, Exec.acc?] at hk; subst hk; simp [Op.defined, Cond.eval] at hdef
      -- the arrive reads the fresh state
      · obtain rfl := arrive_rv hd hB hrun hx hadm ht h
        simp [Op.defined, Upd.eval, Upd.mbStep, MbState.fresh, c1, MbState.txOk] at hdef
      -- an attempt and a wait on `flag` read a state
      · obtain ⟨s, hs⟩ := flag_obj hd hB hrun hx hadm h (by simp) (by simp [Exec.Reads, Exec.acc?, h, Op.reads])
        simp [Exec.rv, h, Op.rv?, Exec.acc?] at hs; subst hs; simp [Op.defined, Cond.eval] at hdef
      · obtain ⟨s, hs⟩ := flag_obj hd hB hrun hx hadm h (by simp) (by simp [Exec.Reads, Exec.acc?, h, Op.reads])
        simp [Exec.rv, h, Op.rv?, Exec.acc?] at hs; subst hs; simp [Op.defined, Cond.eval] at hdef
      -- a load of `slot` returns a number
      · obtain ⟨n, hn'⟩ := slot_num hd hB hrun hx hadm (r := e) (by simp [Exec.Reads, Exec.acc?, h, Op.reads])
          (by simp [Exec.fp, h, Ev.fp])
        simp [Exec.rv, h, Op.rv?, Exec.acc?] at hn'; subst hn'; simp [Op.defined, Val.obj] at hdef
  · obtain ⟨hw, hw', l, hwl, hwl'⟩ := hadm.wf.co_wf w w' hco
    rcases at_loc hd hB hrun hx hwl' with ⟨v, h⟩ | ⟨t, ht, hl', h⟩ | ⟨t, v, -, hl', h⟩ | ⟨t, v, -, hl', h⟩ |
      ⟨t, v, -, hl', h⟩ | ⟨t, -, hl', h⟩ | ⟨t, v, -, hl', h⟩ | ⟨t, rfl, ⟨ins, h⟩ | ⟨u0, h⟩ | ⟨w0, h⟩⟩ |
      ⟨rfl, t, ⟨u, h⟩ | ⟨q₀, w1, h⟩⟩
    · exact hadm.co_cycle hco (hadm.wf.co_init w' w ⟨_, _, h⟩ hw ⟨l, hwl', hwl⟩
        (fun e => by subst e; exact hadm.wf.co_irrefl _ hco))
    all_goals try (simp [Exec.Writes, Exec.acc?, h, Op.writes] at hw'; done)
    all_goals try (simp [Exec.Reads, Exec.acc?, h, Op.reads] at hrw'; done)
    · -- the init: what it overwrites is `flag`'s leftover bytes, or the arrive, coherence-after it
      by_cases hwi : X.IsInit w
      · obtain ⟨l', v, h'⟩ := hwi
        have : l = l' := by simpa [Exec.In, Exec.fp, h'] using hwl
        subst this
        simp [Exec.wv, h', init_sh hd hB hrun hx h' (.inl hl'), Val.obj, Exec.acc?] at hobj
      · obtain ⟨t', ht', h' | ⟨v', h'⟩⟩ := f8_write hd hB hrun hx hw hwi hwl hl' <;>
          obtain rfl := KLaunch.line_th_eq (ht'.trans ht.symm)
        · exact hadm.wf.co_irrefl _ (by rwa [(ev_shape hd hB hrun).acc_unique hx.upTo h' h] at hco)
        · refine hadm.co_cycle hco (hadm.co_of_cause hw' hw ⟨l, hwl', hwl⟩
            (fun e => by subst e; rw [h] at h'; simp at h') (cause_of_po hro h h' (.inl (by norm_num))))
    · -- the store: what it overwrites is `slot`'s leftover bytes or itself
      by_cases hwi : X.IsInit w
      · obtain ⟨l', v, h'⟩ := hwi
        have : l = l' := by simpa [Exec.In, Exec.fp, h'] using hwl
        subst this
        simp [Exec.wv, h', init_sh hd hB hrun hx h' (.inr hl'), Val.obj, Exec.acc?] at hobj
      · obtain ⟨t', -, h'⟩ := s4_write hd hB hrun hx hw hwi hwl hl'
        simp [Exec.wv, h', Val.obj, Exec.acc?] at hobj
  · -- no `.local` byte: every byte is `flag`'s or `slot`'s, shared
    rw [hsp] at hpar
    rcases at_loc hd hB hrun hx hin with ⟨v, h⟩ | ⟨t, -, hl', h⟩ | ⟨t, v, -, hl', h⟩ | ⟨t, v, -, hl', h⟩ |
      ⟨t, v, -, hl', h⟩ | ⟨t, -, hl', h⟩ | ⟨t, v, -, hl', h⟩ | ⟨t, rfl, -⟩ | ⟨rfl, -⟩
    · simp [Exec.strong, Exec.scope?, h, Exec.acc?] at hst
    all_goals try (simp only [f8, s4, List.mem_map] at hl'; obtain ⟨j, -, rfl⟩ := hl')
    all_goals simp [KLaunch.prog, Vars.spaceOf] at hpar

/-- **No Tensor Memory held**: the launch's allocator state is the initial one, all free; no other write writes an
allocator state (an arrival writes a count, `word_rv`, or a barrier's state, `bar_word_rv`; the init and the arrive an
mbarrier's state, `arrive_rv`). -/
theorem no_leak (hadm : X.Admitted) : ¬X.Leak := by
  rintro ⟨w, hwv, -⟩
  have hw := Exec.writes_of_owed hwv
  rcases (ev_shape hd hB hrun).ev_cases hx.upTo (th_units hd hB hrun) w with ⟨l, h⟩ | ⟨t, i, k, j, x, h, hsh⟩
  · simp only [Exec.wv, h, Exec.acc?, Op.mapR] at hwv
    exact Bool.false_ne_true ((KLaunch.init_owed _ _ _).symm.trans hwv)
  · obtain ⟨hw1, hw2, hw3⟩ := env_words (d := d) t
    simp only [Shape, hw1, hw2, hw3] at hsh
    rcases hsh with ⟨-, -, -, -, rfl⟩ | ⟨-, -, -, ins, rfl⟩ | ⟨-, -, -, u0, rfl⟩ | ⟨-, -, -, w0, rfl⟩ |
      ⟨-, -, -, u', rfl⟩ | ⟨-, -, -, q₀, w', rfl⟩ | ⟨-, -, -, -, rfl⟩ | ⟨ht, rfl, rfl, -, v, rfl⟩ |
      ⟨-, -, -, -, v, rfl⟩ | ⟨-, -, -, -, w', rfl⟩ | ⟨-, -, -, -, v, rfl⟩ | rfl
    all_goals try (simp [Exec.wv, h, Exec.acc?, Val.owed] at hwv; done)
    all_goals try (simp [Exec.Writes, Exec.acc?, h, Op.writes] at hw; done)
    · obtain ⟨k, hk⟩ := word_rv hd hB hrun hx hadm ⟨t, rfl⟩ (by simp [Exec.Reads, Exec.acc?, h, Op.reads])
        (not_init_own h) (by simp [Exec.In, Exec.fp, h, Ev.fp])
      simp [Exec.rv, h, Op.rv?, Exec.acc?] at hk; subst hk; simp [Exec.wv, h, Upd.eval, Exec.acc?, Val.owed] at hwv
    · obtain ⟨st, hk, -⟩ := bar_word_rv hd hB hrun hx hadm (by simp [Exec.Reads, Exec.acc?, h, Op.reads])
        (not_init_own h) (by simp [Exec.In, Exec.fp, h, Ev.fp])
      simp [Exec.rv, h, Op.rv?, Exec.acc?] at hk; subst hk
      simp only [Exec.wv, h, Upd.eval, Exec.acc?, Op.mapR] at hwv
      exact Bool.false_ne_true ((Val.owed_getD_bar _ _).symm.trans hwv)
    · obtain rfl := arrive_rv hd hB hrun hx hadm ht h
      simp [Exec.wv, h, Upd.eval, Upd.mbStep, MbState.fresh, c1, MbState.txOk, Exec.acc?] at hwv
      exact Bool.false_ne_true hwv

/-- **The hand-off has no fault**, in every admitted execution of runs of its threads stopped anywhere: no race, no
access outside its CTA's lifetime, no read of leftover contents, no phase window, nothing invalid, no `ld.global.nc`
of written data, no Tensor Memory held. -/
theorem fault_free (hadm : X.Admitted) : ¬X.Faulty :=
  Exec.not_faulty (no_race hd hB hrun hx hadm) (no_leftover hd hB hrun hx hadm) (no_window hd hB hrun hx hadm)
    (valid hd hB hrun hx hadm) (by rintro ⟨_, _, ⟨_, _, _, _, _, h⟩, -⟩; exact no_nc hd hB hrun hx h)
    (hx.noRetryCancel ((KDecoded.is_of decoded hd).noCancel (by simp [body])) hrun)
    (no_lifetime hd hB hrun hx (hx.noCancelIn ((KDecoded.is_of decoded hd).noCancel (by simp [body])) hrun)) (no_leak hd hB hrun hx hadm)

end Exec

section Thm

/-- **Nothing is stuck**, for every launch the contract admits: no run of the launch's threads, with records issued
past failed lines, meeting the instances read off them (`Prog.Met`), leaves a thread where no step is valid
(`¬Prog.Undefined`). Take the stuck lane with the fewest meetings: its meetings' instances hold only the runs' records
(`Prog.Stuck.prefix_meetings`). At the barrier a failed meeting needs an offer at another line, which `Met` excludes
(`Prog.Met.all`); every other line steps for any value its reads return. -/
theorem defined (hℓ : (launch B allocs).Admits d) : ¬((launch B allocs).prog d).Undefined := by
  rintro ⟨runs, hstuck, issued, hb, hmet, -, E, X, hx, hadm⟩
  have hB := (KLaunch.line_shape hℓ).2.2.2
  have hrun : ∀ th, ∃ s, Run (((launch B allocs).prog d).env th) (((launch B allocs).prog d).env th).start
      (runs th) s := fun th => let ⟨s, _, h, _⟩ := hb th; ⟨s, h⟩
  have hpre : ∀ th, runs th <+: issued th := fun th => let ⟨_, tl, _, he, _⟩ := hb th; ⟨tl, he.symm⟩
  -- the lowest stuck lane meets only the runs' records (`Prog.Stuck.prefix_meetings`)
  obtain ⟨th, s, hs, ⟨hxs, hns⟩, hmin⟩ := Prog.Stuck.prefix_meetings (P := (launch B allocs).prog d)
    hstuck hb fun _ _ _ _ h => (Loc.meet.inj h).2.2
  have hAs := (th_annot hd hB th).inv.run hs
  have hins : (Offers.all (fun _ => some ({ site := 3, arg := 0 } : Offer)) (·.site == 3) = true ∧ Offers.all (fun _ => some ({ site := 3, arg := 0 } : Offer)) (·.arg == 0) = true) := by decide
  refine (fun ⟨r, s', hv, _⟩ => hns r s' hv) (th_progress hd hB th (fun _ => .num 0) _ hins (.num 0) (.num 0)
    (.num 0) (.num 0) hAs hxs fun hpc => ?_)
  -- a failed meeting's instance offers line 4 everywhere (`Met`)
  by_contra hf
  obtain ⟨-, hA3⟩ := hAs
  rw [hpc] at hA3
  simp only [ann] at hA3
  obtain ⟨-, -, ⟨hf', -⟩ | ⟨-, i, hi, hrs⟩⟩ := hA3
  · exact hf hf'
  · have hm := ownAt_of_mem (mem_positions (rs := runs th) (i := 3)
      (x := .meet (((launch B allocs).env d th.1 th.2).meet 0) { site := 3, arg := 0 } i)
      (by rw [hrs]; unfold pre; split <;> simp [badRec]))
    have hoff : ∀ t' i' k' j' o y, ownAt issued t' i' k' j' = some (.meet (((launch B allocs).env d th.1 th.2).meet 0) o y) →
        o = { site := 3, arg := 0 } := fun t' i' k' j' o y hy => by
      have hsh := (ev_shape hd hB hrun).shape t' i' k' j' _ ((ownAt_prefix hpre).2 (hmin _ _ _ _ _ _ hm _ _ _ _ _ _ hy) hy)
      simp only [Shape] at hsh
      rcases hsh with ⟨-, -, -, -, h⟩ | ⟨-, -, -, ins, h⟩ | ⟨-, -, -, u0, h⟩ | ⟨-, -, -, w0, h⟩ | ⟨-, -, -, u, h⟩ |
        ⟨-, -, -, q₀, w, h⟩ | ⟨-, -, -, -, h⟩ | ⟨-, -, -, -, v, h⟩ | ⟨-, -, -, -, v, h⟩ | ⟨-, -, -, -, w, h⟩ |
        ⟨-, -, -, -, v, h⟩ | h
      all_goals first | cases h | (simp only [Ev.meet.injEq] at h; obtain ⟨-, rfl, -⟩ := h; rfl)
    have h1 := hmet.all ((ownAt_prefix hpre).1 hm) (p := (·.site == 3)) fun _ _ _ _ _ _ hy => by simp [hoff _ _ _ _ _ _ hy]
    have h2 := hmet.all ((ownAt_prefix hpre).1 hm) (p := (·.arg == 0)) fun _ _ _ _ _ _ hy => by simp [hoff _ _ _ _ _ _ hy]
    rw [h1, h2] at hi; cases hi

/-- **The output**, for every launch the contract admits: in every admitted execution of complete runs, every reader
(`%tid.x ≠ 0`) has a load of `slot` returning thread 0's 1 (`output_of`); with one thread there is no reader. -/
theorem output (hℓ : (launch B allocs).Admits d) {runs : Th B allocs → List (StepOut Loc)}
    (hc : ((launch B allocs).prog d).Complete runs) {E : Type} {X : Exec (ids (Th B allocs) Nat Nat Loc) E}
    (hx : ((launch B allocs).prog d).Executes runs X) (hadm : X.Admitted) (t : Th B allocs) (ht : (t.2 : Nat) ≠ 0) :
    ∃ ld, X.ev ld = .own t (t, 6) 0 (.acc ⟨s4, .read .weak .ret (.num 1)⟩) :=
  output_of hd (KLaunch.line_shape hℓ).2.2.2 (fun th => let ⟨s, g, _⟩ := hc th; ⟨s, g⟩) hx hadm hc ht

/-- **No fault**, for every launch the contract admits: no admitted execution of runs of its threads stopped
anywhere (each thread's run from its start) is faulty (`Exec.Faulty`, `fault_free`). -/
theorem no_fault (hℓ : (launch B allocs).Admits d) {runs : Th B allocs → List (StepOut Loc)}
    (hrun : ∀ th, ∃ s, Run (((launch B allocs).prog d).env th) (((launch B allocs).prog d).env th).start (runs th) s)
    {E : Type} {X : Exec (ids (Th B allocs) Nat Nat Loc) E} (hx : ((launch B allocs).prog d).Executes runs X)
    (hadm : X.Admitted) : ¬X.Faulty :=
  fault_free hd (KLaunch.line_shape hℓ).2.2.2 hrun hx hadm


end Thm

end Launch

end Lachesis.MbHandoff
