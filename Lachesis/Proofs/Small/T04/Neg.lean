import Proofs.Small.T04.Kernel
import Proofs.Kit.Finish

/-!
# `kernels/t04-bar-tree-reduce.neg.ptx`, the tree reduction's broken copy, stalls

The copy is `Proofs/Small/T04/Kernel.lean`'s kernel with the loop's `bar.sync 0` inside the add's branch: a thread at or above the
stride skips the add and the barrier with it (`@%p3 bra $L__BB0_5`), so its code is `T04.body` with that one jump
landing past the barrier (`bodyNeg_eq`). Decoded from the text (`native_decide` of `checkText`), it is judged bad on
one launch the contract admits (`admits`): one CTA of 2 threads, one warp (`KLaunch.line 1 2 8 [4096, 4096, 0] [A0]`),
both pointers at a 4-byte allocation `A0` and the count 0, so neither thread loads an input element.

At that launch the stride is 1: thread 0 adds slot 1 to slot 0 and meets at the loop's barrier, while thread 1 skips it,
leaves the loop and exits. An exit arrives nowhere (D-EX at `Step.syncEvs`), so thread 0 waits at warp 0's second word
of `bar.sync 0` for its warp's 2 arrivals forever (`stall`). Its runs are complete, both threads to their exits, thread
0 past its barrier step with any values (`recs`, each record the model's `step` on its line: `run0`, `run1`), and the
execution of them, `Real.X`, hangs (`Exec.HangAt`) with the events after the wait not done (`DN`). The stall's execution,
`Real.On` of the events done at the rank `rkN`, performs them and is admitted (`h_admitted`); the wait's failing value,
1 arrival of 2, is read from its own word, where thread 0's arrival is the coherence-last write (`hang`,
`Real.waits_fail`).

This hang is the model's, not a GPU's: PTX and the machines release a barrier that waits only for exited threads
(S:26588, S:26702–26706, `hardware/index/collectives-exit.md`), where D-EX, a ruling, has an exit release nothing. By PTX's
text the copy is undefined all the same: `bar.sync` is `barrier.sync.aligned` (S:26755), and this one sits under a
condition the CTA's threads evaluate differently (S:26734–26737).

Not claimed: `G.Admitted` of the hanging execution (no execution of runs with this wait is admitted: `Exec.WaitsSatisfied`
asks each blocking read to answer); a race (none is expected at this launch, since thread 1's one store, to its slot,
precedes the first barrier, which both threads meet, but none is ruled out here); a stall at any other launch. The text
is read with `include_str`, as `Proofs/Small/T04/Kernel.lean` reads the kernel's.
-/

namespace Lachesis.T04Neg

open Lachesis Lachesis.Exec Lachesis.T04
open Lachesis.Front hiding ld st

set_option linter.unusedSectionVars false

/-- The copy's text. -/
def textNeg : String := include_str "../../../../kernels/t04-bar-tree-reduce.neg.ptx"

/-- The copy's body: `T04.body` with the loop's skip (line 23, `@%p3 bra`) landing past the loop's
`bar.sync 0` (line 31) instead of on it (line 30; `bodyNeg_eq`). -/
def bodyNeg : List (Guard Reg × Instr Reg) :=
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
   (some (20, true), .bra 31),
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

/-- The copy differs from the kernel in one line: the loop's skip. -/
theorem bodyNeg_eq : bodyNeg = body.set 23 (some (20, true), .bra 31) := rfl

/-- **The decode, from the copy's text**: its body, the initial `%ntid.x`, `%ctaid.x` and `%tid.x`, the kernel's
parameters. -/
theorem decodedNeg : checkText textNeg bodyNeg [.ntid .x, .ctaid .x, .tid .x] params = true := by native_decide

/-- The shared array `s`, as in the kernel's decode: the `.extern .shared` array, its bytes the launch's. -/
theorem decodedNeg_s : (decodeKernelText textNeg).toOption.map (fun d =>
    (d.ext, (d.V.vars.filter (·.space == .shared)).map fun v => (v.name, v.size, v.align, v.base))) =
    some (some "s", [("s", 0, 16, 1024)]) := by native_decide

/-! ## The launch: one CTA of 2 threads, count 0 -/

/-- The output's allocation: 4 bytes at 4096, each holding 0. -/
def A0 : Alloc := { base := 4096, size := 4, init := fun _ => some 0 }

/-- One CTA of 2 threads (one warp), 8 bytes of dynamic shared memory (a slot for each thread), the input and output
pointers 4096 (`A0`), the count 0: no thread loads an input element. -/
abbrev launch : KLaunch := KLaunch.line 1 2 8 [4096, 4096, 0] [A0]

/-- The launch's threads. -/
abbrev Th : Type := Fin launch.nctas × Fin launch.nthreads

/-- The output word. -/
def word : List Loc := (List.range 4).map fun j => .heap 0 j

section Launch

variable {d : KDecoded} (hD : d.Is bodyNeg [.ntid .x, .ctaid .x, .tid .x] params)
include hD

/-- **The contract admits the launch**: one CTA of 2 threads, each argument within its parameter's bytes, the one
allocation below `2^64`, no declared variable at its bytes, and no tensor map. -/
theorem admits (hdirs : d.dirs = []) : launch.Admits d := by
  refine ⟨by simp [KLaunch.line], by simp [KLaunch.line], by simp [KLaunch.line, hD.params, params], fun q n h => ?_,
    by simp [KLaunch.line, A0], fun k k' A A' hk hk' hne => ?_, fun A hA c' t' n h1 h2 => ?_,
    by simp [KLaunch.line], by simp [KLaunch.line], KLaunch.single rfl hD.peers (by rw [hdirs]; decide)⟩
  · simp only [hD.params, params, KLaunch.line, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> norm_num
  · rcases k with _ | k <;> rcases k' with _ | k' <;> simp_all [KLaunch.line]
  · simp only [KLaunch.line, List.mem_singleton] at hA
    subst hA
    simp only [A0] at h1 h2
    rw [hD.locateIn_eq (.inl rfl) (by rfl), ite_eq_right (by simp only [sharedGeneric]; omega)]

/-- The output word's bytes, in every thread. -/
theorem bytes_word (c' t : Nat) : (launch.env d c' t).bytes (.sp .global) 4 4 4096 = some word := by
  simp [Env.bytes, KLaunch.env, Front.threadEnv, KLaunch.locate, hD.locateIn_global, KLaunch.allocLoc,
    KLaunch.line, A0, word, List.range_succ]

end Launch

/-- **Slot `u` of CTA `c`'s array `s`**, as each of the copy's threads addresses it (`T04.bytes_slot`'s proof, on the
copy's decode). -/
theorem bytes_slot {d : KDecoded} (hd : decodeKernelText textNeg = .ok d) (ℓ : KLaunch) (single : ℓ.cluster = (1, 1, 1))
    (c t : Nat) {u : Nat}
    (hu : 4 * u + 4 ≤ ℓ.dyn) (hw : u < 1024) : (ℓ.env d c t).bytes (.sp .shared) 4 4 (1024 + 4 * u) = some (slot c u) := by
  have h := decodedNeg_s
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
    simp only [KLaunch.env, Front.threadEnv, KLaunch.locate, KLaunch.clusters, single, Vars.locateIn,
      Nat.div_eq_of_lt hw, Nat.mod_eq_of_lt hw, Clusters.rank_one, ite_true, Vars.locate, hvs]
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

/-! ## A run, step by step -/

section Forward

variable {R L : Type} [DecidableEq R] {env : Env R L} {s : TState R}

/-- A run of no step from an exited state. -/
theorem fwd_nil (h : Exited env s) : ∃ sf, Run env s [] sf ∧ Exited env sf := ⟨s, rfl, h⟩

end Forward

/-! ## The runs -/

/-- The parameters' reads: the pointers 4096, the count 0. -/
def pre0 : List (StepOut Loc) := pre (.num 4096) (.num 4096) (.num 0)

/-- Warp 0's instance at line 18: both lanes offer it. -/
def ins0 : Offers := KLaunch.lineIns 18 2 0
/-- Warp 0's instance at line 30: lane 0 alone offers it, lane 1 never reaching it. -/
def ins1 : Offers := fun q => if q.val = 0 then some { site := 30, arg := 0 } else none

/-- Thread `t`'s first barrier: thread 0 arrives first at its warp's word and at the CTA's word (phase 0, no arrival;
thread 1 then finds thread 0's weight 31 of the count 32), and each wait reads both arrivals: the warp's two, the CTA's
phase 0 completed. -/
def bar0 (env : Env Reg Loc) (t : Nat) : StepOut Loc :=
  barRec env 0 18 ins0 (.arrived t) (.arrived 2) (.bar ⟨[], 31 * t, (0, none), 0⟩) (.bar ⟨[0], 0, (0, none), 0⟩)
/-- Thread 0's second barrier: it arrives alone at its warp's word; the waits never return, so what they read is any
value (here its own arrival at the warp's word, and phase 1 at the CTA's word). -/
def bar1 (env : Env Reg Loc) : StepOut Loc := barRec env 1 30 ins1 (.arrived 0) (.arrived 1) (.bar ⟨[0], 0, (0, none), 0⟩) (.bar ⟨[0, 0], 0, (0, none), 0⟩)

/-- Thread 0's sum of its slot and slot 1, both 0: `add.rn.f32`'s value. -/
def fsum : Nat := (AluOp.flt .add Float.f32 1 .rn false false).apply [0, 0]

theorem fsum_gives : (AluOp.flt .add Float.f32 1 .rn false false).gives [0, 0] fsum = true :=
  AluOp.gives_f32_apply _ _ _ _ _

/-- **The runs**: each thread reads the pointers 4096 and the count 0, skips the input's load, stores 0 to its slot
and meets at the first barrier (`bar0`); then the stride is 1: thread 0 adds slot 1 to its slot, meets at the loop's
barrier (`bar1`), and, past it with any values, halves the stride to 0, leaves the loop, loads slot 0 and stores it
to the output word; thread 1 skips the add and the barrier with it, halves the stride, leaves the loop and exits. -/
def recs (env : Env Reg Loc) (t : Nat) : List (StepOut Loc) :=
  pre0 ++ [e, e, e, st (slot 0 t) 0, bar0 env t, e, e, e, e, e] ++
    if t = 0 then
      [e, e, ld (slot 0 0) (.num 0), ld (slot 0 1) (.num 0), e, st (slot 0 0) fsum, bar1 env, e, e, e, e, e,
        ld (slot 0 0) (.num 0), e, e, e, st word 0, ex]
    else [e, e, e, e, e, ex]

/-- Threads 0 and 1. -/
def i0 : Fin launch.nthreads := ⟨0, by decide⟩
def i1 : Fin launch.nthreads := ⟨1, by decide⟩

set_option hygiene false in
/-- The state's line, read off the code `hcode`, and the next state computed. -/
local macro "fline" : tactic => `(tactic| (
  refine Run.fwd hcode ?_
  simp only [TState.adv, TState.set, Env.start, hen, List.map_cons, List.map_nil, List.cons_append,
    List.nil_append, List.getElem?_cons_succ, List.getElem?_cons_zero, bodyNeg]))

set_option hygiene false in
/-- The model's step on the line. -/
local macro "fdo" : tactic => `(tactic| (
  simp (config := { decide := true }) [step, Guard.eval, Instr.step, loadStep, meetStep, Env.elems_one,
    List.length_eq_one_iff, Option.bind_eq_some_iff, Option.map_eq_some_iff,
    TState.num, TState.val, AluOp.arity, AluOp.gives, AluOp.unspec, Option.isSome_iff_exists, e, ld, st, ex, hp0, hp1,
    hp2, hiN, hiC, hiT, hw, hs0, hs1, hg, Loaded, AluOp.apply, ofInt, product, Instr.mask, full, MeetOk, ArgOk, hb, hi0, hi1, ha0, ha1, barRec, bar0, bar1,
    syncEvs, barEvs, meetEv, TState.barId, Env.barCount]))

/-- **One step of a run**: the line, the model's step on it, the choice the step takes from outside the thread its
only value. -/
local macro "fstep" : tactic => `(tactic| (fline; fdo))
/-- One step of a run taking the choice `w`. -/
local macro "fstepw " w:term : tactic => `(tactic| (fline; refine ⟨$w, ?_⟩; fdo))

section Runs

variable {d : KDecoded} (hd : decodeKernelText textNeg = .ok d)
include hd

set_option maxHeartbeats 4000000 in
/-- Thread 0's run is complete. -/
theorem run0 : ∃ sf, Run (launch.env d 0 0) (launch.env d 0 0).start (recs (launch.env d 0 0) 0) sf ∧
    Exited (launch.env d 0 0) sf := by
  have hD := KDecoded.is_of decodedNeg hd
  have hcode := (KLaunch.kenv launch d 0 0).code_is hD
  have hinit := (KLaunch.kenv launch d 0 0).initial_is hD
  have hiN : (launch.env d 0 0).initial 0 = some 2 := by rw [hinit] <;> rfl
  have hiC : (launch.env d 0 0).initial 1 = some 0 := by rw [hinit] <;> rfl
  have hiT : (launch.env d 0 0).initial 2 = some 0 := by rw [hinit] <;> rfl
  have hp0 : (launch.env d 0 0).bytes (.sp .param) 8 8 262144 = some p0 :=
    (KLaunch.kenv launch d 0 0).bytes_is hD (q := params[0]) (by simp [params])
  have hp1 : (launch.env d 0 0).bytes (.sp .param) 8 8 524288 = some p1 :=
    (KLaunch.kenv launch d 0 0).bytes_is hD (q := params[1]) (by simp [params])
  have hp2 : (launch.env d 0 0).bytes (.sp .param) 4 4 786432 = some p2 :=
    (KLaunch.kenv launch d 0 0).bytes_is hD (q := params[2]) (by simp [params])
  have hs0 := bytes_slot hd launch rfl 0 0 (u := 0) (by decide) (by decide)
  have hs1 := bytes_slot hd launch rfl 0 0 (u := 1) (by decide) (by decide)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd] at hs0 hs1
  have hg := bytes_word hD 0 0
  have hw : (launch.env d 0 0).window = 0 := by simp [KLaunch.env, Front.threadEnv]
  have hen : (launch.env d 0 0).entry = 0 := rfl
  have hb : full.testBit (launch.env d 0 0).lane.val = true := by
    simp only [full, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]; exact (launch.env d 0 0).lane.isLt
  have hi0 : ins0.all (·.site == 18) = true := KLaunch.lineIns_all 18 2 0
  have hi1 : ins1.all (·.site == 30) = true := by decide
  have ha0 : ins0.all (·.arg == 0) = true := KLaunch.lineIns_args 18 2 0
  have ha1 : ins1.all (·.arg == 0) = true := by decide
  simp only [recs, pre0, pre, List.cons_append, List.nil_append]
  fstepw [(.num 4096, 4096)]
  fstepw [(.num 4096, 4096)]
  fstepw [(.num 0, 0)]
  iterate 11 fstep
  fstepw ((ins0, .arrived 0, .arrived 2), .bar ⟨[], 0, (0, none), 0⟩, .bar ⟨[0], 0, (0, none), 0⟩)
  iterate 7 fstep
  fstepw [(.num 0, 0)]
  fstepw [(.num 0, 0)]
  fline
  refine ⟨fsum, ?_⟩
  simp (config := { decide := true }) [step, Guard.eval, Instr.step, TState.num,
    TState.val, fsum_gives]
  fstep
  fstepw ((ins1, .arrived 0, .arrived 1), .bar ⟨[0], 0, (0, none), 0⟩, .bar ⟨[0, 0], 0, (0, none), 0⟩)
  iterate 5 fstep
  fstepw [(.num 0, 0)]
  iterate 5 fstep
  exact fwd_nil (by simp [Exited, hcode, bodyNeg])

set_option maxHeartbeats 4000000 in
/-- Thread 1's run is complete. -/
theorem run1 : ∃ sf, Run (launch.env d 0 1) (launch.env d 0 1).start (recs (launch.env d 0 1) 1) sf ∧
    Exited (launch.env d 0 1) sf := by
  have hD := KDecoded.is_of decodedNeg hd
  have hcode := (KLaunch.kenv launch d 0 1).code_is hD
  have hinit := (KLaunch.kenv launch d 0 1).initial_is hD
  have hiN : (launch.env d 0 1).initial 0 = some 2 := by rw [hinit] <;> rfl
  have hiC : (launch.env d 0 1).initial 1 = some 0 := by rw [hinit] <;> rfl
  have hiT : (launch.env d 0 1).initial 2 = some 1 := by rw [hinit] <;> rfl
  have hp0 : (launch.env d 0 1).bytes (.sp .param) 8 8 262144 = some p0 :=
    (KLaunch.kenv launch d 0 1).bytes_is hD (q := params[0]) (by simp [params])
  have hp1 : (launch.env d 0 1).bytes (.sp .param) 8 8 524288 = some p1 :=
    (KLaunch.kenv launch d 0 1).bytes_is hD (q := params[1]) (by simp [params])
  have hp2 : (launch.env d 0 1).bytes (.sp .param) 4 4 786432 = some p2 :=
    (KLaunch.kenv launch d 0 1).bytes_is hD (q := params[2]) (by simp [params])
  have hs0 := bytes_slot hd launch rfl 0 1 (u := 0) (by decide) (by decide)
  have hs1 := bytes_slot hd launch rfl 0 1 (u := 1) (by decide) (by decide)
  simp only [Nat.mul_zero, Nat.add_zero, Nat.reduceMul, Nat.reduceAdd] at hs0 hs1
  have hg := bytes_word hD 0 1
  have hw : (launch.env d 0 1).window = 0 := by simp [KLaunch.env, Front.threadEnv]
  have hen : (launch.env d 0 1).entry = 0 := rfl
  have hb : full.testBit (launch.env d 0 1).lane.val = true := by
    simp only [full, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]; exact (launch.env d 0 1).lane.isLt
  have hi0 : ins0.all (·.site == 18) = true := KLaunch.lineIns_all 18 2 0
  have hi1 : ins1.all (·.site == 30) = true := by decide
  have ha0 : ins0.all (·.arg == 0) = true := KLaunch.lineIns_args 18 2 0
  have ha1 : ins1.all (·.arg == 0) = true := by decide
  simp only [recs, pre0, pre, List.cons_append, List.nil_append, ite_eq_right (show (1 : Nat) ≠ 0 by decide)]
  fstepw [(.num 4096, 4096)]
  fstepw [(.num 4096, 4096)]
  fstepw [(.num 0, 0)]
  iterate 11 fstep
  fstepw ((ins0, .arrived 1, .arrived 2), .bar ⟨[], 31, (0, none), 0⟩, .bar ⟨[0], 0, (0, none), 0⟩)
  iterate 11 fstep
  exact fwd_nil (by simp [Exited, hcode, bodyNeg])

end Runs

/-! ## The events -/

/-- Warp 0's words of `bar.sync 0`'s instances 0 and 1, and CTA 0's word of barrier 0. -/
def W0 : Loc := .meet 0 0 0
def W1 : Loc := .meet 0 0 1
def RW : Loc := .bar 0 0

/-- Thread `t`'s events by position (record, stage, index), at warp 0's words `w0`, `w1`, the CTA's word `r`, `p`
participants in the warp, the CTA's count `n` and the thread's weight `wt`. -/
def evsL (w0 w1 r : Loc) (p n wt t : Nat) : List (Nat × Nat × Nat × Ev Loc) :=
  [(0, 0, 0, .acc ⟨p0, .read .weak .ret (.num 4096)⟩), (1, 0, 0, .acc ⟨p1, .read .weak .ret (.num 4096)⟩),
   (2, 0, 0, .acc ⟨p2, .read .weak .ret (.num 0)⟩), (13, 0, 0, .acc ⟨(slot 0 t), .write .weak (0 % 2 ^ 32)⟩),
   (14, 0, 0, .meet w0 { site := 18, arg := 0 } ins0),
   (14, 0, 1, .acc ⟨[w0], .rmw .weak .rendezvousArrive none (.arrived t)⟩),
   (14, 1, 0, .acc ⟨[w0], .read .weak (.wait (.reached p)) (.arrived 2)⟩),
   (14, 2, 0, .acc ⟨[r], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 n wt) none (.bar ⟨[], 31 * t, (0, none), 0⟩)⟩),
   (14, 3, 0, .acc ⟨[r], .read (.strong .acquire .cta) (.wait (.past 0)) (.bar ⟨[0], 0, (0, none), 0⟩)⟩)] ++
  if t = 0 then
    [(22, 0, 0, .acc ⟨(slot 0 0), .read .weak .ret (.num 0)⟩), (23, 0, 0, .acc ⟨(slot 0 1), .read .weak .ret (.num 0)⟩),
     (25, 0, 0, .acc ⟨(slot 0 0), .write .weak (fsum % 2 ^ 32)⟩),
     (26, 0, 0, .meet w1 { site := 30, arg := 0 } ins1),
     (26, 0, 1, .acc ⟨[w1], .rmw .weak .rendezvousArrive none (.arrived 0)⟩),
     (26, 1, 0, .acc ⟨[w1], .read .weak (.wait (.reached p)) (.arrived 1)⟩),
     (26, 2, 0, .acc ⟨[r], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 n wt) none (.bar ⟨[0], 0, (0, none), 0⟩)⟩),
     (26, 3, 0, .acc ⟨[r], .read (.strong .acquire .cta) (.wait (.past 1)) (.bar ⟨[0, 0], 0, (0, none), 0⟩)⟩),
     (32, 0, 0, .acc ⟨(slot 0 0), .read .weak .ret (.num 0)⟩), (36, 0, 0, .acc ⟨word, .write .weak (0 % 2 ^ 32)⟩),
     (37, 0, 0, .exit)]
  else [(25, 0, 0, .exit)]

/-- Thread `t`'s events at the launch. -/
abbrev evs (t : Nat) : List (Nat × Nat × Nat × Ev Loc) := evsL W0 W1 RW 2 32 (if t = 0 then 31 else 1) t

theorem pos_env (env : Env Reg Loc) {t : Nat} (ht : t < 2) : positions (recs env t) =
    evsL (env.meet 0) (env.meet 1) (env.bar 0) (env.peers) env.ctaSize
      (weight env) t := by
  interval_cases t <;> rfl

theorem pos_eq (d : KDecoded) {t : Nat} (ht : t < 2) : positions (recs (launch.env d 0 t) t) = evs t := by
  rw [pos_env _ ht]
  have hp : (launch.env d 0 t).peers = 2 := by
    have := KLaunch.line_peers (d := d) (G := 1) (B := 2) (D := 8) (args := [4096, 4096, 0]) (allocs := [A0]) 0 ⟨t, ht⟩
    simp only at this; rw [this]; interval_cases t <;> rfl
  have hwt : weight (launch.env d 0 t) = if t = 0 then 31 else 1 := by
    have := KLaunch.line_weight (d := d) (G := 1) (B := 2) (D := 8) (args := [4096, 4096, 0]) (allocs := [A0]) 0 ⟨t, ht⟩
    simp only at this; rw [this]; interval_cases t <;> rfl
  have h0 : t / 32 = 0 := by omega
  rw [hp, hwt]
  simp only [KLaunch.env, Front.threadEnv, h0]
  rfl

/-- The events' positions are bounded: record at most 37, stage at most 3, index at most 1. -/
theorem evs_bounds {t i k j : Nat} {x : Ev Loc} (ht : t < 2) (h : (i, k, j, x) ∈ evs t) : i ≤ 37 ∧ k ≤ 3 ∧ j ≤ 1 := by
  have key : ∀ y ∈ evs t, y.1 ≤ 37 ∧ y.2.1 ≤ 3 ∧ y.2.2.1 ≤ 1 := by interval_cases t <;> decide
  exact key _ h

/-- The events done at the stall: the initial values, thread 1's, and thread 0's before its second barrier's wait (its
meeting and arrival at warp 0's second word). -/
def DN : Name Th Loc → Prop
  | .init _ => True
  | .own t i k _ => (t.2 : Nat) = 1 ∨ i < 26 ∨ (i = 26 ∧ k = 0)
  | .unit .. => False

/-- The stall's rank: by position, a thread's index breaking ties (thread 0 arrives first at each word). -/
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

/-- A thread of the launch: thread 0 or 1. -/
theorem th_lt (t : Th) : (t.2 : Nat) < 2 := KLaunch.tid_lt t.2

/-- A thread's event, by thread: a fact of each of thread 0's events and of each of thread 1's gives one of every
thread's. -/
theorem evs_cases {t : Th} {i k j : Nat} {y : Ev Loc} (hp : (i, k, j, y) ∈ evs t.2) {P : Prop}
    (h0 : (t.2 : Nat) = 0 → (i, k, j, y) ∈ evs 0 → P) (h1 : (t.2 : Nat) = 1 → (i, k, j, y) ∈ evs 1 → P) : P := by
  rcases (by have := th_lt t; omega : (t.2 : Nat) = 0 ∨ (t.2 : Nat) = 1) with h | h
  · exact h0 h (h ▸ hp)
  · exact h1 h (h ▸ hp)

section Stall

variable {d : KDecoded} {runs : Th → List (StepOut Loc)}

set_option quotPrecheck false in
/-- **The stall's execution**: the events done (`Real.On`), each byte read from the write of it ranked last before the
read. -/
local notation "𝔻" => Real.On (launch.prog d) runs (Subtype.val : Sub runs → Real.Node runs) (rk runs)

variable (hr : ∀ th : Th, runs th = recs (launch.env d 0 th.2) th.2)
include hr

/-- The runs start no unit. -/
theorem units : ∀ t, ∀ r ∈ runs t, r.unit = [] := by
  intro t
  rw [hr t]
  unfold recs
  split_ifs <;> simp [pre0, pre, e, ld, st, ex, bar0, bar1, barRec]

/-- **What an event is**: an initial value, or a thread's event at its position. -/
theorem node_pos (e : Real.Node runs) :
    (∃ l, e.1 = .init l ∧ (Real.X (launch.prog d) runs).ev e = .init l (launch.init d l)) ∨
    ∃ t i k j x, e.1 = .own t i k j ∧ (Real.X (launch.prog d) runs).ev e = .own t (t, i) k x ∧
      (i, k, j, x) ∈ evs t.2 := by
  obtain ⟨n, hn⟩ := e
  rcases n with l | ⟨t, i, k, j⟩ | ⟨t, i, j⟩
  · exact .inl ⟨l, rfl, rfl⟩
  · obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hn
    have hm := ownAt_mem hx
    rw [hr t, pos_eq d (th_lt t)] at hm
    exact .inr ⟨t, i, k, j, x, rfl, Real.ev_own hn hx, hm⟩
  · exact absurd hn (Real.not_unit (units hr))

/-- **What an event done is**: an initial value, or a thread's event at its position, done. -/
theorem sub_pos (x : Sub runs) :
    (∃ l, x.1.1 = .init l ∧ (𝔻).ev x = .init l (launch.init d l)) ∨
    ∃ t i k j y, x.1.1 = .own t i k j ∧ (𝔻).ev x = .own t (t, i) k y ∧ (i, k, j, y) ∈ evs t.2 ∧
      ((t.2 : Nat) = 1 ∨ i < 26 ∨ (i = 26 ∧ k = 0)) := by
  obtain ⟨⟨n, hn⟩, hD⟩ := x
  rcases n with l | ⟨t, i, k, j⟩ | ⟨t, i, j⟩
  · exact .inl ⟨l, rfl, rfl⟩
  · obtain ⟨y, hy⟩ := Option.isSome_iff_exists.1 hn
    have hm := ownAt_mem hy
    rw [hr t, pos_eq d (th_lt t)] at hm
    exact .inr ⟨t, i, k, j, y, rfl, Real.On.ev_own rfl hy, hm, hD⟩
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
    obtain ⟨hi1, hk1, hj1⟩ := evs_bounds (th_lt ta) hpa
    obtain ⟨hi2, hk2, hj2⟩ := evs_bounds (th_lt tb) hpb
    have ht1 := th_lt ta
    have ht2 := th_lt tb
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

/-- Program order raises the stall's rank. -/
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
  obtain ⟨-, hk1, hj1⟩ := evs_bounds (th_lt _) hpa
  obtain ⟨-, hk2, hj2⟩ := evs_bounds (th_lt _) hpb
  simp only [rk, hna, hnb, rkN]
  omega

/-- The stall's writes at a location: its initial value; a thread's store of 0 to its slot (record 13); thread 0's
store of the sum to slot 0 (record 25); a thread's arrival at warp 0's first word (record 14, stage 0) and at the
CTA's word (stage 2), thread 0 short of the count, thread 1 completing phase 0; thread 0's arrival at warp 0's second
word (record 26), the first. -/
theorem sub_writes {w : Sub runs} {l : Loc} (hw : (𝔻).Writes w) (hl : (𝔻).In w l) :
    (w.1.1 = .init l ∧ (𝔻).wv w = launch.init d l) ∨
    ∃ t : Th, (w.1.1 = .own t 13 0 0 ∧ l ∈ slot 0 t.2 ∧ (𝔻).wv w = .num 0) ∨
      ((t.2 : Nat) = 0 ∧ w.1.1 = .own t 25 0 0 ∧ l ∈ slot 0 0) ∨
      (w.1.1 = .own t 14 0 1 ∧ l = W0 ∧ (𝔻).wv w = .arrived (t.2 + 1)) ∨
      (w.1.1 = .own t 14 2 0 ∧ l = RW ∧ (𝔻).wv w = .bar (if (t.2 : Nat) = 0 then ⟨[], 31, (0, none), 0⟩ else ⟨[0], 0, (0, none), 0⟩)) ∨
      ((t.2 : Nat) = 0 ∧ w.1.1 = .own t 26 0 1 ∧ l = W1 ∧ (𝔻).wv w = .arrived 1) := by
  rcases sub_pos hr w with ⟨l', hn, he⟩ | ⟨t, i, k, j, y, hn, he, hp, hD⟩
  · have : l = l' := by simpa [Exec.In, Exec.fp, Ev.fp, he] using hl
    subst this
    exact .inl ⟨hn, by simp [Exec.wv, he, Exec.acc?]⟩
  right; refine ⟨t, ?_⟩
  refine evs_cases hp (fun h0 hp => ?_) (fun h0 hp => ?_) <;>
    simp only [evs, evsL, List.cons_append, List.nil_append, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
      or_false, ↓reduceIte, Nat.one_ne_zero] at hp <;>
    casesm* _ ∨ _, _ ∧ _ <;> subst_vars
  all_goals try first | (exfalso; simp [Exec.Writes, Exec.acc?, he, Op.writes] at hw; done) | (exfalso; omega)
  all_goals simp only [Exec.In, Exec.fp, he, Ev.fp, List.mem_singleton] at hl
  all_goals simp [hn, hl, Exec.wv, he, Upd.eval, BarState.arrive, h0, Exec.acc?]

/-- A thread's event at a position its list holds is the runs' there. -/
theorem own_evs {t : Th} {i k j : Nat} {x : Ev Loc} (h : (i, k, j, x) ∈ evs t.2) : ownAt runs t i k j = some x :=
  ownAt_of_mem (by rw [hr t, pos_eq d (th_lt t)]; exact h)

omit hr in
/-- A read returns the object state of the write of its byte ranked last before it. -/
theorem returns_h {r w₀ : Sub runs} {l₀ : Loc} (hrd : (𝔻).Reads r) (hi : ¬(𝔻).IsInit r)
    (hl : (𝔻).In r l₀) (hw : (𝔻).Writes w₀) (hwl : (𝔻).In w₀ l₀) (hlt : rk runs w₀ < rk runs r)
    (hlast : ∀ w', (𝔻).Writes w' → (𝔻).In w' l₀ → rk runs w' < rk runs r → rk runs w' ≤ rk runs w₀)
    (ho : ((𝔻).wv w₀).obj = true) (hv : (𝔻).rv r = (𝔻).wv w₀) :
    (𝔻).Returns (fun w l => (𝔻).rf w l r) ((𝔻).fp r) ((𝔻).rv r) := by
  rw [hv]; exact Real.returns_obj (l₀ := l₀) ⟨hrd, hi, hl, hw, hwl, hlt, hlast⟩ ho

/-- A read's source of byte `l` is the write of `l` ranked last before it. -/
theorem src_eq {r w w₀ : Sub runs} {l : Loc} (hrf : (𝔻).rf w l r) (hw₀ : (𝔻).Writes w₀) (hl₀ : (𝔻).In w₀ l)
    (hlt : rk runs w₀ < rk runs r)
    (hmax : ∀ w', (𝔻).Writes w' → (𝔻).In w' l → rk runs w' < rk runs r → rk runs w' ≤ rk runs w₀) : w = w₀ := by
  obtain ⟨-, -, -, hw, hwl, hwr, hlast⟩ := hrf
  have h1 := hlast w₀ hw₀ hl₀ hlt
  have h2 := hmax w hw hwl hwr
  by_contra hne
  exact h_ne hr w w₀ ⟨l, hwl, hl₀⟩ hne (by omega)

omit hr in
/-- Thread 0 of the launch. -/
def T0 : Th := (⟨0, by decide⟩, i0)
omit hr in
/-- Thread 1 of the launch. -/
def T1 : Th := (⟨0, by decide⟩, i1)

omit hr in
theorem th_eq0 {t : Th} (h : (t.2 : Nat) = 0) : t = T0 := KLaunch.line_th_eq h
omit hr in
theorem th_eq1 {t : Th} (h : (t.2 : Nat) = 1) : t = T1 := KLaunch.line_th_eq h

omit hr in
/-- An initial value, done. -/
theorem init_ev (l : Loc) : (𝔻).ev (⟨⟨.init l, trivial⟩, trivial⟩ : Sub runs) = .init l (launch.init d l) := rfl

omit hr in
/-- The sources ranked last: a thread's event done at a position its list holds. -/
def mkS (t : Th) (i k j : Nat) (h : (ownAt runs t i k j).isSome) (hD : DN (.own t i k j)) : Sub runs :=
  ⟨⟨.own t i k j, h⟩, hD⟩

/-- A thread's event at a position its list holds is there, done or not. -/
theorem good_evs {t : Th} {i k j : Nat} {x : Ev Loc} (h : (i, k, j, x) ∈ evs t.2) : (ownAt runs t i k j).isSome := by
  rw [own_evs hr h]; rfl

/-- The event `mkS` names is the runs' there. -/
theorem mkS_ev {t : Th} {i k j : Nat} {x : Ev Loc} (h : (i, k, j, x) ∈ evs t.2) (hD : DN (.own t i k j)) :
    (𝔻).ev (mkS t i k j (good_evs hr h) hD) = .own t (t, i) k x := Real.On.ev_own rfl (own_evs hr h)

omit hr in
/-- The warp's words start at no arrival. -/
theorem init_word {l : Loc} (h : l = W0 ∨ l = W1) : launch.init d l = .arrived 0 := by
  rcases h with rfl | rfl <;> rfl

omit hr in
/-- The CTA's word starts at phase 0, no arrival. -/
theorem init_rw : launch.init d RW = .bar ⟨[], 0, (0, none), 0⟩ := rfl

omit hr in
/-- Two slots share a byte only if they are one. -/
theorem slot_inj {l : Loc} {u u' : Nat} (h : l ∈ slot 0 u) (h' : l ∈ slot 0 u') : u = u' := by
  simp only [slot, List.mem_map, List.mem_range] at h h'
  obtain ⟨j, hj, rfl⟩ := h
  obtain ⟨j', hj', h⟩ := h'
  simp only [Loc.byte.injEq, true_and] at h
  omega

/-- A read of a parameter's bytes `fp`, holding the number `a` (`hinit`), returns `a`: no thread writes them. -/
theorem ret_param {r : Sub runs} {fp : List Loc} {a : Nat} (hfp : (𝔻).fp r = fp) (hrv : (𝔻).rv r = .num a)
    (hinit : ∀ j l, fp[j]? = some l → launch.init d l = .num (a / 256 ^ j % 256)) (hnd : fp.Nodup)
    (hab : a < 2 ^ (8 * fp.length)) (hloc : ∀ l ∈ fp, l ∉ slot 0 0 ∧ l ∉ slot 0 1 ∧ l ≠ W0 ∧ l ≠ RW ∧ l ≠ W1) :
    (𝔻).Returns (fun w l => (𝔻).rf w l r) ((𝔻).fp r) ((𝔻).rv r) := by
  rw [hfp, hrv]
  refine returns_inits (fun w l hrf => ?_) (fun i i' l h h' => ?_) hab
    (fun l hl => by obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hl; exact (init_num_bits _ d (hinit j l hj) :))
  · obtain ⟨-, -, hl, hw, hwl, -, -⟩ := hrf
    have hlf : l ∈ fp := by rw [← hfp]; exact hl
    obtain ⟨h1, h2, h3, h4, h5⟩ := hloc l hlf
    rcases sub_writes hr hw hwl with ⟨hn', -⟩ |
      ⟨t'', ⟨-, hl', -⟩ | ⟨-, -, hl'⟩ | ⟨-, hl', -⟩ | ⟨-, hl', -⟩ | ⟨-, -, hl', -⟩⟩
    · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hlf
      refine ⟨j, hj, ?_⟩
      have : w = ⟨⟨.init l, trivial⟩, trivial⟩ := Subtype.ext (Subtype.ext hn')
      rw [this, init_ev, hinit j l hj]
    · rcases (by have := th_lt t''; omega : (t''.2 : Nat) = 0 ∨ (t''.2 : Nat) = 1) with h | h <;>
        rw [h] at hl' <;> contradiction
    · exact absurd hl' h1
    · exact absurd hl' h3
    · exact absurd hl' h4
    · exact absurd hl' h5
  · obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.1 h
    exact (hnd.getElem?_inj hi).1 (h.trans h'.symm)

/-- A load done of thread `t`'s slot, ranked after the first barrier and before thread 0's store of the sum, returns
the 0 thread `t` stored there before the barrier. -/
theorem slot_read {r : Sub runs} {t : Th} (hfp : (𝔻).fp r = slot 0 t.2) (hrv : (𝔻).rv r = .num 0)
    (hgt : 14000 < rk runs r) (hlt : rk runs r < 25000) :
    (𝔻).Returns (fun w l => (𝔻).rf w l r) ((𝔻).fp r) ((𝔻).rv r) := by
  have ht := th_lt t
  have hm : (13, 0, 0, Ev.acc ⟨(slot 0 t.2), .write .weak (0 % 2 ^ 32)⟩) ∈ evs t.2 := by
    rcases (by omega : (t.2 : Nat) = 0 ∨ (t.2 : Nat) = 1) with h | h <;> rw [h] <;> simp [evs, evsL]
  have hD0 : DN (.own t 13 0 0) := by simp [DN]
  have hev := mkS_ev hr hm hD0
  have hnd : (slot 0 t.2).Nodup := by
    simp only [slot]
    refine List.Nodup.map (fun a b h => ?_) List.nodup_range
    simp only [Loc.byte.injEq] at h
    omega
  rw [hrv]
  refine Real.returns_all (fun w l hrf => ?_) (by rw [hfp]; exact hnd) (Nat.two_pow_pos _)
  suffices hw : w = mkS t 13 0 0 (good_evs hr hm) hD0 by rw [hw, hfp]; simp [Exec.fp, hev, Ev.fp, Exec.wv, Exec.acc?]
  have hl : l ∈ slot 0 t.2 := by obtain ⟨-, -, hl, -⟩ := hrf; rw [← hfp]; exact hl
  refine src_eq hr hrf (by simp [Exec.Writes, Exec.acc?, hev, Op.writes])
    (by simpa [Exec.In, Exec.fp, hev, Ev.fp] using hl) (by simp only [rk, mkS, rkN] at hgt ⊢; omega) ?_
  intro w' hw' hl' hlt'
  rcases sub_writes hr hw' hl' with ⟨hn', -⟩ | ⟨t'', ⟨hn', hl'', -⟩ | ⟨-, hn', -⟩ | ⟨-, hl'', -⟩ | ⟨-, hl'', -⟩ |
      ⟨-, -, hl'', -⟩⟩
  · simp [rk, hn', rkN]
  · have := slot_inj hl'' hl
    simp only [rk, hn', mkS, rkN]
    omega
  · simp only [rk, hn', rkN] at hlt' hlt
    omega
  all_goals subst hl''; simp [slot, W0, RW, W1] at hl

set_option hygiene false in
/-- The write ranked last before a read at one of the barriers' words: by `sub_writes`, every other write of the word
done is ranked below it or after the read. -/
local macro "lastw" : tactic => `(tactic| (
  intro w' hw' hl' hlt
  rcases sub_writes hr hw' hl' with ⟨hn', -⟩ | ⟨t'', ⟨hn', hl'', -⟩ | ⟨-, hn', hl''⟩ | ⟨hn', hl'', -⟩ | ⟨hn', hl'', -⟩ |
      ⟨-, hn', hl'', -⟩⟩ <;>
    simp only [rk, hn, hn', rkN, mkS, T0, T1, i0, i1] at hlt ⊢ <;> (try simp [W0, W1, RW, slot] at hl'') <;>
    (try have := th_lt t'') <;> omega))

set_option hygiene false in
/-- A read of parameter `q`'s `k` bytes, holding `a`. -/
local macro "paramr " q:term:max k:term:max a:term:max : tactic => `(tactic| (
  exact ret_param hr (fp := ($q).locs $k) (a := $a) (by simp [Exec.fp, he, Ev.fp, p0, p1, p2, params, Var.locs])
    (by simp [Exec.rv, he, Op.rv?, Exec.acc?])
    (KLaunch.init_locs (q := $q) (k := $k) (hq _ (by simp [params]) $a (by simp [params, KLaunch.line])))
    (by decide) (by simp [params, Var.locs]) (hploc _ $k)))

set_option hygiene false in
/-- A read at a barrier's word returning the arrival of thread `t` at position `i k j` (event `x`). -/
local macro "objw " t:term:max i:term:max k:term:max j:term:max x:term:max l:term:max : tactic => `(tactic| (
  have hm : ($i, $k, $j, $x) ∈ evs (($t).2 : Nat) := by simp [evs, evsL, T0, T1, i0, i1]
  have hD0 : DN (.own $t $i $k $j) := by simp [DN, T0, T1, i0, i1]
  have hev := mkS_ev hr hm hD0
  refine returns_h (w₀ := mkS $t $i $k $j (good_evs hr hm) hD0) (l₀ := $l) hrd hi
    (by simp [Exec.In, Exec.fp, he, Ev.fp])
    (by simp [Exec.Writes, Exec.acc?, hev, Op.writes]) (by simp [Exec.In, Exec.fp, hev, Ev.fp])
    (by simp [rk, mkS, rkN, hn, T0, T1, i0, i1]) (by lastw) (by simp [Exec.wv, hev, Upd.eval, BarState.arrive, Val.obj, Exec.acc?])
    (by simp [Exec.rv, Exec.wv, he, hev, Op.rv?, Upd.eval, BarState.arrive, Exec.acc?])))

set_option hygiene false in
/-- A read at a barrier's word `l` returning its initial value, which `hl` gives. -/
local macro "objinit " l:term:max hl:term:max : tactic => `(tactic| (
  refine returns_h (w₀ := ⟨⟨.init $l, trivial⟩, trivial⟩) (l₀ := $l) hrd hi (by simp [Exec.In, Exec.fp, he, Ev.fp]) trivial
    (List.mem_singleton_self _) (by simp only [hkr]; show 0 < _; omega) (by lastw)
    (by rw [show (𝔻).wv ⟨⟨.init $l, trivial⟩, trivial⟩ = launch.init d $l from rfl, id $hl]; rfl)
    (by rw [show (𝔻).wv ⟨⟨.init $l, trivial⟩, trivial⟩ = launch.init d $l from rfl, id $hl]
        simp [Exec.rv, he, Op.rv?, Exec.acc?])))

/-- **Each read done returns what its sources wrote**: a parameter's read its initial number; an arrival or a wait at
a barrier's word the arrival ranked last before it (or the word's initial value); thread 0's loads of slots 0 and 1
the stores of 0 before the first barrier. -/
theorem h_rv_wf (hD : d.Is bodyNeg [.ntid .x, .ctaid .x, .tid .x] params) (r : Sub runs) (hrd : (𝔻).Reads r)
    (hi : ¬(𝔻).IsInit r) : (𝔻).Returns (fun w l => (𝔻).rf w l r) ((𝔻).fp r) ((𝔻).rv r) := by
  have hq : ∀ q ∈ params, ∀ a, (q, a) ∈ params.zip launch.args →
      (d.params.zip launch.args).find? (·.1.name == q.name) = some (q, a) := by
    intro q hq a ha
    rw [hD.params]
    simp only [params, KLaunch.line, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      or_false, Prod.mk.injEq] at ha ⊢
    rcases ha with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  have hploc : ∀ (nm : String) (n : Nat), ∀ l ∈ (List.range n).map (Loc.byte nm none),
      l ∉ slot 0 0 ∧ l ∉ slot 0 1 ∧ l ≠ W0 ∧ l ≠ RW ∧ l ≠ W1 := by
    intro nm n l hl
    simp only [List.mem_map, List.mem_range] at hl
    obtain ⟨j, -, rfl⟩ := hl
    simp [slot, W0, RW, W1]
  rcases sub_pos hr r with ⟨l, -, he⟩ | ⟨t, i, k, j, y, hn, he, hp, hD'⟩
  · exact absurd ⟨l, _, he⟩ hi
  have hkr : rk runs r = 1 + i * 1000 + k * 100 + j * 40 + t.2 := by simp only [rk, hn, rkN]
  refine evs_cases hp (fun h0 hp => ?_) (fun h0 hp => ?_) <;> revert hD' <;>
    simp only [evs, evsL, List.cons_append, List.nil_append, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
      or_false, ↓reduceIte, Nat.one_ne_zero] at hp <;>
    casesm* _ ∨ _, _ ∧ _ <;> subst_vars <;> intro hD'
  all_goals try first | (exfalso; simp [Exec.Reads, Exec.acc?, he, Op.reads] at hrd; done) | (exfalso; omega)
  -- in order: thread 0's parameters' reads, its first barrier's arrivals and waits, its loads of slots 0 and 1, its
  -- second barrier's arrival; thread 1's parameters' reads and first barrier's arrivals and waits
  · paramr params[0] 8 4096
  · paramr params[1] 8 4096
  · paramr params[2] 4 0
  · obtain rfl := th_eq0 h0
    objinit W0 (init_word (by simp))
  · obtain rfl := th_eq0 h0
    objw T1 14 0 1 (.acc ⟨[W0], .rmw .weak .rendezvousArrive none (.arrived 1)⟩) W0
  · obtain rfl := th_eq0 h0
    objinit RW init_rw
  · obtain rfl := th_eq0 h0
    objw T1 14 2 0 (.acc ⟨[RW], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 32 1) none (.bar ⟨[], 31, (0, none), 0⟩)⟩) RW
  · exact slot_read hr (t := t) (by simp [Exec.fp, he, Ev.fp, h0]) (by simp [Exec.rv, he, Op.rv?, Exec.acc?]) (by rw [hkr]; omega)
      (by rw [hkr]; omega)
  · exact slot_read hr (t := T1) (by simp [Exec.fp, he, Ev.fp, T1, i1]) (by simp [Exec.rv, he, Op.rv?, Exec.acc?])
      (by rw [hkr]; omega) (by rw [hkr]; omega)
  · obtain rfl := th_eq0 h0
    objinit W1 (init_word (by simp))
  · paramr params[0] 8 4096
  · paramr params[1] 8 4096
  · paramr params[2] 4 0
  · obtain rfl := th_eq1 h0
    objw T0 14 0 1 (.acc ⟨[W0], .rmw .weak .rendezvousArrive none (.arrived 0)⟩) W0
  · obtain rfl := th_eq1 h0
    objw T1 14 0 1 (.acc ⟨[W0], .rmw .weak .rendezvousArrive none (.arrived 1)⟩) W0
  · obtain rfl := th_eq1 h0
    objw T0 14 2 0 (.acc ⟨[RW], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 32 31) none (.bar ⟨[], 0, (0, none), 0⟩)⟩) RW
  · obtain rfl := th_eq1 h0
    objw T1 14 2 0 (.acc ⟨[RW], .rmw (.strong (.relaxed, .release) .cta) (.bar (0, none) 0 32 1) none (.bar ⟨[], 31, (0, none), 0⟩)⟩) RW

/-- **The stall's execution performs the events done and is admitted** (`Exec.HangAt`'s `RestrictsTo` and `Admitted`):
`Real.performs`, and `Real.On.admitted` from the stall's rank's facts (`h_ne`, `h_po`), that no event done is a
`fence.sc`, that its blocking reads done answer (each thread's two waits at the first barrier: the warp's word on two
arrivals of two, the CTA's on phase 0 completed) and its reads' values (`h_rv_wf`). -/
theorem h_admitted (hD : d.Is bodyNeg [.ntid .x, .ctaid .x, .tid .x] params) :
    (Real.X (launch.prog d) runs).RestrictsTo (fun e => DN e.1) (𝔻) ∧ (𝔻).Admitted := by
  have hsub := sub_pos hr
  refine ⟨Real.performs _ _ fun e i b _ he => (Real.no_unit (units hr) e i b he).elim, Real.On.admitted (fun x hi => ?_)
    (fun x hi => ?_) (fun l => ⟨⟨⟨.init l, trivial⟩, trivial⟩, rfl⟩) (h_ne hr) (h_po hr)
    (fun _ _ h => (Real.UnitOrder.none (Real.On.no_unit (units hr)) h).elim) (fun x ⟨t, r, k, s, h⟩ => ?_)
    (fun r a ha hb => ?_) (h_rv_wf hr hD)⟩
  · obtain ⟨l, hl⟩ := Real.On.isInit hi
    show rkN x.1.1 = 0
    rw [hl]; rfl
  · rcases hsub x with ⟨l', -, he⟩ | ⟨t, i, k, j, y, hn, -, -, -⟩
    · exact absurd ⟨l', _, he⟩ hi
    · show 0 < rkN x.1.1
      simp only [hn, rkN]; omega
  · rcases hsub x with ⟨l, -, h'⟩ | ⟨t', i, k', j, y, -, h', hp, -⟩ <;> rw [h'] at h <;> cases h
    refine evs_cases hp (fun _ hp => ?_) (fun _ hp => ?_) <;> simp [evs, evsL] at hp
  · rcases hsub r with ⟨l, -, he⟩ | ⟨t, i, k, j, y, -, he, hp, hD'⟩
    · simp [he, Exec.acc?] at ha
    refine evs_cases hp (fun h0 hp => ?_) (fun h0 hp => ?_) <;> revert hD' <;>
      simp only [evs, evsL, List.cons_append, List.nil_append, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
        or_false, ↓reduceIte, Nat.one_ne_zero] at hp <;>
      casesm* _ ∨ _, _ ∧ _ <;> subst_vars <;> intro hD'
    all_goals simp [he, Exec.acc?] at ha
    all_goals subst ha
    all_goals try first | (exfalso; simp [Op.blocks] at hb; done) | (exfalso; omega)
    all_goals simp [Op.answers, Cond.eval, BarState.phase]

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

/-- An event done precedes in program order only events done: `DN` is closed downward in its thread's order. -/
theorem dn_po {a e : Real.Node runs} (h : (Real.X (launch.prog d) runs).po a e) (he : DN e.1) : DN a.1 := by
  obtain ⟨t, r, r', k, k', x, y, ha, he', hor⟩ := h
  rcases node_pos hr a with ⟨la, -, hea⟩ | ⟨ta, ia, ka, ja, xa, hna, hea, -⟩
  · rw [hea] at ha; cases ha
  rcases node_pos hr e with ⟨le, -, hee⟩ | ⟨te, ie, ke, je, xe, hne, hee, -⟩
  · rw [hee] at he'; cases he'
  rw [hea] at ha; rw [hee] at he'
  obtain ⟨rfl, rfl, rfl, -⟩ := Event.own.inj ha
  obtain ⟨rfl, rfl, rfl, -⟩ := Event.own.inj he'
  have hor' : ia < ie ∨ (ia = ie ∧ ka < ke) := by simpa [Real.X, Real.On, Real.G0] using hor
  rw [hne] at he
  rw [hna]
  simp only [DN] at he ⊢
  omega

/-- Thread 0's wait at warp 0's second word, the barrier thread 1 skips. -/
theorem good_b : Real.Good runs (.own T0 26 1 0) :=
  good_evs hr (x := .acc ⟨[W1], .read .weak (.wait (.reached 2)) (.arrived 1)⟩) (by simp [evs, evsL, T0, i0])

/-- **Thread 0 waits at warp 0's second word** once its earlier events are done. -/
theorem waits_b : (Real.X (launch.prog d) runs).WaitsAt (fun e => DN e.1) ⟨.own T0 26 1 0, good_b hr⟩ := by
  refine ⟨by simp [DN, T0, i0], ?_, fun a hpo => ?_⟩
  · simp [Exec.blocks, Real.ev_own (good_b hr) (own_evs hr (t := T0) (by simp [evs, evsL, T0, i0] :
      (26, 1, 0, Ev.acc ⟨[W1], .read .weak (.wait (.reached 2)) (.arrived 1)⟩) ∈ evs T0.2)), Op.blocks, Exec.acc?]
  · obtain ⟨t', r, r', k1, k2, x, y, ha, hb, hor⟩ := hpo
    obtain ⟨rfl, rfl, rfl, -⟩ := Event.own.inj hb
    rcases node_pos hr a with ⟨la, -, hea⟩ | ⟨ta, ia, ka, ja, xa, hna, hea, -⟩
    · rw [hea] at ha; cases ha
    rw [hea] at ha
    obtain ⟨rfl, rfl, rfl, -⟩ := Event.own.inj ha
    have hor' : ia < 26 ∨ (ia = 26 ∧ ka < 1) := by simpa [Real.X, Real.On, Real.G0] using hor
    show DN a.1
    rw [hna]; simp only [DN]; omega


/-- **The stall hangs**: with the events done `DN` (the initial values, thread 1's events, and thread 0's before its
wait at warp 0's second word), thread 0 waits there. The execution of the events done performs them and is admitted
(`h_admitted`), and the wait fails on its word's last arrival done (`Real.waits_fail`): thread 0's own, the word's first
of its warp's two participants, since thread 1 left the loop and exited without arriving. -/
theorem hang (hD : d.Is bodyNeg [.ntid .x, .ctaid .x, .tid .x] params) :
    (Real.X (launch.prog d) runs).HangAt (fun e => DN e.1) := by
  have hu : ∀ e i b, (Real.X (launch.prog d) runs).ev e ≠ .unit i b := Real.no_unit (units hr)
  have noGrant (e : Real.Node runs) : (Real.X (launch.prog d) runs).grant? e = none := by
    rcases node_pos hr e with ⟨l, -, he⟩ | ⟨t, i, k, j, x, -, he, hp⟩
    · simp [Exec.grant?,he]
    unfold evs evsL at hp
    split_ifs at hp <;> simp only [List.mem_append,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at hp
    all_goals casesm* _ ∨ _, _ ∧ _ <;> subst_vars <;> simp [Exec.grant?,he]
  refine ⟨fun e ⟨l, v, h⟩ => ?_, fun a e he hw => dn_po hr (g_waits_for hr hw).2 he,
    fun u e _ h => ?_, fun e ht hd => ?_, ⟨⟨.own T0 26 1 0, good_b hr⟩, ⟨_, _, 1, _, rfl⟩, by simp [DN, T0, i0]⟩,
    (fun _ e _ h => by simp [noGrant e] at h), 𝔻, (h_admitted hr hD).1, (h_admitted hr hD).2, fun b hb => ?_⟩
  · -- the initial values are done
    rcases node_pos hr e with ⟨l', hn, -⟩ | ⟨t, i, k, j, x, -, he, -⟩
    · show DN e.1; rw [hn]; trivial
    · rw [he] at h; cases h
  · rw [Decided.unitOf_none hu] at h; cases h
  · -- every event not done is thread 0's wait at warp 0's second word or after it
    rcases node_pos hr e with ⟨l, -, he⟩ | ⟨t, i, k, j, x, hn, he, hp⟩
    · obtain ⟨t, r, k, x, h⟩ := ht; rw [he] at h; cases h
    have hd' : ¬DN (.own t i k j) := by rw [← hn]; exact hd
    simp only [DN] at hd'
    have h0 : (t.2 : Nat) = 0 := by have := th_lt t; omega
    rw [h0] at hp
    obtain rfl := th_eq0 h0
    obtain ⟨n, hgood⟩ := e
    simp only at hn
    subst hn
    refine ⟨_, waits_b hr, ?_⟩
    simp only [evs, evsL, List.cons_append, List.nil_append, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
      or_false, ↓reduceIte] at hp
    casesm* _ ∨ _, _ ∧ _ <;> subst_vars
    all_goals try (exfalso; omega)
    · exact .inl rfl
    all_goals first
      | exact .inr ⟨T0, (T0, 26), (T0, 26), 1, _, _, _, rfl, he, .inr ⟨rfl, by decide⟩⟩
      | exact .inr ⟨T0, (T0, 26), (T0, _), 1, _, _, _, rfl, he, .inl ⟨rfl, by decide⟩⟩
  · -- the wait's condition fails on what its word's coherence-last write wrote: thread 0's own arrival
    simp only [Exec.Blocked, noGrant b, Option.elim]
    obtain ⟨hbD, hbb, hpre⟩ := hb
    rcases node_pos hr b with ⟨l, -, he⟩ | ⟨t, i, k, j, y, hn, he, hp⟩
    · simp [Exec.blocks, Exec.acc?, he] at hbb
    have hd' : ¬DN (.own t i k j) := by rw [← hn]; exact hbD
    simp only [DN] at hd'
    have h0 : (t.2 : Nat) = 0 := by have := th_lt t; omega
    rw [h0] at hp
    obtain rfl := th_eq0 h0
    simp only [evs, evsL, List.cons_append, List.nil_append, List.mem_cons, Prod.mk.injEq, List.not_mem_nil,
      or_false, ↓reduceIte] at hp
    casesm* _ ∨ _, _ ∧ _ <;> subst_vars
    all_goals try first | (exfalso; omega) | (exfalso; simp [Exec.blocks, he, Op.blocks, Exec.acc?] at hbb; done)
    · -- at warp 0's second word
      have hm : (26, 0, 1, Ev.acc ⟨[W1], .rmw .weak .rendezvousArrive none (.arrived 0)⟩) ∈ evs T0.2 := by
        simp [evs, evsL, T0, i0]
      have hD0 : DN (.own T0 26 0 1) := by simp [DN]
      have hev := mkS_ev hr hm hD0
      have hwv : (𝔻).wv (mkS T0 26 0 1 (good_evs hr hm) hD0) = .arrived 1 := by simp [Exec.wv, hev, Upd.eval, Exec.acc?]
      have hw : (𝔻).Writes (mkS T0 26 0 1 (good_evs hr hm) hD0) := by
        simp [Exec.Writes, Exec.acc?, hev, Op.writes]
      have hwl : (𝔻).In (mkS T0 26 0 1 (good_evs hr hm) hD0) W1 := by simp [Exec.In, Exec.fp, Ev.fp, hev]
      have hbl : (Real.X (launch.prog d) runs).In b W1 := by simp [Exec.In, Exec.fp, Ev.fp, he]
      refine Real.waits_fail hbl hw hwl (fun w' hw' hl' hlt => ?_) (by rw [hwv]; rfl) ?_
      · change rkN (.own T0 26 0 1) < rkN w'.1.1 at hlt
        rcases sub_writes hr hw' hl' with ⟨hn', -⟩ | ⟨t'', ⟨-, hl'', -⟩ | ⟨-, -, hl''⟩ | ⟨-, hl'', -⟩ | ⟨-, hl'', -⟩ |
            ⟨h0'', hn', -, -⟩⟩
        · simp [hn', rkN] at hlt
        · simp [W1, slot] at hl''
        · simp [W1, slot] at hl''
        · simp [W1, W0] at hl''
        · simp [W1, RW] at hl''
        · simp only [hn', rkN, T0, i0] at hlt
          omega
      · rw [hwv]
        simp [Exec.acc?, he, Op.withVal, Op.answers, Cond.eval]
    · -- at the CTA's word: its wait at warp 0's second word, before it, is not done
      have := hpre ⟨.own T0 26 1 0, good_b hr⟩ ⟨T0, (T0, 26), (T0, 26), 1, 3, _, _, rfl, he, .inr ⟨rfl, by decide⟩⟩
      simp [DN, T0, i0] at this

/-- The meetings of the runs: both threads' at warp 0's first word, of line 18, and thread 0's alone at its second, of
line 30. -/
theorem meets {t : Th} {i k j : Nat} {l : Loc} {o : Offer} {ins : Offers}
    (h : ownAt runs t i k j = some (.meet l o ins)) :
    (i = 14 ∧ l = W0 ∧ o = { site := 18, arg := 0 } ∧ ins = ins0) ∨
    ((t.2 : Nat) = 0 ∧ i = 26 ∧ l = W1 ∧ o = { site := 30, arg := 0 } ∧ ins = ins1) := by
  have hm := ownAt_mem h
  rw [hr t, pos_eq d (th_lt t)] at hm
  refine evs_cases hm (fun h0 hm => ?_) (fun h0 hm => ?_) <;> simp [evs, evsL] at hm <;>
    casesm* _ ∨ _, _ ∧ _ <;> subst_vars <;> simp [h0]

omit hr in
/-- A thread's lane is its index. -/
theorem lane_eq (t : Th) (q : Fin 32) : ((launch.prog d).env t).lane = q ↔ (t.2 : Nat) = q.val := by
  have := th_lt t
  simp [KLaunch.prog, Env.lane, KLaunch.env, Front.threadEnv, Fin.ext_iff]
  omega

/-- **The warp instances**, read off the runs: both lanes meet at warp 0's first word, lane 0 alone at its second. -/
theorem met : (launch.prog d).Met runs := by
  intro t i k j l x ins h q o
  rcases meets hr h with ⟨-, rfl, rfl, rfl⟩ | ⟨-, -, rfl, rfl, rfl⟩
  · constructor
    · intro hq
      simp only [ins0, KLaunch.lineIns] at hq
      split at hq
      · rename_i hlt
        obtain rfl := Option.some.inj hq
        let t' : Th := (⟨0, by decide⟩, ⟨q.val, by show q.val < 2; omega⟩)
        refine ⟨t', 14, 0, 0, ins0, own_evs hr ?_, (lane_eq t' q).2 rfl⟩
        have : (t'.2 : Nat) < 2 := th_lt t'
        rcases (by omega : (t'.2 : Nat) = 0 ∨ (t'.2 : Nat) = 1) with h | h <;> rw [h] <;> simp [evs, evsL]
      · cases hq
    · rintro ⟨t', i', k', j', y, h', hl⟩
      rcases meets hr h' with ⟨-, -, rfl, -⟩ | ⟨-, -, hW, -⟩
      · have := (lane_eq t' q).1 hl
        have := th_lt t'
        simp only [ins0, KLaunch.lineIns]
        rw [ite_eq_left (by omega)]
      · simp [W0, W1] at hW
  · constructor
    · intro hq
      simp only [ins1] at hq
      split at hq
      · rename_i hq0
        obtain rfl := Option.some.inj hq
        exact ⟨T0, 26, 0, 0, ins1, own_evs hr (by simp [evs, evsL, T0, i0]), (lane_eq T0 q).2 (by simp [T0, i0, hq0])⟩
      · cases hq
    · rintro ⟨t', i', k', j', y, h', hl⟩
      rcases meets hr h' with ⟨-, hW, -⟩ | ⟨h0, -, -, rfl, -⟩
      · simp [W0, W1] at hW
      · have := (lane_eq t' q).1 hl
        simp only [ins1]
        rw [ite_eq_left (by omega)]

end Stall

/-- Every thread's run is complete: thread 0's and thread 1's, each to its exit. -/
theorem complete {d : KDecoded} (hd : decodeKernelText textNeg = .ok d) :
    (launch.prog d).Complete (fun th => recs (launch.env d 0 th.2) th.2) := by
  intro th
  rcases (by have := th_lt th; omega : (th.2 : Nat) = 0 ∨ (th.2 : Nat) = 1) with h | h
  · obtain rfl := th_eq0 h
    exact (run0 hd).imp fun _ h => ⟨h.1, .inl h.2⟩
  · obtain rfl := th_eq1 h
    exact (run1 hd).imp fun _ h => ⟨h.1, .inl h.2⟩

/-- **The broken copy hangs at one CTA of 2 threads** (`Prog.Hangs`): complete runs of both threads (`recs`), meeting as
`Prog.Met` reads off them, have an execution (`Real.X`) that stalls (`Exec.HangAt`): with the events `DN` done (none after a wait),
thread 0 waits at warp 0's second word of `bar.sync 0`, and its condition fails on what the word's coherence-last write
in the admitted execution of the events done wrote (thread 0's own arrival, 1 of the warp's 2). `G.Admitted` is not
claimed. The launch is one t04's contract admits (`T04.Buffers`), where t04's complete runs never hang (`T04.ends`). -/
theorem stall {d : KDecoded} (hd : decodeKernelText textNeg = .ok d) :
    launch.Admits d ∧ T04.Buffers 1 2 [4096, 4096, 0] [A0] ∧ (launch.prog d).Hangs :=
  ⟨admits (KDecoded.is_of decodedNeg hd)
      (KDecoded.dirs_of (by native_decide : (decodeKernelText textNeg).toOption.map (·.dirs) = some []) hd), ⟨4096, 4096, 0, A0, A0, rfl, by simp, by simp, by decide, by decide,
    by simp [A0], by simp [A0], fun _ _ _ => by simp [A0], by simp [A0], by simp [A0], by simp, by norm_num⟩,
    have hn := (KDecoded.is_of decodedNeg hd).noCancel (ℓ := launch) (by simp [bodyNeg])
    Prog.Complete.hangs (complete hd) (met (fun _ => rfl)) (Prog.scheduled_of hn (complete hd).valid)
      ((complete hd).not_cancels hn) (Real.executes (fun t r h => StepOut.Closed.of_nil (units (fun _ => rfl) t r h)))
      (hang (fun _ => rfl) (KDecoded.is_of decodedNeg hd))⟩

#print axioms stall

end Lachesis.T04Neg
