import Proofs.Small.K1.Theorem

/-!
# A counting loop, and the input on which it never exits

**What is proved.** Take any 1-D launch the contract admits whose pointer argument names a 4-byte-aligned word inside
an allocation. In every admitted execution of every complete run, nothing faults (a race included) and nothing stalls;
the kernel's one store writes `v + 1` to that word, it is the only write besides the initial values, and it is the
word's last write in coherence order (`loop_exit`). For `v = 2^32 − 1` the count wraps and the loop never exits: no
complete run has an admitted execution, so `loop_exit` says nothing there (`diverges`). For every smaller `v`, a
complete run with an admitted execution exists (`realizable`), and in every admitted execution, of runs stopped
anywhere, no thread has taken more than `13 + 4·v` steps (`ends`). The program is not undefined (`defined`) and does
not hang under fair scheduling (`not_hangs`, D-FAIR). A hang is a thread waiting forever; a loop that never waits is
not one, so `not_hangs` holds for `v = 2^32 − 1` too.

**The kernel** (`kernels/k2-loop-exit.ptx`). Thread 0 of CTA 0 loads its `.u32` parameter `v`, sets `%r5` to
1, and adds 1 until `setp.gt.u32` finds `%r5 > v`; then it stores `%r5` through its pointer parameter. Every other
thread exits.

**The launch contract** is `K1`'s: a 1-D grid of `G` CTAs of `B` threads, no dynamic shared memory and no stated cluster
shape, admitted by `KLaunch.Admits`.

**The premises.** `loop_exit`, `defined` and `realizable` take a pointer `p = A'.base + off` into an allocation `A'`,
with `off + 4 ≤ A'.size` and `p % 4 = 0`. `ends` and `realizable` take `v + 1 < 2^32`, and `diverges` takes
`v = 2^32 − 1`. `ends`, `diverges` and `not_hangs` need no premise on the pointer.

**The limits** are `K1`'s: 2-D and 3-D launches, where every thread `(0, y)` runs the loop and stores, and launches
that state a cluster shape are left out. The step bound of `ends` holds of admitted executions only, where the load
returns `v`; a thread's run on its own may load any value and loop.

**The proof.** The loop's lines carry an annotation that records its history (`ann` at lines 7–10: `m` iterations
done, `%r5` holding `1 + m`, every earlier test passed), and it holds of every run (`annot`). A run's length is
bounded where the passed tests bound the count (`len_le`). The thread and launch layers take the loop's comparison as
a parameter `op`: `setp.gt` here, `setp.ge` in the broken copy (`Neg.lean`). Each kernel proves its comparison's
arithmetic (`loop_count` here, `twin_count` in `Neg.lean`).
-/

namespace Lachesis.K2

open Lachesis Lachesis.Exec
open Lachesis.Front hiding flag R
open Lachesis.K1 (launch word e stw ex recs1 flag)

set_option linter.unusedSectionVars false


/-- The file's text. -/
def text : String := include_str "../../../../kernels/k2-loop-exit.ptx"

/-- The body uses `op` for its loop comparison (`setp.gt` here, `setp.ge` in the broken copy).
The launch puts `%ctaid.x` in register 0 and `%tid.x` in register 1. `%r4` is register 6, `%r5` register 7, `%p2`
register 8. -/
def body (op : Cmp) : List (Guard Reg × Instr Reg) :=
  [(none, .alu .mov 2 [.reg 0]), (none, .alu .mov 3 [.reg 1]), (none, .alu (.or 32) 4 [.reg 3, .reg 2]),
   (none, .alu (.setp .ne 32 true) 5 [.reg 4, .imm 0]), (some (5, true), .bra 14),
   (none, .ld .weak (.sp .param) 4 [6] (.imm (2 ^ 18))), (none, .alu .mov 7 [.imm 1]),
   (none, .alu (.setp op 32 false) 8 [.reg 7, .reg 6]), (some (8, true), .bra 11),
   (none, .alu (.add 32) 7 [.reg 7, .imm 1]), (none, .bra 7),
   (none, .ld .weak (.sp .param) 8 [9] (.imm (2 ^ 18 * 2))), (none, .alu .mov 10 [.reg 9]),
   (none, .st .weak (.sp .global) 4 (.disp 10 64 0) [.reg 7]), (none, .exit), (none, .exit)]

/-- The parameters as the decode places them. -/
def params : List Var :=
  [{ name := "k2_param_0", space := .param, base := 2 ^ 18, size := 4, align := 4 },
   { name := "k2_param_1", space := .param, base := 2 ^ 18 * 2, size := 8, align := 8 }]

def p0 : List Loc := (List.range 4).map (.byte "k2_param_0" none)
def p1 : List Loc := (List.range 8).map (.byte "k2_param_1" none)

/-- **The decode, from the file's text** (as `K1`'s). -/
theorem decoded : checkText text (body .gt) [.ctaid .x, .tid .x] params = true := by native_decide

/-! ## The threads -/

def ld0 (u : Val) : StepOut Loc := ⟨[[.acc ⟨p0, .read .weak .ret u⟩]], []⟩
def ld1 (w : Val) : StepOut Loc := ⟨[[.acc ⟨p1, .read .weak .ret w⟩]], []⟩

/-- Lines 0–6: the guard, the value load, `mov.u32 %r5, 1`. -/
def pre (u : Val) : List (StepOut Loc) := [e, e, e, e, e, ld0 u, e]
/-- `m` iterations of the loop: its test, its exit branch not taken, the `add`, the branch back. -/
def loopR (m : Nat) : List (StepOut Loc) := List.replicate (4 * m) e
/-- The count after `m` iterations. -/
def cnt (m : Nat) : Nat := (1 + m) % 2 ^ 32
/-- The loop's test after `m` iterations, the loaded value `n0`. -/
def test (op : Cmp) (m n0 : Nat) : Nat := AluOp.apply (.setp op 32 false) [cnt m, n0]
/-- The loop's first `m` tests passed (its exit branch not taken). -/
def Passed (op : Cmp) (m n0 : Nat) : Prop := ∀ j < m, test op j n0 = 0
/-- The loop's exit: its test, the exit branch, the pointer load, `cvta`, the store, `ret`. -/
def post (w : Val) (ls : List Loc) (m : Nat) : List (StepOut Loc) := [e, e, ld1 w, e, stw ls (cnt m), ex]
/-- Thread `(0, 0)`'s complete run. -/
def recs0 (u w : Val) (m : Nat) (ls : List Loc) : List (StepOut Loc) := pre u ++ loopR m ++ post w ls m

theorem loopR_succ (m : Nat) : loopR (m + 1) = loopR m ++ [e, e, e, e] := by
  simp [loopR, Nat.mul_succ, List.replicate_add]

theorem cnt_succ (m : Nat) : AluOp.apply (.add 32) [cnt m, 1] = cnt (m + 1) := by
  simp only [AluOp.apply, cnt]; omega

@[simp] theorem passed_zero {op : Cmp} {n0 : Nat} : Passed op 0 n0 := fun _ h => absurd h (Nat.not_lt_zero _)
theorem passed_succ {op : Cmp} {m n0 : Nat} : Passed op (m + 1) n0 ↔ Passed op m n0 ∧ test op m n0 = 0 :=
  ⟨fun h => ⟨fun j hj => h j (by omega), h m (by omega)⟩, fun ⟨h, h'⟩ j hj => by
    rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl; exacts [h j hj, h']⟩

theorem gt_zero {m n0 : Nat} (hn : n0 < 2 ^ 32) : test .gt m n0 = 0 ↔ cnt m ≤ n0 := by
  have hc : cnt m < 2 ^ 32 := Nat.mod_lt _ (by decide)
  simp only [test, AluOp.apply, Cmp.on, Cmp.test, Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hn]
  simp

@[simp] theorem loopR_eq_nil (m : Nat) : loopR m = [] ↔ m = 0 := by simp [loopR]
@[simp] theorem cnt_zero : cnt 0 = 1 := rfl

theorem p0_ne_p1 : p0 ≠ p1 := fun h => by have := congrArg List.length h; simp [p0, p1] at this

/-- **The code's annotation**, line by line, for the thread whose `%ctaid.x` is `c` and `%tid.x` is `t`. Lines 7–10
are the loop: after `m` iterations, the count `cnt m` in `%r5`, every earlier test passed. Line 16 is the exited
state. -/
def ann (op : Cmp) (env : Env Reg Loc) (c t : Nat) : Nat → TState Reg → List (StepOut Loc) → Prop
  | 0, s, rs => rs = [] ∧ s.regs 0 = some c ∧ s.regs 1 = some t
  | 1, s, rs => rs = [e] ∧ s.regs 1 = some t ∧ s.regs 2 = some c
  | 2, s, rs => rs = [e, e] ∧ s.regs 2 = some c ∧ s.regs 3 = some t
  | 3, s, rs => rs = [e, e, e] ∧ s.regs 4 = some (AluOp.apply (.or 32) [t, c])
  | 4, s, rs => rs = [e, e, e, e] ∧ s.regs 5 = some (if c = 0 ∧ t = 0 then 0 else 1)
  | 5, _, rs => c = 0 ∧ t = 0 ∧ rs = [e, e, e, e, e]
  | 6, s, rs => c = 0 ∧ t = 0 ∧ ∃ u n0, Loaded 4 u n0 ∧ s.regs 6 = some n0 ∧ rs = [e, e, e, e, e, ld0 u]
  | 7, s, rs => c = 0 ∧ t = 0 ∧ ∃ u n0 m, Loaded 4 u n0 ∧ s.regs 6 = some n0 ∧ s.regs 7 = some (cnt m) ∧
      Passed op m n0 ∧ rs = pre u ++ loopR m
  | 8, s, rs => c = 0 ∧ t = 0 ∧ ∃ u n0 m, Loaded 4 u n0 ∧ s.regs 6 = some n0 ∧ s.regs 7 = some (cnt m) ∧
      s.regs 8 = some (test op m n0) ∧ Passed op m n0 ∧ rs = pre u ++ loopR m ++ [e]
  | 9, s, rs => c = 0 ∧ t = 0 ∧ ∃ u n0 m, Loaded 4 u n0 ∧ s.regs 6 = some n0 ∧ s.regs 7 = some (cnt m) ∧
      test op m n0 = 0 ∧ Passed op m n0 ∧ rs = pre u ++ loopR m ++ [e, e]
  | 10, s, rs => c = 0 ∧ t = 0 ∧ ∃ u n0 m, Loaded 4 u n0 ∧ s.regs 6 = some n0 ∧ s.regs 7 = some (cnt (m + 1)) ∧
      Passed op (m + 1) n0 ∧ rs = pre u ++ loopR m ++ [e, e, e]
  | 11, s, rs => c = 0 ∧ t = 0 ∧ ∃ u n0 m, Loaded 4 u n0 ∧ s.regs 7 = some (cnt m) ∧ test op m n0 ≠ 0 ∧
      Passed op m n0 ∧ rs = pre u ++ loopR m ++ [e, e]
  | 12, s, rs => c = 0 ∧ t = 0 ∧ ∃ u w n0 n1 m, Loaded 4 u n0 ∧ Loaded 8 w n1 ∧ s.regs 7 = some (cnt m) ∧
      test op m n0 ≠ 0 ∧ Passed op m n0 ∧ s.regs 9 = some n1 ∧ rs = pre u ++ loopR m ++ [e, e, ld1 w]
  | 13, s, rs => c = 0 ∧ t = 0 ∧ ∃ u w n0 n1 m, Loaded 4 u n0 ∧ Loaded 8 w n1 ∧ s.regs 7 = some (cnt m) ∧
      test op m n0 ≠ 0 ∧ Passed op m n0 ∧ s.regs 10 = some n1 ∧ rs = pre u ++ loopR m ++ [e, e, ld1 w, e]
  | 14, _, rs => (c = 0 ∧ t = 0 ∧ ∃ u w n0 n1 m ls, Loaded 4 u n0 ∧ Loaded 8 w n1 ∧ test op m n0 ≠ 0 ∧
      Passed op m n0 ∧ env.bytes (.sp .global) 4 4 (n1 % 2 ^ 64) = some ls ∧
      rs = pre u ++ loopR m ++ [e, e, ld1 w, e, stw ls (cnt m)]) ∨ (¬(c = 0 ∧ t = 0) ∧ rs = [e, e, e, e, e])
  | 16, _, rs => (c = 0 ∧ t = 0 ∧ ∃ u w n0 n1 m ls, Loaded 4 u n0 ∧ Loaded 8 w n1 ∧ test op m n0 ≠ 0 ∧
      Passed op m n0 ∧ env.bytes (.sp .global) 4 4 (n1 % 2 ^ 64) = some ls ∧ rs = recs0 u w m ls) ∨
      (¬(c = 0 ∧ t = 0) ∧ rs = recs1)
  | _, _, _ => False

section Thread

variable {op : Cmp} {env : Env Reg Loc} {d : KDecoded} {vals : PTX.SReg → Nat} (hk : KEnv env d vals)
  (hD : d.Is (body op) [.ctaid .x, .tid .x] params)
include hk hD

theorem bytes_p0 : env.bytes (.sp .param) 4 4 (2 ^ 18) = some p0 := hk.bytes_is hD (q := params[0]) (by simp [params])
theorem bytes_p1 : env.bytes (.sp .param) 8 8 (2 ^ 18 * 2) = some p1 :=
  hk.bytes_is hD (q := params[1]) (by simp [params])

set_option maxHeartbeats 1000000 in
/-- **The annotation holds of every run** (the loop's lines are its invariant). -/
theorem annot (hc : vals (.ctaid .x) < 2 ^ 32) (ht : vals (.tid .x) < 2 ^ 32) : Inv env (KAnn 16 (ann op env (vals (.ctaid .x)) (vals (.tid .x)))) := by
  have hcode := hk.code_is hD
  have hp0 := bytes_p0 hk hD
  have hp1 := bytes_p1 hk hD
  refine ⟨⟨rfl, by simp [Env.start, hk.entry], by simp [Env.start, hk.entry, ann, hk.initial_is hD]⟩, ?_⟩
  rintro s rs r s' ⟨hf, hle, hA⟩ hv
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle
  interval_cases k
  all_goals try (simp [ann] at hA; done)
  iterate 9 (· kstep hcode hpc hv [KAnn, ann, TState.adv, TState.set, TState.num, TState.val, e, ld0, ld1, stw, flag,
    recs0, recs1, body, pre, post, loopR_succ, cnt_succ])
  · -- 9: `add.s32`, one more test passed
    obtain ⟨rfl, -, rfl⟩ := valid_alu (by rw [hcode, hpc]; rfl) hv
    simp only [ann] at hA; obtain ⟨h0, h1, u, n0, m, hn0, h6, h7, hg, hm, rfl⟩ := hA
    refine ⟨hf, by simp [TState.adv, TState.set, hpc], ?_⟩
    simp only [TState.adv, TState.set, hpc, ann]
    exact ⟨h0, h1, u, n0, m, hn0, by simp [TState.set, h6], by simp [TState.set, TState.num, TState.val, h7, cnt_succ],
      passed_succ.2 ⟨hm, hg⟩, by simp [e]⟩
  · -- 10: the branch back to the test, one more iteration
    obtain ⟨⟨⟩, hb⟩ := valid_line (by rw [hcode, hpc]; rfl) hv
    simp only [Instr.step, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp only [ann] at hA; obtain ⟨h0, h1, u, n0, m, hn0, h6, h7, hm, rfl⟩ := hA
    exact ⟨hf, by simp, h0, h1, u, n0, m + 1, hn0, h6, h7, hm, by simp [loopR_succ, e]⟩
  all_goals kstep hcode hpc hv [KAnn, ann, TState.adv, TState.set, TState.num, TState.val, e, ld0, ld1, stw, recs0,
    recs1,
    body, post]
/-- **Progress**: at every annotated state not exited a step is valid, its loads reading what `f` picks, the store's
where its address names bytes. -/
theorem progress (f : List Loc → Val) {s : TState Reg} {rs : List (StepOut Loc)}
    (hA : KAnn 16 (ann op env (vals (.ctaid .x)) (vals (.tid .x))) s rs)
    (hx : ¬Exited env s) (hst : s.pc = 13 → (env.bytes (.sp .global) 4 4 (s.num env (.disp 10 64 0))).isSome) :
    ∃ r s', Valid env s r s' ∧ ReadsBy f r := by
  have hcode := hk.code_is hD
  have hp0 := bytes_p0 hk hD
  have hp1 := bytes_p1 hk hD
  obtain ⟨hf, hle, hA⟩ := hA
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle
  interval_cases k
  all_goals try (simp [ann] at hA; done)
  all_goals kprog hcode hpc (ReadsBy f) [KAnn, ann, Exited, body]

end Thread

/-- **The kernel's threads** (`KThreads`): the annotation, and progress where the store's address names bytes. -/
theorem threads {op : Cmp} {d : KDecoded} (hD : d.Is (body op) [.ctaid .x, .tid .x] params) :
    KThreads d 16 (ann op) fun env s => s.pc = 13 → (env.bytes (.sp .global) 4 4 (s.num env (.disp 10 64 0))).isSome :=
  ⟨fun _ _ hk => by simp [hk.code_is hD, body], fun _ _ hk hc ht => annot hk hD hc ht,
    fun _ _ hk f _ _ hA hx hP => progress hk hD f hA hx hP⟩

/-- **Each step isolates its records** (`isolated_param_loads`): the kernel loads only its parameters and stores only to
`.global`. -/
theorem isolated {op : Cmp} {ℓ : KLaunch} {d : KDecoded} (hD : d.Is (body op) [.ctaid .x, .tid .x] params) (t s r u)
    (h : Valid ((ℓ.prog d).env t) s r u) : Prog.Isolated (fun _ l => ∃ a b, l = .heap a b) t r := by
  refine isolated_param_loads hD.vars (by decide) (by simp [hD.body, body, Instr.calm]) (fun g sp k ds a m => ?_)
    (fun g k ds a m => ?_) (fun g sp k a xs m => ?_) t h <;> simp [hD.body, body] at m <;> tauto

/-- The records of a launch's thread are plain, and none but thread `(0, 0)` accesses memory. -/
theorem plain {op : Cmp} {ℓ : KLaunch} {d : KDecoded} {c t : Nat} {s : TState Reg} {rs : List (StepOut Loc)}
    (hA : KAnn 16 (ann op (ℓ.env d c t) c t) s rs) :
    (∀ r ∈ rs, r.Plain) ∧ (¬(c = 0 ∧ t = 0) → ∀ r ∈ rs, r.own = [] ∨ r.own = [[.exit]]) := by
  obtain ⟨-, hle, hA⟩ := hA
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle
  interval_cases k <;> simp only [ann] at hA
  all_goals try casesm* _ ∨ _, _ ∧ _, ∃ _, _
  all_goals subst_vars
  all_goals simp_all [StepOut.Plain, Ev.Plain, e, ld0, ld1, stw, ex, recs0, recs1, p0, p1, pre, post, loopR,
    List.mem_replicate, or_imp, forall_and, and_imp]
  all_goals try simpa using KLaunch.bytes_plain _ _ _ _ _ _ _ ‹_›

/-- Every value the run's value load returned is at most `V`. -/
def N (V : Nat) (rs : List (StepOut Loc)) : Prop := ∀ u n0, ld0 u ∈ rs → Loaded 4 u n0 → n0 ≤ V

/-- Where the loaded value is at most `V` (`N`) and the loop's passed tests bound its count by `V` (`hb`), a run has at
most `13 + 4·V` records. -/
theorem len_le {op : Cmp} {env : Env Reg Loc} {c t : Nat} {s : TState Reg} {rs : List (StepOut Loc)} {V : Nat}
    (hb : ∀ m n0, n0 ≤ V → Passed op m n0 → m ≤ V) (hA : KAnn 16 (ann op env c t) s rs) (hN : N V rs) :
    rs.length ≤ 13 + 4 * V := by
  obtain ⟨-, hle, hA⟩ := hA
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle
  have key : ∀ u n0 m (xs : List (StepOut Loc)), Loaded 4 u n0 → Passed op m n0 → xs.length ≤ 6 →
      rs = pre u ++ loopR m ++ xs → rs.length ≤ 13 + 4 * V := by
    rintro u n0 m xs hn0 hm hxs rfl
    have h2 := hb m n0 (hN u n0 (by simp [pre]) hn0) hm
    simp only [pre, loopR, List.length_append, List.length_cons, List.length_nil, List.length_replicate]
    omega
  rcases k with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k
  all_goals simp only [ann] at hA
  iterate 5 (· obtain ⟨rfl, _⟩ := hA; simp only [List.length_cons, List.length_nil]; omega)
  · obtain ⟨-, -, rfl⟩ := hA; simp only [List.length_cons, List.length_nil]; omega
  · obtain ⟨-, -, u, n0, -, -, rfl⟩ := hA; simp only [List.length_cons, List.length_nil]; omega
  · obtain ⟨-, -, u, n0, m, hn0, -, -, hm, h⟩ := hA; exact key u n0 m [] hn0 hm (by simp) (by simpa using h)
  · obtain ⟨-, -, u, n0, m, hn0, -, -, -, hm, h⟩ := hA; exact key u n0 m [e] hn0 hm (by simp) h
  · obtain ⟨-, -, u, n0, m, hn0, -, -, -, hm, h⟩ := hA; exact key u n0 m [e, e] hn0 hm (by simp) h
  · obtain ⟨-, -, u, n0, m, hn0, -, -, hm, h⟩ := hA
    exact key u n0 m [e, e, e] hn0 (passed_succ.1 hm).1 (by simp) h
  · obtain ⟨-, -, u, n0, m, hn0, -, -, hm, h⟩ := hA; exact key u n0 m [e, e] hn0 hm (by simp) h
  · obtain ⟨-, -, u, w, n0, n1, m, hn0, -, -, -, hm, -, h⟩ := hA; exact key u n0 m _ hn0 hm (by simp) h
  · obtain ⟨-, -, u, w, n0, n1, m, hn0, -, -, -, hm, -, h⟩ := hA; exact key u n0 m _ hn0 hm (by simp) h
  · rcases hA with ⟨-, -, u, w, n0, n1, m, ls, hn0, -, -, hm, -, h⟩ | ⟨-, rfl⟩
    · exact key u n0 m _ hn0 hm (by simp) h
    · simp only [List.length_cons, List.length_nil]; omega
  · rcases hA with ⟨-, -, u, w, n0, n1, m, ls, hn0, -, -, hm, -, h⟩ | ⟨-, rfl⟩
    · exact key u n0 m (post w ls m) hn0 hm (by simp [post]) h
    · simp only [recs1, List.length_cons, List.length_nil]; omega

theorem prefix_recs0 {u w : Val} {m : Nat} {ls : List Loc} {xs : List (StepOut Loc)} (h : xs <+: post w ls m) :
    pre u ++ loopR m ++ xs <+: recs0 u w m ls := by
  obtain ⟨r, hr⟩ := h; exact ⟨r, by simp [recs0, ← hr]⟩

/-- The records of a run stopped anywhere: a prefix of thread `(0, 0)`'s complete run, or of every other thread's. -/
theorem prefix_of {op : Cmp} {env : Env Reg Loc} {c t : Nat} {s : TState Reg} {rs : List (StepOut Loc)}
    (hA : KAnn 16 (ann op env c t) s rs) :
    (c = 0 ∧ t = 0 ∧ ∃ u w m ls, rs <+: recs0 u w m ls) ∨ rs <+: recs1 := by
  obtain ⟨-, hle, hA⟩ := hA
  obtain ⟨k', hpc⟩ : ∃ k', s.pc = k' := ⟨_, rfl⟩
  rw [hpc] at hA hle
  rcases k' with _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | _ | k'
  all_goals simp only [ann] at hA
  iterate 5 (· obtain ⟨rfl, _⟩ := hA; exact .inr ⟨_, rfl⟩)
  · obtain ⟨-, -, rfl⟩ := hA; exact .inr ⟨_, rfl⟩
  · obtain ⟨h0, h1, u, n0, -, -, rfl⟩ := hA; exact .inl ⟨h0, h1, u, .num 0, 0, [], _, rfl⟩
  · obtain ⟨h0, h1, u, n0, m, -, -, -, -, rfl⟩ := hA
    exact .inl ⟨h0, h1, u, .num 0, m, [], by simpa using prefix_recs0 (xs := []) List.nil_prefix⟩
  · obtain ⟨h0, h1, u, n0, m, -, -, -, -, -, rfl⟩ := hA; exact .inl ⟨h0, h1, u, .num 0, m, [], prefix_recs0 ⟨_, rfl⟩⟩
  · obtain ⟨h0, h1, u, n0, m, -, -, -, -, -, rfl⟩ := hA; exact .inl ⟨h0, h1, u, .num 0, m, [], prefix_recs0 ⟨_, rfl⟩⟩
  · obtain ⟨h0, h1, u, n0, m, -, -, -, -, rfl⟩ := hA
    exact .inl ⟨h0, h1, u, .num 0, m + 1, [], ⟨e :: post (.num 0) [] (m + 1), by simp [recs0, loopR_succ]⟩⟩
  · obtain ⟨h0, h1, u, n0, m, -, -, -, -, rfl⟩ := hA; exact .inl ⟨h0, h1, u, .num 0, m, [], prefix_recs0 ⟨_, rfl⟩⟩
  · obtain ⟨h0, h1, u, w, n0, n1, m, -, -, -, -, -, -, rfl⟩ := hA; exact .inl ⟨h0, h1, u, w, m, [], prefix_recs0 ⟨_, rfl⟩⟩
  · obtain ⟨h0, h1, u, w, n0, n1, m, -, -, -, -, -, -, rfl⟩ := hA; exact .inl ⟨h0, h1, u, w, m, [], prefix_recs0 ⟨_, rfl⟩⟩
  · rcases hA with ⟨h0, h1, u, w, n0, n1, m, ls, -, -, -, -, -, rfl⟩ | ⟨-, rfl⟩
    · exact .inl ⟨h0, h1, u, w, m, ls, prefix_recs0 ⟨_, rfl⟩⟩
    · exact .inr ⟨_, rfl⟩
  · rcases hA with ⟨h0, h1, u, w, n0, n1, m, ls, -, -, -, -, -, rfl⟩ | ⟨-, rfl⟩
    · exact .inl ⟨h0, h1, u, w, m, ls, List.prefix_refl _⟩
    · exact .inr (List.prefix_refl _)

/-- The events of the complete runs, by position. -/
theorem posFrom_post (n : Nat) (w : Val) (ls : List Loc) (m : Nat) : posFrom n (post w ls m) =
    [(n + 2, 0, 0, .acc ⟨p1, .read .weak .ret w⟩), (n + 4, 0, 0, .acc ⟨ls, .write .weak (cnt m % 2 ^ (8 * 4))⟩),
     (n + 5, 0, 0, .exit)] := by
  simp [posFrom, post, e, ld1, stw, ex, List.zipIdx_cons]

theorem pos0 (u w : Val) (m : Nat) (ls : List Loc) : positions (recs0 u w m ls) =
    [(5, 0, 0, .acc ⟨p0, .read .weak .ret u⟩), (9 + 4 * m, 0, 0, .acc ⟨p1, .read .weak .ret w⟩),
     (11 + 4 * m, 0, 0, .acc ⟨ls, .write .weak (cnt m % 2 ^ (8 * 4))⟩), (12 + 4 * m, 0, 0, .exit)] := by
  have hl : (pre u ++ loopR m).length = 7 + 4 * m := by simp [pre, loopR]; omega
  have hp : (pre u).length = 7 := rfl
  have hz : posFrom 7 (loopR m) = [] := posFrom_nil 7 (by simp [loopR, e])
  have h0 : posFrom 0 (pre u) = [(5, 0, 0, .acc ⟨p0, .read .weak .ret u⟩)] := rfl
  rw [positions, recs0, posFrom_append, posFrom_append, Nat.zero_add, Nat.zero_add, hl, hp, hz, h0, posFrom_post,
    show 7 + 4 * m + 2 = 9 + 4 * m by omega, show 7 + 4 * m + 4 = 11 + 4 * m by omega,
    show 7 + 4 * m + 5 = 12 + 4 * m by omega]
  rfl

theorem pos1 : positions recs1 = [(5, 0, 0, .exit)] := rfl

/-- While the count cannot wrap, the loop's passed tests bound it by the loaded value. -/
theorem passed_gt {m n0 : Nat} (hn : n0 + 1 < 2 ^ 32) (hm : Passed .gt m n0) : m ≤ n0 := by
  by_contra h
  have := (gt_zero (by omega)).1 (hm n0 (by omega))
  simp only [cnt] at this; rw [Nat.mod_eq_of_lt (by omega)] at this; omega

/-- The loop's count where it exits: the loaded `n0` is below `2^32 − 1` and the loop ran `n0` times. -/
theorem loop_count {m n0 : Nat} (hn : n0 < 2 ^ 32) (hg : test .gt m n0 ≠ 0) (hm : Passed .gt m n0) :
    n0 + 1 < 2 ^ 32 ∧ m = n0 := by
  have hc : cnt m < 2 ^ 32 := Nat.mod_lt _ (by decide)
  have hgt : ¬cnt m ≤ n0 := fun h => hg ((gt_zero hn).2 h)
  have h1 : n0 + 1 < 2 ^ 32 := by omega
  have h2 := passed_gt h1 hm
  have h3 : cnt m = 1 + m := Nat.mod_eq_of_lt (by omega)
  exact ⟨h1, by omega⟩

theorem cnt_val {v : Nat} (h : v + 1 < 2 ^ 32) : cnt v % 2 ^ (8 * 4) = v + 1 := by
  simp only [cnt]; simp at h ⊢; omega

theorem get_after (u : Val) (m : Nat) (xs : List (StepOut Loc)) (j : Nat) :
    (pre u ++ loopR m ++ xs)[7 + 4 * m + j]? = xs[j]? := by
  have hl : (pre u ++ loopR m).length = 7 + 4 * m := by simp [pre, loopR]; omega
  rw [List.getElem?_append_right (by omega), hl, Nat.add_sub_cancel_left]

theorem get_ld0 (u : Val) (m : Nat) (xs : List (StepOut Loc)) : (pre u ++ loopR m ++ xs)[5]? = some (ld0 u) := by
  rw [List.append_assoc, List.getElem?_append_left (by simp [pre])]; rfl
theorem get_ld1 (u w : Val) (m : Nat) (ls : List Loc) : (recs0 u w m ls)[9 + 4 * m]? = some (ld1 w) := by
  rw [recs0, show 9 + 4 * m = 7 + 4 * m + 2 by omega, get_after]; rfl
theorem get_st (u w : Val) (m : Nat) (ls : List Loc) : (recs0 u w m ls)[11 + 4 * m]? = some (stw ls (cnt m)) := by
  rw [recs0, show 11 + 4 * m = 7 + 4 * m + 4 by omega, get_after]; rfl

/-! ## The launch -/

section Launch

variable {op : Cmp} {d : KDecoded} (hD : d.Is (body op) [.ctaid .x, .tid .x] params) {G B v p : Nat} {allocs : List Alloc}
include hD

/-- The parameters' bytes start as their arguments'. -/
theorem init_p0 : ∀ j l, p0[j]? = some l → (launch G B v p allocs).init d l = .num (v / 256 ^ j % 256) :=
  KLaunch.init_locs (q := params[0]) (k := 4)
    (by rw [hD.params]; simp [params, launch, KLaunch.line])
theorem init_p1 : ∀ j l, p1[j]? = some l → (launch G B v p allocs).init d l = .num (p / 256 ^ j % 256) :=
  KLaunch.init_locs (q := params[1]) (k := 8)
    (by rw [hD.params]; simp [params, launch, KLaunch.line])

/-- `v` is a `.u32`. -/
theorem v_lt (hℓ : (launch G B v p allocs).Admits d) : v < 2 ^ 32 := by
  have := hℓ.2.2.2.1 params[0] v (by rw [hD.params]; simp [params, launch, KLaunch.line])
  simpa [params] using this

/-- The value load of thread `(0, 0)`'s runs, stopped anywhere, returns `v`: no store comes before it. -/
theorem read_v (hG : G < 2 ^ 31) (hB : B ≤ 1024) (hG0 : 0 < G) (hB0 : 0 < B) (hv : v < 2 ^ 32)
    {runs : Fin (launch G B v p allocs).nctas × Fin (launch G B v p allocs).nthreads → List (StepOut Loc)}
    (hrun : ∀ th, ∃ s, Run ((launch G B v p allocs).env d th.1 th.2) ((launch G B v p allocs).env d th.1 th.2).start
      (runs th) s) {E : Type}
    {X : Exec (ids (Fin (launch G B v p allocs).nctas × Fin (launch G B v p allocs).nthreads) Nat Nat Loc) E}
    (hx : ((launch G B v p allocs).prog d).Executes runs X) (hadm : X.Admitted)
    {th : Fin (launch G B v p allocs).nctas × Fin (launch G B v p allocs).nthreads} {u : Val} {n0 : Nat}
    (hu : ld0 u ∈ runs th) (hn0 : Loaded 4 u n0) : n0 = v := by
  have hs := (threads hD).solo hG hB plain hG0 hB0 hrun
  obtain ⟨s, g⟩ := hrun th
  rcases prefix_of (((threads hD).th_inv hG hB th).run g) with ⟨h0, h1, u', w', m', ls', hp'⟩ | hp'
  · obtain rfl : th = KLaunch.th0 hG0 hB0 := Prod.ext (Fin.ext h0) (Fin.ext h1)
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hu
    have hm := mem_positions hi
    have hm' := (positions_prefix hp' hm).1
    rw [pos0] at hm'; simp [p0_ne_p1] at hm'; obtain ⟨rfl, -⟩ := hm'
    obtain ⟨x0, rfl, hx0⟩ := Solo.read hx hs hadm hm (fun i' fp' n hw hlt => by
      have := (positions_prefix hp' hw).1; rw [pos0] at this; simp at this; omega) v (init_p0 hD)
    simp [Loaded, p0] at hn0 hx0 hv ⊢; omega
  · have := hp'.subset hu; simp [recs1, e, ex, ld0] at this

end Launch

/-! ## The theorems -/

section Ends

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {G B v p : Nat} {allocs : List Alloc}
  (hℓ : (launch G B v p allocs).Admits d)
include hd hℓ

/-- **No thread's run is longer than `13 + 4·v`**, for every 1-D launch the contract admits whose first argument `v`
keeps the count from wrapping (`v + 1 < 2^32`): in every admitted execution of runs of the threads stopped anywhere
(a bound on length; that a thread not exited can step is `defined`'s). The bound rests on the execution: a thread alone
may load any value, `2^32 − 1` included, and loop. -/
theorem ends (hv1 : v + 1 < 2 ^ 32)
    {runs : Fin (launch G B v p allocs).nctas × Fin (launch G B v p allocs).nthreads → List (StepOut Loc)}
    (hrun : ∀ th, ∃ s, Run (((launch G B v p allocs).prog d).env th) (((launch G B v p allocs).prog d).env th).start
      (runs th) s) {E : Type}
    {X : Exec (ids (Fin (launch G B v p allocs).nctas × Fin (launch G B v p allocs).nthreads) Nat Nat Loc) E}
    (hx : ((launch G B v p allocs).prog d).Executes runs X) (hadm : X.Admitted)
    (th : Fin (launch G B v p allocs).nctas × Fin (launch G B v p allocs).nthreads) :
    (runs th).length ≤ 13 + 4 * v := by
  obtain ⟨hG0, hG, hB0, hB⟩ := KLaunch.line_shape hℓ
  obtain ⟨s, g⟩ := hrun th
  exact len_le (fun _ _ hn h => (passed_gt (by omega) h).trans hn) 
    (((threads (KDecoded.is_of decoded hd)).th_inv hG hB th).run g) fun u n0 hu hn0 =>
    (read_v (KDecoded.is_of decoded hd) hG hB hG0 hB0 (v_lt (KDecoded.is_of decoded hd) hℓ) hrun hx hadm hu hn0).le

#print axioms ends

/-- **For `v = 2^32 − 1` no complete run has an admitted execution**: there the value load returns `v`, the count wraps
and the loop never exits, so `loop_exit`'s claim is empty there and `realizable` excludes it. -/
theorem diverges (hv : v = 2 ^ 32 - 1)
    {runs : Fin (launch G B v p allocs).nctas × Fin (launch G B v p allocs).nthreads → List (StepOut Loc)}
    (hc : ((launch G B v p allocs).prog d).Complete runs) {E : Type}
    {X : Exec (ids (Fin (launch G B v p allocs).nctas × Fin (launch G B v p allocs).nthreads) Nat Nat Loc) E}
    (hx : ((launch G B v p allocs).prog d).Executes runs X) : ¬X.Admitted := by
  intro hadm
  obtain ⟨hG0, hG, hB0, hB⟩ := KLaunch.line_shape hℓ
  obtain ⟨s, g, hxs⟩ := hc.run (hc.not_cancels ((KDecoded.is_of decoded hd).noCancel (by simp [body]))) (KLaunch.th0 hG0 hB0)
  rcases (threads (KDecoded.is_of decoded hd)).th_exited hG hB _ g hxs with
    ⟨-, -, u, w, n0, n1, m, ls, hn0, -, hg, hm, -, hr⟩ | ⟨h, -⟩
  swap; · exact absurd ⟨rfl, rfl⟩ h
  have hnv : n0 = v := read_v (KDecoded.is_of decoded hd) hG hB hG0 hB0 (v_lt (KDecoded.is_of decoded hd) hℓ)
    (hc.valid) hx hadm (th := KLaunch.th0 hG0 hB0) (by rw [hr]; simp [recs0, pre]) hn0
  have := (loop_count (by omega) hg hm).1
  omega

#print axioms diverges

end Ends

section Thm

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {G B v p : Nat} {allocs : List Alloc}
  (hℓ : (launch G B v p allocs).Admits d) {a off : Nat} {A' : Alloc} (hA : allocs[a]? = some A')
  (hp : p = A'.base + off) (ho : off + 4 ≤ A'.size) (hal : p % 4 = 0)
include hd hℓ hA hp ho hal

/-- The word's bytes, for every thread. -/
theorem bytes_word (c t : Nat) :
    ((launch G B v p allocs).env d c t).bytes (.sp .global) 4 4 p = some (word a off) :=
  KLaunch.elem_bytes (KDecoded.is_of decoded hd) hℓ hA hp ho hal (by decide) c t

theorem p_lt : p < 2 ^ 64 := by
  obtain ⟨-, -, -, -, hbelow, -, -⟩ := hℓ; have := hbelow A' (List.mem_of_getElem? hA); omega

/-- **The loop exits with `v + 1` and stores it, for every 1-D launch the contract admits.** Let the code be what the
file's text decodes to, and let the second argument `p` point to byte `off` of an allocation `A'`, 4-byte aligned, the
word inside `A'`. Every admitted execution of every complete run has no fault (`Exec.Faulty`: no race, no read of
leftover contents, no invalid access, …) and no stall (`Exec.HangAt`). One store `st` writes the loop's count `v + 1`
to the word; every other write overlapping it precedes it in coherence order, and every write but the initial values is
`st`. For `v = 2^32 − 1` no complete run has an admitted execution (`diverges`), so the statement says nothing there;
for every other `v`, `realizable` gives a complete run with an admitted execution. -/
theorem loop_exit
    {runs : Fin (launch G B v p allocs).nctas × Fin (launch G B v p allocs).nthreads → List (StepOut Loc)}
    (hc : ((launch G B v p allocs).prog d).Complete runs) {E : Type}
    {X : Exec (ids (Fin (launch G B v p allocs).nctas × Fin (launch G B v p allocs).nthreads) Nat Nat Loc) E}
    (hx : ((launch G B v p allocs).prog d).Executes runs X) (hadm : X.Admitted) :
    ¬X.Faulty ∧ (∀ D, ¬X.HangAt D) ∧ ∃ st, X.Writes st ∧ ¬X.IsInit st ∧ X.fp st = word a off ∧ X.wv st = .num (v + 1) ∧
      (∀ w, X.Writes w → X.Overlap w st → w ≠ st → X.co w st) ∧ ∀ w, X.Writes w → ¬X.IsInit w → w = st := by
  obtain ⟨hG0, hG, hB0, hB⟩ := KLaunch.line_shape hℓ
  have hv := v_lt (KDecoded.is_of decoded hd) hℓ
  have hp64 := p_lt hd hℓ hA hp ho hal
  have hs := (threads (KDecoded.is_of decoded hd)).solo hG hB plain hG0 hB0 hc.valid
  obtain ⟨s, g, hxs⟩ := hc.run (hc.not_cancels ((KDecoded.is_of decoded hd).noCancel (by simp [body]))) (KLaunch.th0 hG0 hB0)
  rcases (threads (KDecoded.is_of decoded hd)).th_exited hG hB _ g hxs with
    ⟨-, -, u, w, n0, n1, m, ls, hn0, hn1, hg, hm, hls, hr⟩ | ⟨h, -⟩
  swap; · exact absurd ⟨rfl, rfl⟩ h
  -- the value load returns `v`, so the loop ran `v` times; the pointer load returns `p`
  have hnv : n0 = v := read_v (KDecoded.is_of decoded hd) hG hB hG0 hB0 hv (hc.valid) hx hadm
    (th := KLaunch.th0 hG0 hB0) (by rw [hr]; simp [recs0, pre]) hn0
  subst n0
  obtain ⟨hv1, hmv⟩ := loop_count hv hg hm
  subst m
  obtain ⟨x1, rfl, hx1⟩ := Solo.read hx hs hadm (i := 9 + 4 * v) (fp := p1) (u := w)
    (by rw [hr, pos0]; simp) (by rw [hr, pos0]; simp +contextual +arith) p (init_p1 (KDecoded.is_of decoded hd))
  have hn1' : n1 = p := by simp [Loaded, p1] at hn1 hx1 hp64 ⊢; omega
  rw [hn1', Nat.mod_eq_of_lt hp64, bytes_word hd hℓ hA hp ho hal] at hls
  cases hls
  obtain ⟨st, -, hw, hi, hfp, hwv, hco, honly⟩ := Solo.write_only hx hs hadm (i := 11 + 4 * v) (fp := word a off)
    (n := cnt v % 2 ^ (8 * 4)) (by rw [hr, pos0]; simp) (by rw [hr, pos0]; simp +contextual)
  have hsafe := Solo.safe hx hs hadm
    (fun i fp u hm l hl => by
      rw [hr, pos0] at hm; simp at hm
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hl
      rcases hm with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
      · rw [init_p0 (KDecoded.is_of decoded hd) j l hj]; simp
      · rw [init_p1 (KDecoded.is_of decoded hd) j l hj]; simp)
  exact ⟨hsafe.1, hsafe.2, st, hw, hi, hfp, by rw [hwv, cnt_val hv1], hco, honly⟩

#print axioms loop_exit

/-- **`k2` is not undefined, for every 1-D launch the contract admits whose second argument `p` points to a 4-byte-aligned word inside an allocation (`hA`, `hp`, `ho`, `hal`)**: no admitted execution of runs of its threads
stopped anywhere, with records issued past failed lines (each step isolates its records, `isolated`), leaves a thread
where no step is valid. The store is the one step that could fail (its address must
name bytes): an admitted execution has no non-initial write before it, so the pointer load returns `p`, whose word has
bytes. The loop always steps. -/
theorem defined : ¬((launch G B v p allocs).prog d).Undefined := by
  rw [Prog.undefined_iff_of_isolated (isolated (KDecoded.is_of decoded hd))]
  rintro ⟨runs, ⟨hrun, -⟩, hstuck, E, X, hx, hadm⟩
  obtain ⟨hG0, hG, hB0, hB⟩ := KLaunch.line_shape hℓ
  have hp64 := p_lt hd hℓ hA hp ho hal
  have hs := (threads (KDecoded.is_of decoded hd)).solo hG hB plain hG0 hB0 hrun
  refine Prog.not_stuck (fun th => (threads (KDecoded.is_of decoded hd)).th_inv hG hB th) (fun th s hAs hxs => ?_)
    hstuck
  refine (fun ⟨r, s', hv, _⟩ => ⟨r, s', hv⟩)
    ((threads (KDecoded.is_of decoded hd)).th_progress hG hB th (fun _ => .num 0) hAs hxs fun hpc => ?_)
  -- at the store, thread `(0, 0)`'s pointer load read `p`: no store came before it
  obtain ⟨-, -, hA'⟩ := hAs
  rw [hpc] at hA'; simp only [ann] at hA'
  obtain ⟨h0, h1, u, w, n0, n1, m, -, hn1, -, -, -, h10, hrs⟩ := hA'
  obtain rfl : th = KLaunch.th0 hG0 hB0 := Prod.ext (Fin.ext h0) (Fin.ext h1)
  have hpre : runs (KLaunch.th0 hG0 hB0) <+: recs0 u w m [] := hrs ▸ prefix_recs0 ⟨_, rfl⟩
  have hget : (runs (KLaunch.th0 hG0 hB0))[9 + 4 * m]? = some (ld1 w) := by
    rw [hrs, show 9 + 4 * m = 7 + 4 * m + 2 by omega, get_after]; rfl
  obtain ⟨x1, rfl, hx1⟩ := Solo.read hx hs hadm (mem_positions hget) (fun i' fp' n hw hlt => by
      obtain ⟨h, hlen⟩ := positions_prefix hpre hw
      rw [pos0] at h; simp at h
      rw [hrs] at hlen; simp [pre, loopR] at hlen; omega) p (init_p1 (KDecoded.is_of decoded hd))
  have hn1' : n1 = p := by simp [Loaded, p1] at hn1 hx1 hp64 ⊢; omega
  rw [num_disp h10, hn1', Nat.mod_eq_of_lt hp64]; simp [bytes_word hd hℓ hA hp ho hal]

#print axioms defined

omit hA hp ho hal in
/-- **`k2-loop-exit` does not hang** (`Prog.Hangs`), for every 1-D launch the contract admits, over every run of its threads
stopped anywhere: one thread alone accesses memory, and nothing blocks (`Solo.not_hangs`). -/
theorem not_hangs : ¬((launch G B v p allocs).prog d).Hangs := by
  obtain ⟨hG0, hG, hB0, hB⟩ := KLaunch.line_shape hℓ
  exact Solo.not_hangs fun _ hrun => (threads (KDecoded.is_of decoded hd)).solo hG hB plain hG0 hB0 hrun

#print axioms not_hangs

/-- **`k2` is realizable, for every 1-D launch the contract admits whose second argument `p` points to a 4-byte-aligned word inside an allocation (`hA`, `hp`, `ho`, `hal`) and whose first argument keeps the count from wrapping**
(`v + 1 < 2^32`): a complete run of every thread (thread `(0, 0)` loads `v` and `p`, iterates `v` times and stores
`v + 1` to the word, every other thread exits), meeting no warp instance, has an admitted execution (`Real.X`), in
which the store writes `v + 1` to the word. -/
theorem realizable (hv1 : v + 1 < 2 ^ 32) : ∃ runs, ((launch G B v p allocs).prog d).Complete runs ∧
    ((launch G B v p allocs).prog d).Met runs ∧
    ∃ (E : Type) (X : Exec (ids (Fin (launch G B v p allocs).nctas × Fin (launch G B v p allocs).nthreads) Nat Nat Loc) E),
      ((launch G B v p allocs).prog d).Executes runs X ∧ X.Admitted ∧
      ∃ st, X.Writes st ∧ ¬X.IsInit st ∧ X.fp st = word a off ∧ X.wv st = .num (v + 1) := by
  obtain ⟨hG0, hG, hB0, hB⟩ := KLaunch.line_shape hℓ
  have hp64 := p_lt hd hℓ hA hp ho hal
  have hf0 : (launch G B v p allocs).inits d p0 = .num v := KLaunch.inits_eq (init_p0 (KDecoded.is_of decoded hd)) (by simpa [p0] using (v_lt (KDecoded.is_of decoded hd) hℓ))
  have hf1 : (launch G B v p allocs).inits d p1 = .num p := KLaunch.inits_eq (init_p1 (KDecoded.is_of decoded hd)) (by simpa [p1] using hp64)
  -- every thread runs to its exit, its loads reading `v` and `p`: the loop runs `v` times
  obtain ⟨runs, hc, hq⟩ := KLaunch.choose_runs (ℓ := launch G B v p allocs) (Q := ReadsBy ((launch G B v p allocs).inits d)) fun th => by
    have hb := ((threads (KDecoded.is_of decoded hd)).th_inv hG hB th).run_bound
      (N := N v) (B := 13 + 4 * v)
      (fun hA hN => len_le (fun _ _ hn h => (passed_gt (by omega) h).trans hn) hA hN)
    obtain ⟨rs, s, g, hxs, -, hq⟩ := hb.exists_complete (ReadsBy ((launch G B v p allocs).inits d))
      (fun rs hq u n0 hu hn0 => by
        obtain rfl : u = .num v := (hq _ hu p0 u rfl).trans hf0
        simp [Loaded] at hn0; omega)
      fun s rs hAs hq hxs => (threads (KDecoded.is_of decoded hd)).th_progress hG hB th _ hAs hxs fun hpc => by
        obtain ⟨-, -, hA'⟩ := hAs
        rw [hpc] at hA'; simp only [ann] at hA'
        obtain ⟨-, -, u, w, n0, n1, m, -, hn1, -, -, -, h10, rfl⟩ := hA'
        obtain rfl : w = .num p := (hq (ld1 w) (by simp) p1 w rfl).trans hf1
        have : n1 = p := by simp [Loaded] at hn1 hp64 ⊢; omega
        rw [num_disp h10, this, Nat.mod_eq_of_lt hp64]; simp [bytes_word hd hℓ hA hp ho hal]
    exact ⟨rs, s, g, hxs, hq⟩
  have hs := (threads (KDecoded.is_of decoded hd)).solo hG hB plain hG0 hB0 hc.valid
  obtain ⟨s, g, hxs⟩ := hc.run (hc.not_cancels ((KDecoded.is_of decoded hd).noCancel (by simp [body]))) (KLaunch.th0 hG0 hB0)
  rcases (threads (KDecoded.is_of decoded hd)).th_exited hG hB _ g hxs with
    ⟨-, -, u, w, n0, n1, m, ls, hn0, hn1, hg, hm, hls, hr⟩ | ⟨h, -⟩
  swap; · exact absurd ⟨rfl, rfl⟩ h
  have hmem : ∀ r ∈ recs0 u w m ls, ReadsBy ((launch G B v p allocs).inits d) r := hr ▸ hq _
  obtain rfl : u = .num v := (hmem (ld0 u) (by simp [recs0, pre]) p0 u rfl).trans hf0
  obtain rfl : w = .num p := (hmem (ld1 w) (by simp [recs0, post]) p1 w rfl).trans hf1
  have hnv : n0 = v := by simp [Loaded] at hn0 ⊢; omega
  have hmv : m = v := (loop_count (by omega) hg hm).2.trans hnv
  have hn1' : n1 = p := by simp [Loaded] at hn1 hp64 ⊢; omega
  rw [hn1', Nat.mod_eq_of_lt hp64, bytes_word hd hℓ hA hp ho hal] at hls
  cases hls
  have hadm := Real.solo_admitted hs fun i fp u hm => by
    rw [hr, pos0] at hm; simp at hm
    rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨by rw [hr, pos0]; simp +contextual +arith, by simp [p0],
        (List.nodup_range).map fun _ _ h => by cases h; rfl, KLaunch.init_num (init_p0 (KDecoded.is_of decoded hd)), hf0.symm⟩
    · exact ⟨by rw [hr, pos0]; simp +contextual +arith, by simp [p1],
        (List.nodup_range).map fun _ _ h => by cases h; rfl, KLaunch.init_num (init_p1 (KDecoded.is_of decoded hd)), hf1.symm⟩
  have hx := Real.executes (P := (launch G B v p allocs).prog d) fun t r hr => StepOut.Closed.of_nil (hs.plain t r hr).1
  obtain ⟨st, -, hw, hi, hfp, hwv, -⟩ := Solo.write_only hx hs hadm (i := 11 + 4 * m) (fp := word a off)
    (n := cnt m % 2 ^ (8 * 4)) (by rw [hr, pos0]; simp) (by rw [hr, pos0]; simp +contextual)
  exact ⟨runs, hc, KLaunch.met_plain hs.plain, _, _, hx, hadm, st, hw, hi, hfp, by rw [hwv, hmv, cnt_val hv1]⟩

#print axioms realizable

end Thm

end Lachesis.K2
