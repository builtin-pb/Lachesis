import Proofs.Small.K4.Theorem

/-!
# `kernels/k4-row-scan.neg.ptx`, refuted against `K4.Output`, from its text for every 1-D launch

The twin of `k4-row-scan` that stores the running sum before adding the element: the output's element `i` is the sum
of the elements before `i`, not up to `i`, so element 0 is 0, whatever the input. Where `0 < n` and `+0` is not a value
PTX gives `add.rn.f32` on `+0` and input element 0 (`add.gives [0, elem … 0] 0 = false`, for instance `1.0`,
`refuted_one`), every admitted execution contradicts `K4.Output` (`¬Output … X`).

The twin's code is `K4`'s with lines 19–21 permuted, so its thread layer is its own (an iteration's records and their
positions, `recsN` and `mem_pos0`), on `K4`'s pieces (the iterations' bytes `Its`, the registers `H`, the parameters,
the elements' bytes, `elem`, `co_last_word`, and `Output`); its annotation adds the first iteration's stored sum, 0
(`Z`).

**The theorems**, for the code `decodeKernelText` gives the file's text and every 1-D launch the contract admits with
`K4.scan`'s premises and `0 < n`:
* `neg_zero`: every admitted execution of every complete run has no fault, and the coherence-last write of the
  output's element 0 is a store of 0;
* `neg_scan`: where `add.gives [0, elem … 0] 0 = false`, every admitted execution of every complete run has no fault
  and satisfies `¬Output … X`;
* `refuted` (and `refuted_one` on input element 0 equal to `1.0`, `0x3f800000`): where no store comes before a load of
  its bytes (`K4.realizable`'s `hdis`) and `add.gives [0, elem … 0] 0 = false`, a complete run with an admitted
  execution satisfying `¬Output … X` exists.
-/

namespace Lachesis.K4Neg

open Lachesis Lachesis.Exec
open Lachesis.Front hiding flag R
open Lachesis.K1 (e stw ex recs1 flag word)
open Lachesis.K4 (params p0 p1 p2 ld0 ld1 ld2 ldx pre ge off addr add It Its H ge_zero loop_lt its_snoc its_nil launch
  init_p0 init_p1 init_p2 n_lt ptr_lt bytes_in bytes_out mem_word word_apart word_nodup elem co_last_word Output)

set_option linter.unusedSectionVars false

/-- The file's text. -/
def text : String := include_str "../../../../kernels/k4-row-scan.neg.ptx"

/-- `K4.body` with the store (line 18) before the `add.rn.f32` (line 19). -/
def body : List (Guard Reg × Instr Reg) :=
  [(none, .alu .mov 2 [.reg 0]), (none, .alu .mov 3 [.reg 1]), (none, .alu (.or 32) 4 [.reg 3, .reg 2]),
   (none, .alu (.setp .ne 32 true) 5 [.reg 4, .imm 0]), (some (5, true), .bra 22),
   (none, .ld .weak (.sp .param) 4 [6] (.imm (2 ^ 18))),
   (none, .ld .weak (.sp .param) 8 [7] (.imm (2 ^ 18 * 2))),
   (none, .ld .weak (.sp .param) 8 [8] (.imm (2 ^ 18 * 3))),
   (none, .alu .mov 9 [.reg 7]), (none, .alu .mov 10 [.reg 8]), (none, .alu .mov 11 [.imm 0]),
   (none, .alu .mov 12 [.imm 0]),
   (none, .alu (.setp .ge 32 false) 13 [.reg 12, .reg 6]), (some (13, true), .bra 22),
   (none, .alu (.mulWide 32 false) 14 [.reg 12, .imm 4]), (none, .alu (.add 64) 15 [.reg 9, .reg 14]),
   (none, .ld .weak (.sp .global) 4 [16] (.disp 15 64 0)), (none, .alu (.add 64) 17 [.reg 10, .reg 14]),
   (none, .st .weak (.sp .global) 4 (.disp 17 64 0) [.reg 11]), (none, .alu (.flt .add Float.f32 1 .rn false false) 11 [.reg 11, .reg 16]),
   (none, .alu (.add 32) 12 [.reg 12, .imm 1]), (none, .bra 12), (none, .exit), (none, .exit)]

/-- **The decode, from the file's text** (as `K1`'s). -/
theorem decoded : checkText text body [.ctaid .x, .tid .x] params = true := by native_decide

/-- An iteration's records: the store (sixth) before the `add.rn.f32`. -/
def recsN (it : It) : List (StepOut Loc) := [e, e, e, e, ldx it.inp it.x, e, stw it.out it.f, e, e, e]
def loopR (xs : List It) : List (StepOut Loc) := xs.flatMap recsN
def recs0 (u w1 w2 : Val) (xs : List It) : List (StepOut Loc) := pre u w1 w2 ++ loopR xs ++ [e, e, ex]

/-- The sum `f` is the start's, 0, before the first iteration, which stored it. -/
def Z (f : Nat) (xs : List It) : Prop := (xs = [] → f = 0) ∧ ∀ it, xs[0]? = some it → it.f = 0

theorem z_snoc {f f0 : Nat} {xs : List It} {it : It} (h : Z f0 xs) (hf : it.f = f0) : Z f (xs ++ [it]) := by
  refine ⟨fun h' => by simp at h', fun it' h' => ?_⟩
  rcases xs with _ | ⟨y, ys⟩
  · simp at h'; subst h'; rw [hf]; exact h.1 rfl
  · simp at h'; exact h.2 _ (by simp [h'])

theorem loopR_snoc (xs : List It) (it : It) : loopR (xs ++ [it]) = loopR xs ++ recsN it := by simp [loopR]

/-- **The code's annotation**, line by line (`K4.ann`'s, the loop's lines 19–23 in the twin's order, and `Z`). -/
def ann (env : Env Reg Loc) (c t : Nat) : Nat → TState Reg → List (StepOut Loc) → Prop
  | 0, s, rs => rs = [] ∧ s.regs 0 = some c ∧ s.regs 1 = some t
  | 1, s, rs => rs = [e] ∧ s.regs 1 = some t ∧ s.regs 2 = some c
  | 2, s, rs => rs = [e, e] ∧ s.regs 2 = some c ∧ s.regs 3 = some t
  | 3, s, rs => rs = [e, e, e] ∧ s.regs 4 = some (AluOp.apply (.or 32) [t, c])
  | 4, s, rs => rs = [e, e, e, e] ∧ s.regs 5 = some (if c = 0 ∧ t = 0 then 0 else 1)
  | 5, _, rs => c = 0 ∧ t = 0 ∧ rs = [e, e, e, e, e]
  | 6, s, rs => c = 0 ∧ t = 0 ∧ ∃ u n0, Loaded 4 u n0 ∧ s.regs 6 = some n0 ∧ rs = [e, e, e, e, e, ld0 u]
  | 7, s, rs => c = 0 ∧ t = 0 ∧ ∃ u w1 n0 n1, Loaded 4 u n0 ∧ Loaded 8 w1 n1 ∧ s.regs 6 = some n0 ∧
      s.regs 7 = some n1 ∧ rs = [e, e, e, e, e, ld0 u, ld1 w1]
  | 8, s, rs => c = 0 ∧ t = 0 ∧ ∃ u w1 w2 n0 n1 n2, Loaded 4 u n0 ∧ Loaded 8 w1 n1 ∧ Loaded 8 w2 n2 ∧
      s.regs 6 = some n0 ∧ s.regs 7 = some n1 ∧ s.regs 8 = some n2 ∧ rs = (pre u w1 w2).take 8
  | 9, s, rs => c = 0 ∧ t = 0 ∧ ∃ u w1 w2 n0 n1 n2, Loaded 4 u n0 ∧ Loaded 8 w1 n1 ∧ Loaded 8 w2 n2 ∧
      s.regs 6 = some n0 ∧ s.regs 9 = some n1 ∧ s.regs 8 = some n2 ∧ rs = (pre u w1 w2).take 9
  | 10, s, rs => c = 0 ∧ t = 0 ∧ ∃ u w1 w2 n0 n1 n2, Loaded 4 u n0 ∧ Loaded 8 w1 n1 ∧ Loaded 8 w2 n2 ∧
      s.regs 6 = some n0 ∧ s.regs 9 = some n1 ∧ s.regs 10 = some n2 ∧ rs = (pre u w1 w2).take 10
  | 11, s, rs => c = 0 ∧ t = 0 ∧ ∃ u w1 w2 n0 n1 n2, H env s u w1 w2 n0 n1 n2 0 [] ∧ rs = (pre u w1 w2).take 11
  | 12, s, rs => c = 0 ∧ t = 0 ∧ ∃ u w1 w2 n0 n1 n2 f xs, H env s u w1 w2 n0 n1 n2 f xs ∧ Z f xs ∧
      s.regs 12 = some xs.length ∧ rs = pre u w1 w2 ++ loopR xs
  | 13, s, rs => c = 0 ∧ t = 0 ∧ ∃ u w1 w2 n0 n1 n2 f xs, H env s u w1 w2 n0 n1 n2 f xs ∧ Z f xs ∧
      s.regs 12 = some xs.length ∧ s.regs 13 = some (ge xs.length n0) ∧ rs = pre u w1 w2 ++ loopR xs ++ [e]
  | 14, s, rs => c = 0 ∧ t = 0 ∧ ∃ u w1 w2 n0 n1 n2 f xs, H env s u w1 w2 n0 n1 n2 f xs ∧ Z f xs ∧
      s.regs 12 = some xs.length ∧ ge xs.length n0 = 0 ∧ rs = pre u w1 w2 ++ loopR xs ++ [e, e]
  | 15, s, rs => c = 0 ∧ t = 0 ∧ ∃ u w1 w2 n0 n1 n2 f xs, H env s u w1 w2 n0 n1 n2 f xs ∧ Z f xs ∧
      s.regs 12 = some xs.length ∧ ge xs.length n0 = 0 ∧ s.regs 14 = some (off xs.length) ∧
      rs = pre u w1 w2 ++ loopR xs ++ [e, e, e]
  | 16, s, rs => c = 0 ∧ t = 0 ∧ ∃ u w1 w2 n0 n1 n2 f xs, H env s u w1 w2 n0 n1 n2 f xs ∧ Z f xs ∧
      s.regs 12 = some xs.length ∧ ge xs.length n0 = 0 ∧ s.regs 14 = some (off xs.length) ∧
      s.regs 15 = some (addr n1 xs.length) ∧ rs = pre u w1 w2 ++ loopR xs ++ [e, e, e, e]
  | 17, s, rs => c = 0 ∧ t = 0 ∧ ∃ u w1 w2 n0 n1 n2 f xs ls x n, H env s u w1 w2 n0 n1 n2 f xs ∧ Z f xs ∧
      s.regs 12 = some xs.length ∧ ge xs.length n0 = 0 ∧ s.regs 14 = some (off xs.length) ∧
      env.bytes (.sp .global) 4 4 (addr n1 xs.length) = some ls ∧ Loaded 4 x n ∧ s.regs 16 = some n ∧
      rs = pre u w1 w2 ++ loopR xs ++ [e, e, e, e, ldx ls x]
  | 18, s, rs => c = 0 ∧ t = 0 ∧ ∃ u w1 w2 n0 n1 n2 f xs ls x n, H env s u w1 w2 n0 n1 n2 f xs ∧ Z f xs ∧
      s.regs 12 = some xs.length ∧ ge xs.length n0 = 0 ∧ s.regs 17 = some (addr n2 xs.length) ∧
      env.bytes (.sp .global) 4 4 (addr n1 xs.length) = some ls ∧ s.regs 16 = some n ∧
      rs = pre u w1 w2 ++ loopR xs ++ [e, e, e, e, ldx ls x, e]
  | 19, s, rs => c = 0 ∧ t = 0 ∧ ∃ u w1 w2 n0 n1 n2 f xs ls x n ls', H env s u w1 w2 n0 n1 n2 f xs ∧ Z f xs ∧
      s.regs 12 = some xs.length ∧ ge xs.length n0 = 0 ∧ env.bytes (.sp .global) 4 4 (addr n1 xs.length) = some ls ∧
      env.bytes (.sp .global) 4 4 (addr n2 xs.length) = some ls' ∧ s.regs 16 = some n ∧
      rs = pre u w1 w2 ++ loopR xs ++ [e, e, e, e, ldx ls x, e, stw ls' f]
  | 20, s, rs => c = 0 ∧ t = 0 ∧ ∃ u w1 w2 n0 n1 n2 f xs ls x ls' f0, H env s u w1 w2 n0 n1 n2 f xs ∧ Z f0 xs ∧
      s.regs 12 = some xs.length ∧ ge xs.length n0 = 0 ∧ env.bytes (.sp .global) 4 4 (addr n1 xs.length) = some ls ∧
      env.bytes (.sp .global) 4 4 (addr n2 xs.length) = some ls' ∧
      rs = pre u w1 w2 ++ loopR xs ++ [e, e, e, e, ldx ls x, e, stw ls' f0, e]
  | 21, s, rs => c = 0 ∧ t = 0 ∧ ∃ u w1 w2 n0 n1 n2 f xs ls x ls' f0, H env s u w1 w2 n0 n1 n2 f xs ∧ Z f0 xs ∧
      s.regs 12 = some (AluOp.apply (.add 32) [xs.length, 1]) ∧ ge xs.length n0 = 0 ∧
      env.bytes (.sp .global) 4 4 (addr n1 xs.length) = some ls ∧
      env.bytes (.sp .global) 4 4 (addr n2 xs.length) = some ls' ∧
      rs = pre u w1 w2 ++ loopR xs ++ [e, e, e, e, ldx ls x, e, stw ls' f0, e, e]
  | 22, _, rs => (c = 0 ∧ t = 0 ∧ ∃ u w1 w2 n0 n1 n2 xs, Loaded 4 u n0 ∧ Loaded 8 w1 n1 ∧ Loaded 8 w2 n2 ∧
      xs.length ≤ n0 % 2 ^ 32 ∧ Its env n1 n2 xs ∧ (∀ it, xs[0]? = some it → it.f = 0) ∧ ge xs.length n0 ≠ 0 ∧
      rs = pre u w1 w2 ++ loopR xs ++ [e, e]) ∨ (¬(c = 0 ∧ t = 0) ∧ rs = [e, e, e, e, e])
  | 24, _, rs => (c = 0 ∧ t = 0 ∧ ∃ u w1 w2 n0 n1 n2 xs, Loaded 4 u n0 ∧ Loaded 8 w1 n1 ∧ Loaded 8 w2 n2 ∧
      xs.length ≤ n0 % 2 ^ 32 ∧ Its env n1 n2 xs ∧ (∀ it, xs[0]? = some it → it.f = 0) ∧ ge xs.length n0 ≠ 0 ∧
      rs = recs0 u w1 w2 xs) ∨ (¬(c = 0 ∧ t = 0) ∧ rs = recs1)
  | _, _, _ => False

section Thread

variable {env : Env Reg Loc} {d : KDecoded} {vals : PTX.SReg → Nat} (hk : KEnv env d vals)
  (hD : d.Is body [.ctaid .x, .tid .x] params)
include hk hD

theorem bytes_p0 : env.bytes (.sp .param) 4 4 (2 ^ 18) = some p0 := hk.bytes_is hD (q := params[0]) (by simp [params])
theorem bytes_p1 : env.bytes (.sp .param) 8 8 (2 ^ 18 * 2) = some p1 :=
  hk.bytes_is hD (q := params[1]) (by simp [params])
theorem bytes_p2 : env.bytes (.sp .param) 8 8 (2 ^ 18 * 3) = some p2 :=
  hk.bytes_is hD (q := params[2]) (by simp [params])

set_option maxHeartbeats 2000000 in
/-- **The annotation holds of every run**. -/
theorem annot (hc : vals (.ctaid .x) < 2 ^ 32) (ht : vals (.tid .x) < 2 ^ 32) : Inv env (KAnn 24 (ann env (vals (.ctaid .x)) (vals (.tid .x)))) := by
  have hcode := hk.code_is hD
  have hp0 := bytes_p0 hk hD
  have hp1 := bytes_p1 hk hD
  have hp2 := bytes_p2 hk hD
  refine ⟨⟨rfl, by simp [Env.start, hk.entry], by simp [Env.start, hk.entry, ann, hk.initial_is hD]⟩, ?_⟩
  rintro s rs r s' ⟨hf, hle, hA⟩ hv
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle
  interval_cases k
  all_goals try (simp [ann] at hA; done)
  all_goals try (kstep hcode hpc hv [KAnn, ann, H, Z, TState.adv, TState.set, TState.num, TState.val, e, ld0, ld1, ld2,
    ldx,
    stw, recs0, recs1, body, pre, ex, flag]; done)
  · -- 11: `mov.u32 %r5, 0`, the loop's start: no iteration done
    obtain ⟨rfl, -, rfl⟩ := valid_alu (by rw [hcode, hpc]; rfl) hv
    simp only [ann] at hA
    obtain ⟨h0, h1, u, w1, w2, n0, n1, n2, ⟨hn0, hn1, hn2, h6, h9, h10, h11, -, -⟩, rfl⟩ := hA
    refine ⟨hf, by simp [TState.adv, TState.set, hpc], ?_⟩
    simp only [TState.adv, TState.set, hpc, ann, H]
    exact ⟨h0, h1, u, w1, w2, n0, n1, n2, 0, [], ⟨hn0, hn1, hn2, by simp [h6], by simp [h9], by simp [h10],
      by simp [h11], by simp, its_nil⟩, by simp [Z], by simp [TState.num, TState.val, AluOp.apply],
      by simp [pre, loopR, e]⟩
  · -- 21: the branch back to the test, one more iteration
    obtain ⟨⟨⟩, hb⟩ := valid_line (by rw [hcode, hpc]; rfl) hv
    simp only [Instr.step, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp only [ann] at hA
    obtain ⟨h0, h1, u, w1, w2, n0, n1, n2, f, xs, ls, x, ls', f0, ⟨hn0, hn1, hn2, h6, h9, h10, h11, hlen, hits⟩, hz,
      h12, hg, hi, ho, rfl⟩ := hA
    have hm : n0 % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have hlt := (ge_zero (by omega)).1 hg
    exact ⟨hf, by simp, h0, h1, u, w1, w2, n0, n1, n2, f, xs ++ [⟨ls, x, ls', f0⟩],
      ⟨hn0, hn1, hn2, h6, h9, h10, h11, by simp; omega, its_snoc hits hi ho⟩, z_snoc hz rfl,
      by rw [h12]; simp [AluOp.apply]; omega, by simp [loopR_snoc, recsN, e]⟩

set_option maxHeartbeats 2000000 in
/-- **Progress**: at every annotated state not exited a step is valid, its loads reading what `f` picks, the input's
load and the output's store where their addresses name bytes. -/
theorem progress (f : List Loc → Val) {s : TState Reg} {rs : List (StepOut Loc)}
    (hA : KAnn 24 (ann env (vals (.ctaid .x)) (vals (.tid .x))) s rs)
    (hx : ¬Exited env s) (hld : s.pc = 16 → (env.bytes (.sp .global) 4 4 (s.num env (.disp 15 64 0))).isSome)
    (hst : s.pc = 18 → (env.bytes (.sp .global) 4 4 (s.num env (.disp 17 64 0))).isSome) :
    ∃ r s', Valid env s r s' ∧ ReadsBy f r := by
  have hcode := hk.code_is hD
  have hp0 := bytes_p0 hk hD
  have hp1 := bytes_p1 hk hD
  have hp2 := bytes_p2 hk hD
  obtain ⟨hf, hle, hA⟩ := hA
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle
  interval_cases k
  all_goals try (simp [ann] at hA; done)
  -- 21: `add.rn.f32`, a value PTX gives
  on_goal 20 =>
    simp only [ann, H] at hA
    obtain ⟨n, hn⟩ := AluOp.exists_gives_f32 .add .rn false false [s.num env (.reg 11), s.num env (.reg 16)]
    refine progress_at hcode hpc (ReadsBy f) ⟨n, ⟨[], []⟩, (s.set 11 n).adv, ?_, by simp [ReadsBy]⟩
    obtain ⟨-, -, _, _, _, _, _, _, _, _, _, _, _, _, ⟨-, -, -, -, -, -, h11, -⟩, -, -, -, -, -, hr, -⟩ := hA
    simp only [TState.num, TState.val, h11, hr, Option.getD_some] at hn
    simp [step, hf, Guard.eval, Instr.step, TState.val, AluOp.arity, Float.Arith.arity, hn, h11, hr]
  all_goals kprog hcode hpc (ReadsBy f) [KAnn, ann, H, Exited, body]

end Thread

/-- **The kernel's threads** (`KThreads`): the annotation, and progress where the input's load's and the output's
store's addresses name bytes. -/
theorem threads {d : KDecoded} (hD : d.Is body [.ctaid .x, .tid .x] params) :
    KThreads d 24 ann fun env s => (s.pc = 16 → (env.bytes (.sp .global) 4 4 (s.num env (.disp 15 64 0))).isSome) ∧
      (s.pc = 18 → (env.bytes (.sp .global) 4 4 (s.num env (.disp 17 64 0))).isSome) :=
  ⟨fun _ _ hk => by simp [hk.code_is hD, body], fun _ _ hk hc ht => annot hk hD hc ht,
    fun _ _ hk f _ _ hA hx hP => progress hk hD f hA hx hP.1 hP.2⟩

theorem loopR_length (xs : List It) : (loopR xs).length = 10 * xs.length := by
  simp only [loopR, List.length_flatMap, recsN, List.length_cons, List.length_nil]
  simp [Nat.mul_comm]

/-- A run of the annotation has at most `15 + 10·2^32` records, as `K4.len_le`. -/
theorem len_le {env : Env Reg Loc} {c t : Nat} {s : TState Reg} {rs : List (StepOut Loc)}
    (hA : KAnn 24 (ann env c t) s rs) :
    rs.length ≤ 15 + 10 * 2 ^ 32 := by
  obtain ⟨-, hle, hA⟩ := hA
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle
  interval_cases k
  all_goals simp only [ann, H] at hA
  all_goals ((try casesm* _ ∧ _, ∃ _, _, _ ∨ _) <;> subst_vars <;>
    simp only [List.length_append, loopR_length, pre, recs0, recs1, List.length_take, List.length_cons,
      List.length_nil] <;> omega)

theorem plain_loop {ℓ : KLaunch} {d : KDecoded} {c t n1 n2 : Nat} {xs : List It} (h : Its (ℓ.env d c t) n1 n2 xs) :
    ∀ r ∈ loopR xs, r.Plain := by
  intro r hr
  simp only [loopR, List.mem_flatMap] at hr
  obtain ⟨it, hit, hr⟩ := hr
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hit
  obtain ⟨hi, ho⟩ := h j it hj
  simp only [recsN, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact ⟨rfl, .inl rfl⟩
    | exact ⟨rfl, .inr ⟨_, rfl, .inr ⟨_, KLaunch.bytes_plain ℓ d c t _ _ _ hi, .inl ⟨_, rfl⟩⟩⟩⟩
    | exact ⟨rfl, .inr ⟨_, rfl, .inr ⟨_, KLaunch.bytes_plain ℓ d c t _ _ _ ho, .inr ⟨_, rfl⟩⟩⟩⟩

set_option maxHeartbeats 2000000 in
/-- The records of a launch's thread are plain, and none but thread `(0, 0)` accesses memory. -/
theorem plain {ℓ : KLaunch} {d : KDecoded} {c t : Nat} {s : TState Reg} {rs : List (StepOut Loc)}
    (hA : KAnn 24 (ann (ℓ.env d c t) c t) s rs) :
    (∀ r ∈ rs, r.Plain) ∧ (¬(c = 0 ∧ t = 0) → ∀ r ∈ rs, r.own = [] ∨ r.own = [[.exit]]) := by
  obtain ⟨-, hle, hA⟩ := hA
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle
  interval_cases k <;> simp only [ann, H, Z] at hA
  all_goals try casesm* _ ∨ _, _ ∧ _, ∃ _, _
  all_goals subst_vars
  all_goals try have hl := plain_loop ‹Its _ _ _ _›
  all_goals simp_all [StepOut.Plain, Ev.Plain, e, ld0, ld1, ld2, ldx, stw, ex, recs0, recs1, p0, p1, p2, pre, Z,
    List.forall_mem_append, or_imp, forall_and]
  all_goals first
    | simpa using KLaunch.bytes_plain _ _ _ _ _ _ _ ‹_›
    | exact ⟨KLaunch.bytes_plain _ _ _ _ _ _ _ ‹_›, KLaunch.bytes_plain _ _ _ _ _ _ _ ‹_›⟩

theorem mem_pos0 (u w1 w2 : Val) (xs : List It) (x : Nat × Nat × Nat × Ev Loc) :
    x ∈ positions (recs0 u w1 w2 xs) ↔ x = (5, 0, 0, .acc ⟨p0, .read .weak .ret u⟩) ∨
      x = (6, 0, 0, .acc ⟨p1, .read .weak .ret w1⟩) ∨ x = (7, 0, 0, .acc ⟨p2, .read .weak .ret w2⟩) ∨
      (∃ j it, xs[j]? = some it ∧ (x = (16 + 10 * j, 0, 0, .acc ⟨it.inp, .read .weak .ret it.x⟩) ∨
        x = (18 + 10 * j, 0, 0, .acc ⟨it.out, .write .weak (it.f % 2 ^ (8 * 4))⟩))) ∨
      x = (14 + 10 * xs.length, 0, 0, .exit) := by
  have h0 : posFrom 0 (pre u w1 w2) = [(5, 0, 0, .acc ⟨p0, .read .weak .ret u⟩), (6, 0, 0, .acc ⟨p1, .read .weak .ret w1⟩),
      (7, 0, 0, .acc ⟨p2, .read .weak .ret w2⟩)] := rfl
  have h3 : posFrom (12 + 10 * xs.length) [e, e, ex] = [(14 + 10 * xs.length, 0, 0, .exit)] := by
    simp [posFrom, e, ex, List.zipIdx_cons]; omega
  have hp : (pre u w1 w2).length = 12 := rfl
  rw [positions, recs0, posFrom_append, posFrom_append, h0, List.length_append, loopR_length, hp,
    show 0 + 12 = 12 from rfl, show 0 + (12 + 10 * xs.length) = 12 + 10 * xs.length by omega, h3]
  have hrecs : ∀ m (it : It), posFrom m (recsN it) = [(m + 4, 0, 0, .acc ⟨it.inp, .read .weak .ret it.x⟩),
      (m + 6, 0, 0, .acc ⟨it.out, .write .weak (it.f % 2 ^ (8 * 4))⟩)] := fun m it => by
    simp [posFrom, recsN, e, ldx, stw, List.zipIdx_cons]
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, loopR,
    mem_posFrom_flatMap (f := recsN) (k := 10) (fun _ => rfl), hrecs]
  constructor
  · rintro (((h | h | h) | ⟨j, it, hj, h | h⟩) | h)
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inl h))
    · exact .inr (.inr (.inr (.inl ⟨j, it, hj, .inl (by rw [h]; congr 1; omega)⟩)))
    · exact .inr (.inr (.inr (.inl ⟨j, it, hj, .inr (by rw [h]; congr 1; omega)⟩)))
    · exact .inr (.inr (.inr (.inr h)))
  · rintro (h | h | h | ⟨j, it, hj, h | h⟩ | h)
    · exact .inl (.inl (.inl h))
    · exact .inl (.inl (.inr (.inl h)))
    · exact .inl (.inl (.inr (.inr h)))
    · exact .inl (.inr ⟨j, it, hj, .inl (by rw [h]; congr 1; omega)⟩)
    · exact .inl (.inr ⟨j, it, hj, .inr (by rw [h]; congr 1; omega)⟩)
    · exact .inr h

/-- The complete run's stores are the iterations', at positions from 18 on. -/
theorem mem_pos0_write {u w1 w2 : Val} {xs : List It} {i : Nat} {fp : List Loc} {m : Nat}
    (h : (i, 0, 0, .acc ⟨fp, .write .weak m⟩) ∈ positions (recs0 u w1 w2 xs)) :
    ∃ j it, xs[j]? = some it ∧ i = 18 + 10 * j ∧ fp = it.out := by
  rw [mem_pos0] at h
  simp only [Prod.mk.injEq, Ev.acc.injEq, Access.mk.injEq, reduceCtorEq, and_false, false_and, false_or, or_false, true_and] at h
  obtain ⟨j, it, hj, h⟩ := h
  simp only [Op.write.injEq, true_and] at h
  exact ⟨j, it, hj, h.1, h.2.1⟩

/-! ## The theorems -/

/-- A coherence-last write of 0 to element 0 contradicts `K4.Output` wherever `add.rn.f32` on `+0` and input element 0
cannot give `0`. -/
theorem not_output_of_zero {ℓ : KLaunch} {d : KDecoded} {n a1 o1 a2 o2 : Nat} {T : Type} [DecidableEq T] {E : Type}
    {X : Exec (ids T Nat Nat Loc) E} (hadm : X.Admitted) (hpos : 0 < n)
    (hx0 : add.gives [0, elem ℓ d a1 o1 0] 0 = false)
    {st : E} (hw : X.Writes st) (hfp : X.fp st = word a2 o2) (hwv : X.wv st = .num 0)
    (hco : ∀ w, X.Writes w → X.Overlap w st → w ≠ st → X.co w st) :
    ¬Output ℓ d n a1 o1 a2 o2 X := by
  rintro ⟨y, hy⟩
  obtain ⟨hg, st', hw', -, hfp', hwv', hco'⟩ := hy 0 hpos
  simp only [Nat.mul_zero, Nat.add_zero] at hfp'
  have hst : st = st' := co_last_word hadm hw hfp hco hw' hfp' hco'
  subst hst
  have hy0 : y 0 = 0 := (by simpa [hwv] using hwv' : 0 = y 0).symm
  rw [hy0, hx0] at hg
  cases hg

section Thm

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {G B n pin pout : Nat} {allocs : List Alloc}
  (hℓ : (launch G B n pin pout allocs).Admits d) {a1 o1 a2 o2 : Nat} {A1 A2 : Alloc}
  (hA1 : allocs[a1]? = some A1) (hp1 : pin = A1.base + o1) (ho1 : o1 + 4 * n ≤ A1.size) (hal1 : pin % 4 = 0)
  (hA2 : allocs[a2]? = some A2) (hp2 : pout = A2.base + o2) (ho2 : o2 + 4 * n ≤ A2.size) (hal2 : pout % 4 = 0)
include hd hℓ hA1 hp1 ho1 hal1 hA2 hp2 ho2 hal2

/-- **`k4-row-scan.neg` stores 0 to the output's element 0, for every 1-D launch the contract admits** with `K4.scan`'s
premises and `0 < n`: every admitted execution of every complete run has no fault, and the coherence-last write of
the element's bytes is a store of 0, whatever the input. -/
theorem neg_zero (hn0 : 0 < n)
    (hin : ∀ j < 4 * n, (launch G B n pin pout allocs).init d (.heap a1 (o1 + j)) ≠ .leftover)
    {runs : Fin (launch G B n pin pout allocs).nctas × Fin (launch G B n pin pout allocs).nthreads → List (StepOut Loc)}
    (hc : ((launch G B n pin pout allocs).prog d).Complete runs) {E : Type}
    {X : Exec (ids (Fin (launch G B n pin pout allocs).nctas × Fin (launch G B n pin pout allocs).nthreads) Nat Nat Loc) E}
    (hx : ((launch G B n pin pout allocs).prog d).Executes runs X) (hadm : X.Admitted) :
    ¬X.Faulty ∧ ∃ st, X.Writes st ∧ ¬X.IsInit st ∧ X.fp st = word a2 o2 ∧ X.wv st = .num 0 ∧
      ∀ w, X.Writes w → X.Overlap w st → w ≠ st → X.co w st := by
  have hD := KDecoded.is_of decoded hd
  obtain ⟨hG0, hG, hB0, hB⟩ := KLaunch.line_shape hℓ
  have hn := n_lt hD.params hℓ
  have hb1 := hℓ.2.2.2.2.1 A1 (List.mem_of_getElem? hA1)
  have hb2 := hℓ.2.2.2.2.1 A2 (List.mem_of_getElem? hA2)
  have hs := (threads hD).solo hG hB plain hG0 hB0 hc.valid
  obtain ⟨s, g, hxs⟩ := hc.run (hc.not_cancels (hD.noCancel (by simp [body]))) (KLaunch.th0 hG0 hB0)
  rcases (threads hD).th_exited hG hB _ g hxs with
    ⟨-, -, u, w1, w2, n0, n1, n2, xs, hn0, hn1, hn2, hlen, hits, hz, hg, hr⟩ |
    ⟨h, -⟩
  swap; · exact absurd ⟨rfl, rfl⟩ h
  -- the writes are the stores, at positions from 18 on
  have hwpos : ∀ i' fp' m', (i', 0, 0, .acc ⟨fp', .write .weak m'⟩) ∈ positions (runs (KLaunch.th0 hG0 hB0)) →
      ∃ j it, xs[j]? = some it ∧ i' = 18 + 10 * j ∧ fp' = it.out := by
    intro i' fp' m' h
    rw [hr] at h; exact mem_pos0_write h
  have hread : ∀ i fp v (y : Nat), (i, 0, 0, .acc ⟨fp, .read .weak .ret v⟩) ∈ positions (runs (KLaunch.th0 hG0 hB0)) →
      i < 18 →
      (∀ j l, fp[j]? = some l → (launch G B n pin pout allocs).init d l = .num (y / 256 ^ j % 256)) →
      ∃ x, v = .num x ∧ x % 256 ^ fp.length = y % 256 ^ fp.length := fun i fp v y hp hi hy =>
    Solo.read hx hs hadm hp (fun i' fp' m hw hlt => by
      obtain ⟨j, it, -, rfl, -⟩ := hwpos i' fp' m hw; exact absurd hlt (by omega)) y hy
  -- the parameters' loads return the arguments
  obtain ⟨x0, rfl, hx0⟩ := hread 5 p0 u n (by rw [hr, mem_pos0]; simp) (by omega) (init_p0 hD.params)
  obtain ⟨x1, rfl, hx1⟩ := hread 6 p1 w1 pin (by rw [hr, mem_pos0]; simp) (by omega) (init_p1 hD.params)
  obtain ⟨x2, rfl, hx2⟩ := hread 7 p2 w2 pout (by rw [hr, mem_pos0]; simp) (by omega) (init_p2 hD.params)
  have hn0'' : n0 = n := by simp [Loaded, p0] at hn0 hx0 hn ⊢; omega
  have hpp := ptr_lt hD.params hℓ
  have hn1' : n1 = pin := by simp [Loaded, p1] at hn1 hx1 hpp ⊢; omega
  have hn2' : n2 = pout := by simp [Loaded, p2] at hn2 hx2 hpp ⊢; omega
  subst hn0'' hn1' hn2'
  -- the loop ran `n` times, iteration `j` reading the input's element `j` and writing the output's
  have hlen' : xs.length = n0 := by
    rw [Nat.mod_eq_of_lt hn] at hlen
    have := mt (ge_zero (m := xs.length) (n0 := n0) (by omega)).2 hg
    rw [Nat.mod_eq_of_lt hn] at this; omega
  have hit : ∀ j it, xs[j]? = some it → it.inp = word a1 (o1 + 4 * j) ∧ it.out = word a2 (o2 + 4 * j) := by
    intro j it hj
    have hjn : j < n0 := hlen' ▸ (List.getElem?_eq_some_iff.1 hj).1
    obtain ⟨hi, ho⟩ := hits j it hj
    rw [bytes_in hD hℓ hA1 hp1 ho1 hal1 hjn] at hi
    rw [bytes_out hD hℓ hA2 hp2 ho2 hal2 hjn] at ho
    exact ⟨(Option.some.inj hi).symm, (Option.some.inj ho).symm⟩
  have hsafe := Solo.safe hx hs hadm
    (fun i fp v hm l hl => by
      rw [hr, mem_pos0] at hm
      obtain ⟨j', hj'⟩ := List.mem_iff_getElem?.1 hl
      rcases hm with h | h | h | ⟨j, it, hj, h | h⟩ | h
      · simp only [Prod.mk.injEq, Ev.acc.injEq, Access.mk.injEq] at h; obtain ⟨-, -, -, rfl, -⟩ := h; rw [init_p0 hD.params j' l hj']; simp
      · simp only [Prod.mk.injEq, Ev.acc.injEq, Access.mk.injEq] at h; obtain ⟨-, -, -, rfl, -⟩ := h; rw [init_p1 hD.params j' l hj']; simp
      · simp only [Prod.mk.injEq, Ev.acc.injEq, Access.mk.injEq] at h; obtain ⟨-, -, -, rfl, -⟩ := h; rw [init_p2 hD.params j' l hj']; simp
      · simp only [Prod.mk.injEq, Ev.acc.injEq, Access.mk.injEq] at h; obtain ⟨-, -, -, rfl, -⟩ := h
        rw [(hit j it hj).1] at hl
        obtain ⟨t, ht, rfl⟩ := mem_word.1 hl
        have hjn : j < n0 := hlen' ▸ (List.getElem?_eq_some_iff.1 hj).1
        rw [Nat.add_assoc]; exact hin (4 * j + t) (by omega)
      · simp at h
      · simp at h)
  obtain ⟨it, hj⟩ : ∃ it, xs[0]? = some it := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨st, -, h1, h2, h3, h4, h5, -⟩ := Solo.write hx hs hadm (i := 18) (fp := it.out)
    (n := it.f % 2 ^ (8 * 4)) (by rw [hr, mem_pos0]; exact .inr (.inr (.inr (.inl ⟨0, it, hj, .inr rfl⟩))))
    fun i' fp' m' hw hne l hl hl' => by
      obtain ⟨j, it', hj', rfl, rfl⟩ := hwpos i' fp' m' hw
      rw [(hit j it' hj').2] at hl; rw [(hit 0 it hj).2] at hl'
      obtain ⟨t, ht, rfl⟩ := mem_word.1 hl
      obtain ⟨t', ht', h⟩ := mem_word.1 hl'
      simp only [Loc.heap.injEq] at h
      omega
  exact ⟨hsafe.1, st, h1, h2, by rw [h3, (hit 0 it hj).2]; rfl, by rw [h4, hz it hj]; rfl, h5⟩

/-- **`k4-row-scan.neg` fails `K4.Output`, for every 1-D launch the contract admits** with `K4.scan`'s premises,
`0 < n`, and an input element 0 for which `add.rn.f32` on `+0` does not give `0`: every admitted execution of every
complete run has no fault and contradicts `K4.Output`. -/
theorem neg_scan (hn0 : 0 < n)
    (hin : ∀ j < 4 * n, (launch G B n pin pout allocs).init d (.heap a1 (o1 + j)) ≠ .leftover)
    (hx0 : add.gives [0, elem (launch G B n pin pout allocs) d a1 o1 0] 0 = false)
    {runs : Fin (launch G B n pin pout allocs).nctas × Fin (launch G B n pin pout allocs).nthreads → List (StepOut Loc)}
    (hc : ((launch G B n pin pout allocs).prog d).Complete runs) {E : Type}
    {X : Exec (ids (Fin (launch G B n pin pout allocs).nctas × Fin (launch G B n pin pout allocs).nthreads) Nat Nat Loc) E}
    (hx : ((launch G B n pin pout allocs).prog d).Executes runs X) (hadm : X.Admitted) :
    ¬X.Faulty ∧ ¬Output (launch G B n pin pout allocs) d n a1 o1 a2 o2 X := by
  obtain ⟨hf, st, hw, -, hfp, hwv, hco⟩ := neg_zero hd hℓ hA1 hp1 ho1 hal1 hA2 hp2 ho2 hal2 hn0 hin hc hx hadm
  exact ⟨hf, not_output_of_zero hadm hn0 hx0 hw hfp hwv hco⟩

#print axioms neg_scan

/-- **`k4-row-scan.neg` is refuted against `K4.Output`, for every 1-D launch the contract admits** with `neg_scan`'s
premises and the output at or before the input or past its end (`hdis`, as `K4.realizable`'s): a complete run of every
thread, meeting no warp instance, has an admitted execution (`Real.X`) satisfying `¬Output … X`. -/
theorem refuted (hpos : 0 < n)
    (hin : ∀ j < 4 * n, (launch G B n pin pout allocs).init d (.heap a1 (o1 + j)) ≠ .leftover)
    (hdis : pout ≤ pin ∨ pin + 4 * n ≤ pout)
    (hx0 : add.gives [0, elem (launch G B n pin pout allocs) d a1 o1 0] 0 = false) :
    ∃ runs, ((launch G B n pin pout allocs).prog d).Complete runs ∧ ((launch G B n pin pout allocs).prog d).Met runs ∧
      ∃ (E : Type) (X : Exec (ids (Fin (launch G B n pin pout allocs).nctas ×
        Fin (launch G B n pin pout allocs).nthreads) Nat Nat Loc) E),
        ((launch G B n pin pout allocs).prog d).Executes runs X ∧ X.Admitted ∧
        ¬Output (launch G B n pin pout allocs) d n a1 o1 a2 o2 X := by
  have hD := KDecoded.is_of decoded hd
  obtain ⟨hG0, hG, hB0, hB⟩ := KLaunch.line_shape hℓ
  have hn := n_lt hD.params hℓ
  have hpp := ptr_lt hD.params hℓ
  have hf0 : (launch G B n pin pout allocs).inits d p0 = .num n :=
    KLaunch.inits_eq (init_p0 hD.params) (by simpa [p0] using hn)
  have hf1 : (launch G B n pin pout allocs).inits d p1 = .num pin :=
    KLaunch.inits_eq (init_p1 hD.params) (by simpa [p1] using hpp.1)
  have hf2 : (launch G B n pin pout allocs).inits d p2 = .num pout :=
    KLaunch.inits_eq (init_p2 hD.params) (by simpa [p2] using hpp.2)
  -- every thread runs to its exit, its loads reading their bytes' initial numbers: the loop runs `n` times
  obtain ⟨runs, hc, hq⟩ := KLaunch.choose_runs (ℓ := launch G B n pin pout allocs)
      (Q := ReadsBy ((launch G B n pin pout allocs).inits d)) fun th => by
    have hb := ((threads hD).th_inv hG hB th).run_bound
      (N := fun _ => True) (B := 15 + 10 * 2 ^ 32) (fun hA _ => len_le hA)
    obtain ⟨rs, s, g, hxs, -, hq⟩ := hb.exists_complete (ReadsBy ((launch G B n pin pout allocs).inits d))
      (fun _ _ => trivial) fun s rs hAs hq hxs =>
        (threads hD).th_progress hG hB th _ hAs hxs <| And.intro (fun hpc => by
        obtain ⟨-, -, hA'⟩ := hAs
        rw [hpc] at hA'; simp only [ann, H] at hA'
        obtain ⟨-, -, u, w1, w2, n0, n1, n2, f, xs, ⟨hn0, hn1, -, -, -, -, -, hlen, -⟩, -, -, hge, -, h15, rfl⟩ := hA'
        obtain rfl : u = .num n := (hq (ld0 u) (by simp [pre]) p0 u rfl).trans hf0
        obtain rfl : w1 = .num pin := (hq (ld1 w1) (by simp [pre]) p1 w1 rfl).trans hf1
        obtain rfl : n0 = n := by simp [Loaded] at hn0 hn ⊢; omega
        obtain rfl : n1 = pin := by simp [Loaded] at hn1 hpp ⊢; omega
        rw [num_disp h15, K4.addr_mod]; simp [bytes_in hD hℓ hA1 hp1 ho1 hal1 (loop_lt hn hlen hge)]) fun hpc => by
        obtain ⟨-, -, hA'⟩ := hAs
        rw [hpc] at hA'; simp only [ann, H] at hA'
        obtain ⟨-, -, u, w1, w2, n0, n1, n2, f, xs, ls, x, m, ⟨hn0, -, hn2, -, -, -, -, hlen, -⟩, -, -, hge, h17, -, -, rfl⟩ :=
          hA'
        obtain rfl : u = .num n := (hq (ld0 u) (by simp [pre]) p0 u rfl).trans hf0
        obtain rfl : w2 = .num pout := (hq (ld2 w2) (by simp [pre]) p2 w2 rfl).trans hf2
        obtain rfl : n0 = n := by simp [Loaded] at hn0 hn ⊢; omega
        obtain rfl : n2 = pout := by simp [Loaded] at hn2 hpp ⊢; omega
        rw [num_disp h17, K4.addr_mod]; simp [bytes_out hD hℓ hA2 hp2 ho2 hal2 (loop_lt hn hlen hge)]
    exact ⟨rs, s, g, hxs, hq⟩
  have hs := (threads hD).solo hG hB plain hG0 hB0 hc.valid
  obtain ⟨s, g, hxs⟩ := hc.run (hc.not_cancels (hD.noCancel (by simp [body]))) (KLaunch.th0 hG0 hB0)
  rcases (threads hD).th_exited hG hB _ g hxs with
    ⟨-, -, u, w1, w2, n0, n1, n2, xs, hn0, hn1, hn2, hlen, hits, -, -, hr⟩ |
    ⟨h, -⟩
  swap; · exact absurd ⟨rfl, rfl⟩ h
  have hmem : ∀ r ∈ recs0 u w1 w2 xs, ReadsBy ((launch G B n pin pout allocs).inits d) r := hr ▸ hq _
  obtain rfl : u = .num n := (hmem (ld0 u) (by simp [recs0, pre]) p0 u rfl).trans hf0
  obtain rfl : w1 = .num pin := (hmem (ld1 w1) (by simp [recs0, pre]) p1 w1 rfl).trans hf1
  obtain rfl : w2 = .num pout := (hmem (ld2 w2) (by simp [recs0, pre]) p2 w2 rfl).trans hf2
  obtain rfl : n = n0 := by simp [Loaded] at hn0 hn ⊢; omega
  obtain rfl : pin = n1 := by simp [Loaded] at hn1 hpp ⊢; omega
  obtain rfl : pout = n2 := by simp [Loaded] at hn2 hpp ⊢; omega
  -- iteration `j < n` read the input's element `j` and wrote the output's, no earlier store's word the input's `j`
  have hit : ∀ j it, xs[j]? = some it → j < n ∧ it.inp = word a1 (o1 + 4 * j) ∧ it.out = word a2 (o2 + 4 * j) := by
    intro j it hj
    have hjn : j < n := by
      have := (List.getElem?_eq_some_iff.1 hj).1; rw [Nat.mod_eq_of_lt hn] at hlen; omega
    obtain ⟨hi, ho⟩ := hits j it hj
    rw [bytes_in hD hℓ hA1 hp1 ho1 hal1 hjn] at hi
    rw [bytes_out hD hℓ hA2 hp2 ho2 hal2 hjn] at ho
    exact ⟨hjn, (Option.some.inj hi).symm, (Option.some.inj ho).symm⟩
  have hapart : ∀ j j', j' < j → j < n → ∀ l ∈ word a2 (o2 + 4 * j'), l ∉ word a1 (o1 + 4 * j) :=
    fun j j' hjj hj => word_apart fun h => by
      subst h; obtain rfl : A1 = A2 := Option.some.inj (hA1.symm.trans hA2); omega
  have hadm := Real.solo_admitted hs fun i fp v hm => by
    -- a load no store comes before: the parameters'
    have hpar : i < 18 → ∀ i' fp' m, (i', 0, 0, .acc ⟨fp', .write .weak m⟩) ∈ positions (runs (KLaunch.th0 hG0 hB0)) →
        i' < i → ∀ l ∈ fp', l ∉ fp := fun hi i' fp' m hw hlt => by
      rw [hr] at hw; obtain ⟨j, it, -, rfl, -⟩ := mem_pos0_write hw; omega
    have hm' := hm
    rw [hr, mem_pos0] at hm'
    rcases hm' with h | h | h | ⟨j, it, hj, h | h⟩ | h
    · simp at h; obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨hpar (by omega), by simp [p0], (List.nodup_range).map fun _ _ h => by cases h; rfl,
        KLaunch.init_num (init_p0 hD.params), hf0.symm⟩
    · simp at h; obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨hpar (by omega), by simp [p1], (List.nodup_range).map fun _ _ h => by cases h; rfl,
        KLaunch.init_num (init_p1 hD.params), hf1.symm⟩
    · simp at h; obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨hpar (by omega), by simp [p2], (List.nodup_range).map fun _ _ h => by cases h; rfl,
        KLaunch.init_num (init_p2 hD.params), hf2.symm⟩
    · -- the input's element `j`: the earlier stores are the output's elements before `j`, apart from it
      simp at h; obtain ⟨rfl, rfl, rfl⟩ := h
      obtain ⟨hjn, hinp, -⟩ := hit j it hj
      have hld : ldx it.inp it.x ∈ recs0 (.num n) (.num pin) (.num pout) xs :=
        List.mem_append_left _ (List.mem_append_right _
          (List.mem_flatMap.2 ⟨it, List.mem_of_getElem? hj, by simp [recsN]⟩))
      refine ⟨fun i' fp' m hw hlt => ?_, by rw [hinp]; simp [word], by rw [hinp]; exact word_nodup _ _,
        fun l hl => ?_, hmem _ hld it.inp it.x rfl⟩
      · rw [hr] at hw
        obtain ⟨j', it', hj', rfl, rfl⟩ := mem_pos0_write hw
        obtain ⟨-, -, hout⟩ := hit j' it' hj'
        rw [hout, hinp]; exact hapart j j' (by omega) hjn
      · rw [hinp] at hl
        obtain ⟨t, ht, rfl⟩ := mem_word.1 hl
        rw [Nat.add_assoc]; exact hin (4 * j + t) (by omega)
    · simp at h
    · simp at h
  have hx := Real.executes (P := (launch G B n pin pout allocs).prog d) fun t r hr =>
    StepOut.Closed.of_nil (hs.plain t r hr).1
  exact ⟨runs, hc, KLaunch.met_plain hs.plain, _, _, hx, hadm,
    (neg_scan hd hℓ hA1 hp1 ho1 hal1 hA2 hp2 ho2 hal2 hpos hin hx0 hc hx hadm).2⟩

#print axioms refuted

/-- On any launch whose input element 0 is `1.0` (`0x3f800000`), `k4-row-scan.neg` has a complete run with an admitted
execution contradicting `K4.Output`. -/
theorem refuted_one (hpos : 0 < n)
    (hin : ∀ j < 4 * n, (launch G B n pin pout allocs).init d (.heap a1 (o1 + j)) ≠ .leftover)
    (hdis : pout ≤ pin ∨ pin + 4 * n ≤ pout)
    (hone : elem (launch G B n pin pout allocs) d a1 o1 0 = 0x3f800000) :
    ∃ runs, ((launch G B n pin pout allocs).prog d).Complete runs ∧ ((launch G B n pin pout allocs).prog d).Met runs ∧
      ∃ (E : Type) (X : Exec (ids (Fin (launch G B n pin pout allocs).nctas ×
        Fin (launch G B n pin pout allocs).nthreads) Nat Nat Loc) E),
        ((launch G B n pin pout allocs).prog d).Executes runs X ∧ X.Admitted ∧
        ¬Output (launch G B n pin pout allocs) d n a1 o1 a2 o2 X :=
  refuted hd hℓ hA1 hp1 ho1 hal1 hA2 hp2 ho2 hal2 hpos hin hdis (by rw [hone]; decide)

#print axioms refuted_one

end Thm

end Lachesis.K4Neg
