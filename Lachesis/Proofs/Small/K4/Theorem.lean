import Proofs.Small.K2.Theorem
import Proofs.Kit.Warp.Sites
import Std.Data.String.ToNat

/-!
# A running float sum over an array

**What is proved.** Take any 1-D launch the contract admits whose input pointer names `n` aligned words of an
allocation the host wrote, and whose output pointer names `n` aligned words of an allocation. In every admitted
execution of every complete run, nothing faults (a race included) and nothing stalls. Each output element `i < n` has
exactly one write besides its initial value, which is its last write in coherence order; every write besides the
initial values is one of these (`scan`). Where no store can overwrite input the loop has yet to load (`pout ≤ pin ∨
pin + 4 * n ≤ pout`: separate buffers and the in-place scan included), output element `i` holds a result `add.rn.f32`
may give (`AluOp.gives`) on element `i − 1`'s value (`+0` for `i = 0`) and input element `i` (`Output`). Where no step
up to element `i` gives a NaN, that value is the one rounded running sum (`roundSum`, `rounded_scan`); a NaN step may
give any NaN. The program is not undefined (`defined`) and does not hang under fair scheduling (`not_hangs`, D-FAIR),
no thread's run exceeds `15 + 10·2^32` steps (`ends`), and a complete run with an admitted execution satisfying
`Output` exists (`realizable`).

**The kernel** (`kernels/k4-row-scan.ptx`). Thread 0 of CTA 0 loads its `.u32` parameter `n` and two
pointers. For `i < n` it loads input element `i` (`ld.global.f32`), adds it to a running sum that starts at `+0`
(`add.rn.f32`), and stores the sum to output element `i`. Every other thread exits.

**The launch contract** is `K1`'s: a 1-D grid of `G` CTAs of `B` threads, no dynamic shared memory and no stated cluster
shape, admitted by `KLaunch.Admits`, which makes `n` a `.u32`.

**The premises.** `pin = A1.base + o1` with `o1 + 4 * n ≤ A1.size` and `pin % 4 = 0`; likewise `pout` in `A2`. `scan`,
`rounded_scan` and `realizable` also take `hin`: no byte of the input is left over in the launch's initial state, that
is, the host wrote it. `rounded_scan` and `realizable` take the overlap condition above, which `scan` assumes only for
its `Output` part. `ends` and `not_hangs` need only the contract.

**The limits** are `K1`'s: 2-D and 3-D launches, where every thread `(0, y)` runs the loop, and launches that state a
cluster shape are left out. An output that starts inside the input past its first word (`pin < pout < pin + 4 * n`)
gets no `Output` claim: there a store overwrites input words before the loop loads them. `ends` bounds runs by the
loaded count's low 32 bits, whatever value the load returns, hence `2^32`.

**The proof.** The loop's lines carry an annotation that records its history (`ann` at lines 12–21: the iterations
done, each one's input bytes, the value it read, its output bytes and the running sum it stored, `Its` and `Sums`), and
it holds of every run (`annot`).
-/

namespace Lachesis.K4

open Lachesis Lachesis.Exec
open Lachesis.Front hiding flag R
open Lachesis.K1 (e stw ex recs1 flag word)

set_option linter.unusedSectionVars false

/-- The file's text. -/
def text : String := include_str "../../../../kernels/k4-row-scan.ptx"

/-- The code reads initial `%ctaid.x` in register 0 and `%tid.x` in register 1;
`%r4` is register 6, `%rd3` and `%rd4` registers 9 and 10, `%f1` register 11, `%r5` register 12. -/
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
   (none, .ld .weak (.sp .global) 4 [16] (.disp 15 64 0)), (none, .alu (.flt .add Float.f32 1 .rn false false) 11 [.reg 11, .reg 16]),
   (none, .alu (.add 64) 17 [.reg 10, .reg 14]), (none, .st .weak (.sp .global) 4 (.disp 17 64 0) [.reg 11]),
   (none, .alu (.add 32) 12 [.reg 12, .imm 1]), (none, .bra 12), (none, .exit), (none, .exit)]

/-- The parameters as the decode places them. -/
def params : List Var :=
  [{ name := "k4_param_0", space := .param, base := 2 ^ 18, size := 4, align := 4 },
   { name := "k4_param_1", space := .param, base := 2 ^ 18 * 2, size := 8, align := 8 },
   { name := "k4_param_2", space := .param, base := 2 ^ 18 * 3, size := 8, align := 8 }]

def p0 : List Loc := (List.range 4).map (.byte "k4_param_0" none)
def p1 : List Loc := (List.range 8).map (.byte "k4_param_1" none)
def p2 : List Loc := (List.range 8).map (.byte "k4_param_2" none)

/-- **The decode, from the file's text** (as `K1`'s). -/
theorem decoded : checkText text body [.ctaid .x, .tid .x] params = true := by native_decide

/-- The decode's variables have distinct names (`Warp.param_reads`' premise). -/
theorem names : (decodeKernelText text).toOption.map (fun d => decide (d.V.vars.map (·.name)).Nodup) = some true := by
  native_decide

/-! ## The threads -/

def ld0 (u : Val) : StepOut Loc := ⟨[[.acc ⟨p0, .read .weak .ret u⟩]], []⟩
def ld1 (w : Val) : StepOut Loc := ⟨[[.acc ⟨p1, .read .weak .ret w⟩]], []⟩
def ld2 (w : Val) : StepOut Loc := ⟨[[.acc ⟨p2, .read .weak .ret w⟩]], []⟩
/-- An input element's load: its bytes and the value it read. -/
def ldx (ls : List Loc) (x : Val) : StepOut Loc := ⟨[[.acc ⟨ls, .read .weak .ret x⟩]], []⟩

/-- Lines 0–11: the guard, the parameters' loads, `cvta`, the sum's and the count's start. -/
def pre (u w1 w2 : Val) : List (StepOut Loc) := [e, e, e, e, e, ld0 u, ld1 w1, ld2 w2, e, e, e, e]

/-- The loop's test after `m` iterations, the loaded `n0`. -/
def ge (m n0 : Nat) : Nat := AluOp.apply (.setp .ge 32 false) [m, n0]
/-- Element `m`'s offset, and its address from a base `n`. -/
def off (m : Nat) : Nat := AluOp.apply (.mulWide 32 false) [m, 4]
def addr (n m : Nat) : Nat := AluOp.apply (.add 64) [n, off m]

/-- An element's address is a 64-bit sum, so reading it as an address (`[r]`, at the register's width) leaves it. -/
theorem addr_mod (n m : Nat) : addr n m % 2 ^ 64 = addr n m := by simp [addr, AluOp.apply]

@[simp high] theorem ofInt_addr (n m : Nat) : ofInt 64 (addr n m : Int) = addr n m := by
  rw [ofInt_natCast, addr_mod]

/-- The loop's floating-point addition: `add.rn.f32`, one element, no `.ftz`, no `.sat`. -/
abbrev add : AluOp := .flt .add Float.f32 1 .rn false false

/-- One iteration: its input bytes, the value it read, its output bytes, the sum it stored. -/
structure It where
  inp : List Loc
  x : Val
  out : List Loc
  f : Nat

/-- An iteration's records: the test, the exit branch not taken, the offset, the input's address, the load, the
`add.rn.f32`, the output's address, the store, the count, the branch back. -/
def It.recs (it : It) : List (StepOut Loc) := [e, e, e, e, ldx it.inp it.x, e, e, stw it.out it.f, e, e]

/-- The iterations' records. -/
def loopR (xs : List It) : List (StepOut Loc) := xs.flatMap It.recs

/-- Thread `(0, 0)`'s complete run. -/
def recs0 (u w1 w2 : Val) (xs : List It) : List (StepOut Loc) := pre u w1 w2 ++ loopR xs ++ [e, e, ex]

/-- Iteration `j` loaded element `j` of the input at `n1` and stored to element `j` of the output at `n2`. -/
def Its (env : Env Reg Loc) (n1 n2 : Nat) (xs : List It) : Prop :=
  ∀ j it, xs[j]? = some it → env.bytes (.sp .global) 4 4 (addr n1 j) = some it.inp ∧
    env.bytes (.sp .global) 4 4 (addr n2 j) = some it.out

/-- The running sum entering iteration `j`: `+0` (`0`) at `j = 0`, iteration `k`'s stored sum at `j = k + 1`. -/
def sumBefore (xs : List It) : Nat → Nat
  | 0 => 0
  | k + 1 => (xs[k]?.map It.f).getD 0

/-- Iteration `j` stored a value PTX gives `add.rn.f32` on the running sum entering `j` and the word `it.x` loaded. -/
def Sums (xs : List It) : Prop :=
  ∀ j it, xs[j]? = some it → ∃ m, Loaded 4 it.x m ∧ add.gives [sumBefore xs j, m] it.f = true

/-- Register `%f1` holds the running sum after `xs`, and `xs`'s stored sums satisfy `Sums`. -/
def S (f : Nat) (xs : List It) : Prop := f = sumBefore xs xs.length ∧ Sums xs

/-- The loop's registers after `xs.length` iterations: the loaded count `n0` and pointers `n1`, `n2`, the sum `f`. -/
def H (env : Env Reg Loc) (s : TState Reg) (u w1 w2 : Val) (n0 n1 n2 f : Nat) (xs : List It) : Prop :=
  Loaded 4 u n0 ∧ Loaded 8 w1 n1 ∧ Loaded 8 w2 n2 ∧ s.regs 6 = some n0 ∧ s.regs 9 = some n1 ∧ s.regs 10 = some n2 ∧
    s.regs 11 = some f ∧ xs.length ≤ n0 % 2 ^ 32 ∧ Its env n1 n2 xs

/-- **The code's annotation**, line by line, for the thread whose `%ctaid.x` is `c` and `%tid.x` is `t`. Lines 12–21
are the loop: after the iterations `xs`, `%r5` their count and `%f1` their running sum (`S`). Line 24 is the exited
state. -/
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
  | 12, s, rs => c = 0 ∧ t = 0 ∧ ∃ u w1 w2 n0 n1 n2 f xs, H env s u w1 w2 n0 n1 n2 f xs ∧ S f xs ∧
      s.regs 12 = some xs.length ∧ rs = pre u w1 w2 ++ loopR xs
  | 13, s, rs => c = 0 ∧ t = 0 ∧ ∃ u w1 w2 n0 n1 n2 f xs, H env s u w1 w2 n0 n1 n2 f xs ∧ S f xs ∧
      s.regs 12 = some xs.length ∧ s.regs 13 = some (ge xs.length n0) ∧ rs = pre u w1 w2 ++ loopR xs ++ [e]
  | 14, s, rs => c = 0 ∧ t = 0 ∧ ∃ u w1 w2 n0 n1 n2 f xs, H env s u w1 w2 n0 n1 n2 f xs ∧ S f xs ∧
      s.regs 12 = some xs.length ∧ ge xs.length n0 = 0 ∧ rs = pre u w1 w2 ++ loopR xs ++ [e, e]
  | 15, s, rs => c = 0 ∧ t = 0 ∧ ∃ u w1 w2 n0 n1 n2 f xs, H env s u w1 w2 n0 n1 n2 f xs ∧ S f xs ∧
      s.regs 12 = some xs.length ∧ ge xs.length n0 = 0 ∧ s.regs 14 = some (off xs.length) ∧
      rs = pre u w1 w2 ++ loopR xs ++ [e, e, e]
  | 16, s, rs => c = 0 ∧ t = 0 ∧ ∃ u w1 w2 n0 n1 n2 f xs, H env s u w1 w2 n0 n1 n2 f xs ∧ S f xs ∧
      s.regs 12 = some xs.length ∧ ge xs.length n0 = 0 ∧ s.regs 14 = some (off xs.length) ∧
      s.regs 15 = some (addr n1 xs.length) ∧ rs = pre u w1 w2 ++ loopR xs ++ [e, e, e, e]
  | 17, s, rs => c = 0 ∧ t = 0 ∧ ∃ u w1 w2 n0 n1 n2 f xs ls x n, H env s u w1 w2 n0 n1 n2 f xs ∧ S f xs ∧
      s.regs 12 = some xs.length ∧ ge xs.length n0 = 0 ∧ s.regs 14 = some (off xs.length) ∧
      env.bytes (.sp .global) 4 4 (addr n1 xs.length) = some ls ∧ Loaded 4 x n ∧ s.regs 16 = some n ∧
      rs = pre u w1 w2 ++ loopR xs ++ [e, e, e, e, ldx ls x]
  | 18, s, rs => c = 0 ∧ t = 0 ∧ ∃ u w1 w2 n0 n1 n2 f xs ls x m f0, H env s u w1 w2 n0 n1 n2 f xs ∧ S f0 xs ∧
      Loaded 4 x m ∧ add.gives [f0, m] f = true ∧
      s.regs 12 = some xs.length ∧ ge xs.length n0 = 0 ∧ s.regs 14 = some (off xs.length) ∧
      env.bytes (.sp .global) 4 4 (addr n1 xs.length) = some ls ∧ rs = pre u w1 w2 ++ loopR xs ++ [e, e, e, e, ldx ls x, e]
  | 19, s, rs => c = 0 ∧ t = 0 ∧ ∃ u w1 w2 n0 n1 n2 f xs ls x m f0, H env s u w1 w2 n0 n1 n2 f xs ∧ S f0 xs ∧
      Loaded 4 x m ∧ add.gives [f0, m] f = true ∧
      s.regs 12 = some xs.length ∧ ge xs.length n0 = 0 ∧ s.regs 17 = some (addr n2 xs.length) ∧
      env.bytes (.sp .global) 4 4 (addr n1 xs.length) = some ls ∧
      rs = pre u w1 w2 ++ loopR xs ++ [e, e, e, e, ldx ls x, e, e]
  | 20, s, rs => c = 0 ∧ t = 0 ∧ ∃ u w1 w2 n0 n1 n2 f xs ls x ls' m f0, H env s u w1 w2 n0 n1 n2 f xs ∧ S f0 xs ∧
      Loaded 4 x m ∧ add.gives [f0, m] f = true ∧
      s.regs 12 = some xs.length ∧ ge xs.length n0 = 0 ∧ env.bytes (.sp .global) 4 4 (addr n1 xs.length) = some ls ∧
      env.bytes (.sp .global) 4 4 (addr n2 xs.length) = some ls' ∧
      rs = pre u w1 w2 ++ loopR xs ++ [e, e, e, e, ldx ls x, e, e, stw ls' f]
  | 21, s, rs => c = 0 ∧ t = 0 ∧ ∃ u w1 w2 n0 n1 n2 f xs ls x ls' m f0, H env s u w1 w2 n0 n1 n2 f xs ∧ S f0 xs ∧
      Loaded 4 x m ∧ add.gives [f0, m] f = true ∧
      s.regs 12 = some (AluOp.apply (.add 32) [xs.length, 1]) ∧ ge xs.length n0 = 0 ∧
      env.bytes (.sp .global) 4 4 (addr n1 xs.length) = some ls ∧
      env.bytes (.sp .global) 4 4 (addr n2 xs.length) = some ls' ∧
      rs = pre u w1 w2 ++ loopR xs ++ [e, e, e, e, ldx ls x, e, e, stw ls' f, e]
  | 22, _, rs => (c = 0 ∧ t = 0 ∧ ∃ u w1 w2 n0 n1 n2 xs, Loaded 4 u n0 ∧ Loaded 8 w1 n1 ∧ Loaded 8 w2 n2 ∧
      xs.length ≤ n0 % 2 ^ 32 ∧ Its env n1 n2 xs ∧ Sums xs ∧ ge xs.length n0 ≠ 0 ∧ rs = pre u w1 w2 ++ loopR xs ++ [e, e]) ∨
      (¬(c = 0 ∧ t = 0) ∧ rs = [e, e, e, e, e])
  | 24, _, rs => (c = 0 ∧ t = 0 ∧ ∃ u w1 w2 n0 n1 n2 xs, Loaded 4 u n0 ∧ Loaded 8 w1 n1 ∧ Loaded 8 w2 n2 ∧
      xs.length ≤ n0 % 2 ^ 32 ∧ Its env n1 n2 xs ∧ Sums xs ∧ ge xs.length n0 ≠ 0 ∧ rs = recs0 u w1 w2 xs) ∨
      (¬(c = 0 ∧ t = 0) ∧ rs = recs1)
  | _, _, _ => False

theorem ge_zero {m n0 : Nat} (hm : m < 2 ^ 32) : ge m n0 = 0 ↔ m < n0 % 2 ^ 32 := by
  simp only [ge, AluOp.apply, Cmp.on, Cmp.test, Nat.mod_eq_of_lt hm]
  simp; omega

/-- A passed loop test: the count is below `n`. -/
theorem loop_lt {m n : Nat} (hn : n < 2 ^ 32) (hlen : m ≤ n % 2 ^ 32) (hge : ge m n = 0) : m < n := by
  rw [Nat.mod_eq_of_lt hn] at hlen
  have := (ge_zero (m := m) (n0 := n) (by omega)).1 hge
  rwa [Nat.mod_eq_of_lt hn] at this

theorem loopR_snoc (xs : List It) (it : It) : loopR (xs ++ [it]) = loopR xs ++ it.recs := by simp [loopR]

theorem its_snoc {env : Env Reg Loc} {n1 n2 : Nat} {xs : List It} {it : It} (h : Its env n1 n2 xs)
    (hi : env.bytes (.sp .global) 4 4 (addr n1 xs.length) = some it.inp)
    (ho : env.bytes (.sp .global) 4 4 (addr n2 xs.length) = some it.out) : Its env n1 n2 (xs ++ [it]) := by
  intro j it' hj
  rcases Nat.lt_or_ge j xs.length with hlt | hge
  · rw [List.getElem?_append_left hlt] at hj; exact h j it' hj
  · rw [List.getElem?_append_right hge] at hj
    obtain ⟨hz, rfl⟩ : j - xs.length = 0 ∧ it = it' := by
      rcases hk : j - xs.length with _ | k <;> simp [hk] at hj; exact ⟨rfl, hj⟩
    obtain rfl : j = xs.length := by omega
    exact ⟨hi, ho⟩

@[simp] theorem its_nil {env : Env Reg Loc} {n1 n2 : Nat} : Its env n1 n2 [] := fun _ _ h => by simp at h

@[simp] theorem sums_nil : Sums [] := fun _ _ h => by simp at h

theorem sumBefore_snoc_le (xs : List It) (it : It) {j : Nat} (hj : j ≤ xs.length) :
    sumBefore (xs ++ [it]) j = sumBefore xs j := by
  cases j with
  | zero => rfl
  | succ k => simp [sumBefore, List.getElem?_append_left (by omega : k < xs.length)]

theorem s_snoc {f f0 m : Nat} {xs : List It} {ls ls' : List Loc} {x : Val}
    (hs : S f0 xs) (hm : Loaded 4 x m) (hg : add.gives [f0, m] f = true) :
    S f (xs ++ [⟨ls, x, ls', f⟩]) := by
  refine ⟨?_, fun j it hj => ?_⟩
  · simp [sumBefore]
  · rcases Nat.lt_or_ge j xs.length with hlt | hge
    · rw [List.getElem?_append_left hlt] at hj
      rw [sumBefore_snoc_le _ _ (Nat.le_of_lt hlt)]
      exact hs.2 j it hj
    · rw [List.getElem?_append_right hge] at hj
      obtain ⟨hz, rfl⟩ : j - xs.length = 0 ∧ (⟨ls, x, ls', f⟩ : It) = it := by
        rcases hk : j - xs.length with _ | k <;> simp [hk] at hj; exact ⟨rfl, hj⟩
      obtain rfl : j = xs.length := by omega
      rw [sumBefore_snoc_le _ _ (Nat.le_refl _), ← hs.1]
      exact ⟨m, hm, hg⟩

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
/-- **The annotation holds of every run** (the loop's lines are its history). -/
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
  on_goal 18 =>
    -- 17: `add.rn.f32`, a value PTX gives
    obtain ⟨rfl, f', hf', rfl⟩ := valid_alu_gives (by rw [hcode, hpc]; rfl) hv
    simp only [ann, H] at hA
    obtain ⟨h0, h1, u, w1, w2, n0, n1, n2, f0, xs, ls, x, m,
      ⟨hn0, hn1, hn2, h6, h9, h10, h11, hlen, hits⟩, hs0, h12, hg, h14, hi, hxm, h16, rfl⟩ := hA
    simp only [List.map, TState.num, TState.val, h11, h16, Option.getD_some] at hf'
    refine ⟨hf, by simp [TState.adv, TState.set, hpc], ?_⟩
    simp only [TState.adv, TState.set, hpc, ann, H]
    exact ⟨h0, h1, u, w1, w2, n0, n1, n2, f', xs, ls, x, m, f0,
      ⟨hn0, hn1, hn2, by simp [h6], by simp [h9], by simp [h10], by simp, hlen, hits⟩,
      hs0, hxm, hf', by simp [h12], hg, by simp [h14], hi, by simp [e]⟩
  all_goals try (simp [ann] at hA; done)
  all_goals try (kstep hcode hpc hv [KAnn, ann, H, S, TState.adv, TState.set, TState.num, TState.val, e, ld0, ld1, ld2,
    ldx, stw, recs0, recs1, body, pre, ex, flag]; done)
  · -- 11: `mov.u32 %r5, 0`, the loop's start: no iteration done
    obtain ⟨rfl, -, rfl⟩ := valid_alu (by rw [hcode, hpc]; rfl) hv
    simp only [ann] at hA
    obtain ⟨h0, h1, u, w1, w2, n0, n1, n2, ⟨hn0, hn1, hn2, h6, h9, h10, h11, -, -⟩, rfl⟩ := hA
    refine ⟨hf, by simp [TState.adv, TState.set, hpc], ?_⟩
    simp only [TState.adv, TState.set, hpc, ann, H]
    exact ⟨h0, h1, u, w1, w2, n0, n1, n2, 0, [], ⟨hn0, hn1, hn2, by simp [h6], by simp [h9], by simp [h10],
      by simp [h11], by simp, its_nil⟩, ⟨rfl, sums_nil⟩, by simp [TState.num, TState.val, AluOp.apply],
      by simp [pre, loopR, e]⟩
  · -- 21: the branch back to the test, one more iteration
    obtain ⟨⟨⟩, hb⟩ := valid_line (by rw [hcode, hpc]; rfl) hv
    simp only [Instr.step, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    simp only [ann] at hA
    obtain ⟨h0, h1, u, w1, w2, n0, n1, n2, f, xs, ls, x, ls', m, f0,
      ⟨hn0, hn1, hn2, h6, h9, h10, h11, hlen, hits⟩, hs0, hxm, hgf, h12, hg, hi, ho, rfl⟩ := hA
    have hm : n0 % 2 ^ 32 < 2 ^ 32 := Nat.mod_lt _ (by decide)
    have hlt := (ge_zero (by omega)).1 hg
    exact ⟨hf, by simp, h0, h1, u, w1, w2, n0, n1, n2, f, xs ++ [⟨ls, x, ls', f⟩],
      ⟨hn0, hn1, hn2, h6, h9, h10, h11, by simp; omega, its_snoc hits hi ho⟩, s_snoc hs0 hxm hgf,
      by rw [h12]; simp [AluOp.apply]; omega, by simp [loopR_snoc, It.recs, e]⟩

set_option maxHeartbeats 2000000 in
/-- **Progress**: at every annotated state not exited a step is valid, its loads reading what `f` picks, the input's
load and the output's store where their addresses name bytes. -/
theorem progress (f : List Loc → Val) {s : TState Reg} {rs : List (StepOut Loc)}
    (hA : KAnn 24 (ann env (vals (.ctaid .x)) (vals (.tid .x))) s rs)
    (hx : ¬Exited env s) (hld : s.pc = 16 → (env.bytes (.sp .global) 4 4 (s.num env (.disp 15 64 0))).isSome)
    (hst : s.pc = 19 → (env.bytes (.sp .global) 4 4 (s.num env (.disp 17 64 0))).isSome) :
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
  -- 17: `add.rn.f32`, a value PTX gives
  on_goal 18 =>
    simp only [ann, H] at hA
    obtain ⟨n, hn⟩ := AluOp.exists_gives_f32 .add .rn false false [s.num env (.reg 11), s.num env (.reg 16)]
    refine progress_at hcode hpc (ReadsBy f) ⟨n, ⟨[], []⟩, (s.set 11 n).adv, ?_, by simp [ReadsBy]⟩
    obtain ⟨-, -, _, _, _, _, _, _, _, _, _, _, _, ⟨-, -, -, -, -, -, h11, -⟩, -, hr⟩ := hA
    simp only [TState.num, TState.val, h11, hr, Option.getD_some] at hn
    simp [step, hf, Guard.eval, Instr.step, TState.val, AluOp.arity, Float.Arith.arity, hn, h11, hr]
  all_goals kprog hcode hpc (ReadsBy f) [KAnn, ann, H, Exited, body]

end Thread

/-- **The kernel's threads** (`KThreads`): the annotation, and progress where the input's load's and the output's
store's addresses name bytes. -/
theorem threads {d : KDecoded} (hD : d.Is body [.ctaid .x, .tid .x] params) :
    KThreads d 24 ann fun env s => (s.pc = 16 → (env.bytes (.sp .global) 4 4 (s.num env (.disp 15 64 0))).isSome) ∧
      (s.pc = 19 → (env.bytes (.sp .global) 4 4 (s.num env (.disp 17 64 0))).isSome) :=
  ⟨fun _ _ hk => by simp [hk.code_is hD, body], fun _ _ hk hc ht => annot hk hD hc ht,
    fun _ _ hk f _ _ hA hx hP => progress hk hD f hA hx hP.1 hP.2⟩

theorem loopR_length (xs : List It) : (loopR xs).length = 10 * xs.length := by
  induction xs with
  | nil => rfl
  | cons it xs ih => simp only [loopR, List.flatMap_cons, List.length_append] at ih ⊢; simp [It.recs, ih]; omega

/-- A run of the annotation has at most `15 + 10·2^32` records: the loop runs at most the loaded count's low 32 bits
times, whatever value the load returns. -/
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
  simp only [It.recs, List.mem_cons, List.not_mem_nil, or_false] at hr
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
  interval_cases k <;> simp only [ann, H, S] at hA
  all_goals try casesm* _ ∨ _, _ ∧ _, ∃ _, _
  all_goals subst_vars
  all_goals try have hl := plain_loop ‹Its _ _ _ _›
  all_goals simp_all [StepOut.Plain, Ev.Plain, e, ld0, ld1, ld2, ldx, stw, ex, recs0, recs1, p0, p1, p2, pre, S,
    List.forall_mem_append, or_imp, forall_and]
  all_goals first
    | simpa using KLaunch.bytes_plain _ _ _ _ _ _ _ ‹_›
    | exact ⟨KLaunch.bytes_plain _ _ _ _ _ _ _ ‹_›, KLaunch.bytes_plain _ _ _ _ _ _ _ ‹_›⟩

theorem mem_pos0 (u w1 w2 : Val) (xs : List It) (x : Nat × Nat × Nat × Ev Loc) :
    x ∈ positions (recs0 u w1 w2 xs) ↔ x = (5, 0, 0, .acc ⟨p0, .read .weak .ret u⟩) ∨
      x = (6, 0, 0, .acc ⟨p1, .read .weak .ret w1⟩) ∨ x = (7, 0, 0, .acc ⟨p2, .read .weak .ret w2⟩) ∨
      (∃ j it, xs[j]? = some it ∧ (x = (16 + 10 * j, 0, 0, .acc ⟨it.inp, .read .weak .ret it.x⟩) ∨
        x = (19 + 10 * j, 0, 0, .acc ⟨it.out, .write .weak (it.f % 2 ^ (8 * 4))⟩))) ∨
      x = (14 + 10 * xs.length, 0, 0, .exit) := by
  have h0 : posFrom 0 (pre u w1 w2) = [(5, 0, 0, .acc ⟨p0, .read .weak .ret u⟩), (6, 0, 0, .acc ⟨p1, .read .weak .ret w1⟩),
      (7, 0, 0, .acc ⟨p2, .read .weak .ret w2⟩)] := rfl
  have h3 : posFrom (12 + 10 * xs.length) [e, e, ex] = [(14 + 10 * xs.length, 0, 0, .exit)] := by
    simp [posFrom, e, ex, List.zipIdx_cons]; omega
  have hp : (pre u w1 w2).length = 12 := rfl
  rw [positions, recs0, posFrom_append, posFrom_append, h0, List.length_append, loopR_length, hp,
    show 0 + 12 = 12 from rfl, show 0 + (12 + 10 * xs.length) = 12 + 10 * xs.length by omega, h3]
  have hrecs : ∀ m (it : It), posFrom m it.recs = [(m + 4, 0, 0, .acc ⟨it.inp, .read .weak .ret it.x⟩),
      (m + 7, 0, 0, .acc ⟨it.out, .write .weak (it.f % 2 ^ (8 * 4))⟩)] := fun m it => by
    simp [posFrom, It.recs, e, ldx, stw, List.zipIdx_cons]
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, loopR,
    mem_posFrom_flatMap (f := It.recs) (k := 10) (fun _ => rfl), hrecs]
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

/-- The complete run's stores are the iterations', at positions from 19 on. -/
theorem mem_pos0_write {u w1 w2 : Val} {xs : List It} {i : Nat} {fp : List Loc} {m : Nat}
    (h : (i, 0, 0, .acc ⟨fp, .write .weak m⟩) ∈ positions (recs0 u w1 w2 xs)) :
    ∃ j it, xs[j]? = some it ∧ i = 19 + 10 * j ∧ fp = it.out := by
  rw [mem_pos0] at h
  simp only [Prod.mk.injEq, Ev.acc.injEq, Access.mk.injEq, reduceCtorEq, and_false, false_and, false_or, or_false, true_and] at h
  obtain ⟨j, it, hj, h⟩ := h
  simp only [Op.write.injEq, true_and] at h
  exact ⟨j, it, hj, h.1, h.2.1⟩

/-! ## The launch -/

/-- The launch: `G` CTAs of `B` threads, the count `n`, the input and output pointers. -/
abbrev launch (G B n pin pout : Nat) (allocs : List Alloc) : KLaunch := KLaunch.line G B 0 [n, pin, pout] allocs

section Params

variable {d : KDecoded} (hP : d.params = params) {G B n pin pout : Nat} {allocs : List Alloc}
include hP

/-- The parameters' bytes start as their arguments'. -/
theorem init_p0 : ∀ j l, p0[j]? = some l → (launch G B n pin pout allocs).init d l = .num (n / 256 ^ j % 256) :=
  KLaunch.init_locs (q := params[0]) (k := 4) (by rw [hP]; simp [params, launch, KLaunch.line])
theorem init_p1 : ∀ j l, p1[j]? = some l → (launch G B n pin pout allocs).init d l = .num (pin / 256 ^ j % 256) :=
  KLaunch.init_locs (q := params[1]) (k := 8) (by rw [hP]; simp [params, launch, KLaunch.line])
theorem init_p2 : ∀ j l, p2[j]? = some l → (launch G B n pin pout allocs).init d l = .num (pout / 256 ^ j % 256) :=
  KLaunch.init_locs (q := params[2]) (k := 8) (by rw [hP]; simp [params, launch, KLaunch.line])

/-- `n` is a `.u32`. -/
theorem n_lt (hℓ : (launch G B n pin pout allocs).Admits d) : n < 2 ^ 32 := by
  have := hℓ.2.2.2.1 params[0] n (by rw [hP]; simp [params, launch, KLaunch.line])
  simpa [params] using this

/-- The pointers are `.u64`s. -/
theorem ptr_lt (hℓ : (launch G B n pin pout allocs).Admits d) : pin < 2 ^ 64 ∧ pout < 2 ^ 64 := by
  have h1 := hℓ.2.2.2.1 params[1] pin (by rw [hP]; simp [params, launch, KLaunch.line])
  have h2 := hℓ.2.2.2.1 params[2] pout (by rw [hP]; simp [params, launch, KLaunch.line])
  simp [params] at h1 h2; exact ⟨h1, h2⟩

end Params

theorem addr_eq {b m : Nat} (hm : m < 2 ^ 32) (h : b + 4 * m < 2 ^ 64) : addr b m = b + 4 * m := by
  simp only [addr, off, AluOp.apply, product, ofInt, Bool.false_eq_true, if_false, Nat.mod_eq_of_lt hm]
  have h4 : (4 : Nat) % 2 ^ 32 = 4 := rfl
  rw [h4]
  have : ((m * 4 : Nat) : Int) % 2 ^ (2 * 32) = ((m * 4 : Nat) : Int) := Int.emod_eq_of_lt (by omega) (by omega)
  rw [this]; simp; omega

theorem mem_word {a o : Nat} {l : Loc} : l ∈ word a o ↔ ∃ t < 4, l = .heap a (o + t) := by
  simp [word, eq_comm]

/-- Words apart have no byte in common: in different allocations, or `4` bytes apart in one. -/
theorem word_apart {a o a' o' : Nat} (h : a = a' → o + 4 ≤ o' ∨ o' + 4 ≤ o) : ∀ l ∈ word a o, l ∉ word a' o' := by
  intro l hl hl'
  obtain ⟨t, ht, rfl⟩ := mem_word.1 hl
  obtain ⟨t', ht', h'⟩ := mem_word.1 hl'
  simp only [Loc.heap.injEq] at h'
  obtain ⟨hs, ho⟩ := h'
  have := h hs
  omega

theorem word_nodup (a o : Nat) : (word a o).Nodup :=
  (List.nodup_range).map fun _ _ h => by simp only [Loc.heap.injEq] at h; omega

/-- Input element `i`'s initial 32-bit word in launch `ℓ`. -/
def elem (ℓ : KLaunch) (d : KDecoded) (a o i : Nat) : Nat :=
  bytesNum ((word a (o + 4 * i)).map (ℓ.init d))

theorem elem_bytes_num {ℓ : KLaunch} {d : KDecoded} {a o n i : Nat} (hi : i < n)
    (hin : ∀ j < 4 * n, ℓ.init d (.heap a (o + j)) ≠ .leftover) :
    ∀ v ∈ (word a (o + 4 * i)).map (ℓ.init d), ∃ x < 256, v = .num x := by
  simp only [List.mem_map]
  rintro _ ⟨l, hl, rfl⟩
  obtain ⟨t, ht, rfl⟩ := mem_word.1 hl
  rw [Nat.add_assoc]
  exact KLaunch.init_byte rfl (hin (4 * i + t) (by omega))

theorem elem_byte {ℓ : KLaunch} {d : KDecoded} {a o n i : Nat} (hi : i < n)
    (hin : ∀ j < 4 * n, ℓ.init d (.heap a (o + j)) ≠ .leftover) :
    ∀ j l, (word a (o + 4 * i))[j]? = some l → ℓ.init d l = .num (elem ℓ d a o i / 256 ^ j % 256) :=
  fun j l hj => bytesNum_byte (elem_bytes_num hi hin) j _ (by simp [hj])

theorem elem_lt {ℓ : KLaunch} {d : KDecoded} {a o n i : Nat} (hi : i < n)
    (hin : ∀ j < 4 * n, ℓ.init d (.heap a (o + j)) ≠ .leftover) :
    elem ℓ d a o i < 2 ^ 32 := by
  simpa [elem, word] using bytesNum_lt (elem_bytes_num hi hin)

/-- An admitted execution has at most one coherence-last write of a word. -/
theorem co_last_word {T : Type} [DecidableEq T] {E : Type} {X : Exec (ids T Nat Nat Loc) E} (hadm : X.Admitted)
    {a o : Nat} {st st' : E}
    (hw : X.Writes st) (hfp : X.fp st = word a o) (hco : ∀ w, X.Writes w → X.Overlap w st → w ≠ st → X.co w st)
    (hw' : X.Writes st') (hfp' : X.fp st' = word a o)
    (hco' : ∀ w, X.Writes w → X.Overlap w st' → w ≠ st' → X.co w st') : st = st' := by
  by_contra hne
  have hl : Loc.heap a o ∈ word a o := mem_word.2 ⟨0, by decide, by simp⟩
  have hov : X.Overlap st st' := ⟨_, by simpa [Exec.In, hfp] using hl, by simpa [Exec.In, hfp'] using hl⟩
  have hov' : X.Overlap st' st := ⟨_, by simpa [Exec.In, hfp'] using hl, by simpa [Exec.In, hfp] using hl⟩
  have hov0 : X.Overlap st st := ⟨_, by simpa [Exec.In, hfp] using hl, by simpa [Exec.In, hfp] using hl⟩
  exact hadm.wf.co_irrefl st
    (hadm.wf.co_trans st st' st (hco' st hw hov hne) (hco st' hw' hov' fun h => hne h.symm) hov0)

/-- **The scan's output**: for some values `y 0, …, y (n − 1)`, each `y i` (`i < n`) is a value PTX gives `add.rn.f32`
(`AluOp.gives`) on element `i − 1`'s value (`+0` at `i = 0`, `y k` at `i = k + 1`) and input element `i`, and the
output's element `i` has a coherence-last non-initial write of `y i`. -/
def Output (ℓ : KLaunch) (d : KDecoded) (n a1 o1 a2 o2 : Nat) {T : Type} [DecidableEq T] {E : Type}
    (X : Exec (ids T Nat Nat Loc) E) : Prop :=
  ∃ y : Nat → Nat, ∀ i < n,
    add.gives [match i with | 0 => 0 | k + 1 => y k, elem ℓ d a1 o1 i] (y i) = true ∧
    ∃ st, X.Writes st ∧ ¬X.IsInit st ∧ X.fp st = word a2 (o2 + 4 * i) ∧ X.wv st = .num (y i) ∧
      ∀ w, X.Writes w → X.Overlap w st → w ≠ st → X.co w st

/-- The rounded `.f32` running sum up to element `i`, starting from `+0`, `none` where a step is an unspecified NaN. -/
def roundSum (inp : Nat → Nat) : Nat → Option Nat
  | 0 => Float.f32.round .rn false false ((Float.f32.ex false 0).add .rn (Float.f32.ex false (inp 0)))
  | k + 1 => (roundSum inp k).bind fun s =>
      Float.f32.round .rn false false ((Float.f32.ex false s).add .rn (Float.f32.ex false (inp (k + 1))))

/-- Where no NaN occurs up to element `i` (`roundSum inp i = some r`), every `add.rn.f32` running-sum chain from `+0`
reading the low 32 bits of each `inp j` has `y i = r`. -/
theorem roundSum_eq {inp y : Nat → Nat} : ∀ {i r : Nat},
    (∀ j ≤ i, add.gives [match j with | 0 => 0 | k + 1 => y k, inp j] (y j) = true) →
    roundSum inp i = some r → y i = r
  | 0, r, hg, hr => by
    exact (AluOp.gives_flt_some (o := .add) (f := Float.f32) (m := .rn) (ftz := false) (sat := false)
      (xs := [0, inp 0]) hr).1 (hg 0 (Nat.le_refl _))
  | k + 1, r, hg, hr => by
    simp only [roundSum, Option.bind_eq_bind, Option.bind_eq_some_iff] at hr
    obtain ⟨s, hs, hr⟩ := hr
    have hyk : y k = s := roundSum_eq (fun j hj => hg j (by omega)) hs
    have hgk := hg (k + 1) (Nat.le_refl _)
    dsimp only at hgk
    rw [hyk] at hgk
    exact (AluOp.gives_flt_some (o := .add) (f := Float.f32) (m := .rn) (ftz := false) (sat := false)
      (xs := [s, inp (k + 1)]) hr).1 hgk

/-- **Where no NaN occurs up to element `i`, `Output` determines element `i`'s coherence-last write to hold the one
value `r`**. -/
theorem output_roundSum {ℓ : KLaunch} {d : KDecoded} {n a1 o1 a2 o2 i r : Nat} {T : Type} [DecidableEq T] {E : Type}
    {X : Exec (ids T Nat Nat Loc) E} (hadm : X.Admitted)
    (hout : Output ℓ d n a1 o1 a2 o2 X) (hi : i < n) (hr : roundSum (elem ℓ d a1 o1) i = some r) :
    ∃ st, X.Writes st ∧ ¬X.IsInit st ∧ X.fp st = word a2 (o2 + 4 * i) ∧ X.wv st = .num r ∧
      (∀ w, X.Writes w → X.Overlap w st → w ≠ st → X.co w st) ∧
      ∀ st', X.Writes st' → X.fp st' = word a2 (o2 + 4 * i) →
        (∀ w, X.Writes w → X.Overlap w st' → w ≠ st' → X.co w st') → X.wv st' = .num r := by
  obtain ⟨y, hy⟩ := hout
  have hyr : y i = r := roundSum_eq (fun j hj => (hy j (by omega)).1) hr
  obtain ⟨st, hw, hni, hfp, hwv, hco⟩ := (hy i hi).2
  rw [hyr] at hwv
  refine ⟨st, hw, hni, hfp, hwv, hco, fun st' hw' hfp' hco' => ?_⟩
  rw [← co_last_word hadm hw hfp hco hw' hfp' hco', hwv]

section Elems

variable {d : KDecoded} {code : List (Guard Reg × Instr Reg)} {sr : List PTX.SReg} (hD : d.Is code sr params)
  {G B n pin pout : Nat} {allocs : List Alloc} (hℓ : (launch G B n pin pout allocs).Admits d) {a1 o1 a2 o2 : Nat}
  {A1 A2 : Alloc} (hA1 : allocs[a1]? = some A1) (hp1 : pin = A1.base + o1) (ho1 : o1 + 4 * n ≤ A1.size)
  (hA2 : allocs[a2]? = some A2) (hp2 : pout = A2.base + o2) (ho2 : o2 + 4 * n ≤ A2.size)

include hD hℓ hA1 hp1 ho1 in
/-- Element `j < n` of the input and of the output, for every thread. -/
theorem bytes_in (hal1 : pin % 4 = 0) {j : Nat} (hj : j < n) (c t : Nat) :
    ((launch G B n pin pout allocs).env d c t).bytes (.sp .global) 4 4 (addr pin j) = some (word a1 (o1 + 4 * j)) := by
  have hn := n_lt hD.params hℓ
  have hb := hℓ.2.2.2.2.1 A1 (List.mem_of_getElem? hA1)
  rw [addr_eq (by omega) (by omega)]
  exact KLaunch.elem_bytes (p := pin + 4 * j) (off := o1 + 4 * j) (k := 4) hD
    hℓ hA1 (by omega) (by omega) (by omega) (by decide) c t
include hD hℓ hA2 hp2 ho2 in
theorem bytes_out (hal2 : pout % 4 = 0) {j : Nat} (hj : j < n) (c t : Nat) :
    ((launch G B n pin pout allocs).env d c t).bytes (.sp .global) 4 4 (addr pout j) = some (word a2 (o2 + 4 * j)) := by
  have hn := n_lt hD.params hℓ
  have hb := hℓ.2.2.2.2.1 A2 (List.mem_of_getElem? hA2)
  rw [addr_eq (by omega) (by omega)]
  exact KLaunch.elem_bytes (p := pout + 4 * j) (off := o2 + 4 * j) (k := 4) hD
    hℓ hA2 (by omega) (by omega) (by omega) (by decide) c t

end Elems

/-! ## The theorems -/

section Ends

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {G B n pin pout : Nat} {allocs : List Alloc}
include hd

/-- **No thread's run is longer than `15 + 10·2^32` records**, for every 1-D launch the contract admits, in every run
of the thread stopped anywhere: the loop runs at most the loaded count's low 32 bits times, whatever value the load
returns. -/
theorem ends (hℓ : (launch G B n pin pout allocs).Admits d)
    (th : Fin (launch G B n pin pout allocs).nctas × Fin (launch G B n pin pout allocs).nthreads) {rs : List (StepOut Loc)}
    {s : TState Reg}
    (g : Run ((launch G B n pin pout allocs).env d th.1 th.2) ((launch G B n pin pout allocs).env d th.1 th.2).start rs s) :
    rs.length ≤ 15 + 10 * 2 ^ 32 := by
  obtain ⟨-, hG, -, hB⟩ := KLaunch.line_shape hℓ
  exact len_le (((threads (KDecoded.is_of decoded hd)).th_inv hG hB th).run g)

#print axioms ends

end Ends

section Thm

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {G B n pin pout : Nat} {allocs : List Alloc}
  (hℓ : (launch G B n pin pout allocs).Admits d) {a1 o1 a2 o2 : Nat} {A1 A2 : Alloc}
  (hA1 : allocs[a1]? = some A1) (hp1 : pin = A1.base + o1) (ho1 : o1 + 4 * n ≤ A1.size) (hal1 : pin % 4 = 0)
  (hA2 : allocs[a2]? = some A2) (hp2 : pout = A2.base + o2) (ho2 : o2 + 4 * n ≤ A2.size) (hal2 : pout % 4 = 0)
include hd hℓ hA1 hp1 ho1 hal1 hA2 hp2 ho2 hal2

/-- **The scan writes each output element once, and the running sum where no store overtakes a load, for every 1-D
launch the contract admits.** Let the second argument point to `n` aligned words of an allocation whose bytes hold
numbers in the launch's initial state (`hin`: the host wrote the input), and the third to `n` aligned words of an
allocation. Every admitted execution of every complete run has no fault (`Exec.Faulty`: no race, no read of leftover
contents, no invalid access, …) and no stall (`Exec.HangAt`). Output element `i < n` has one write besides its initial
value, the last in coherence order of the writes overlapping it, and every write besides the initial values is one of
these. Where no store precedes a load of its bytes (`pout ≤ pin ∨ pin + 4 * n ≤ pout`: separate buffers and the
in-place scan included), the execution satisfies `Output`. -/
theorem scan (hin : ∀ j < 4 * n, (launch G B n pin pout allocs).init d (.heap a1 (o1 + j)) ≠ .leftover)
    {runs : Fin (launch G B n pin pout allocs).nctas × Fin (launch G B n pin pout allocs).nthreads → List (StepOut Loc)}
    (hc : ((launch G B n pin pout allocs).prog d).Complete runs) {E : Type}
    {X : Exec (ids (Fin (launch G B n pin pout allocs).nctas × Fin (launch G B n pin pout allocs).nthreads) Nat Nat Loc) E}
    (hx : ((launch G B n pin pout allocs).prog d).Executes runs X) (hadm : X.Admitted) :
    ¬X.Faulty ∧ (∀ D, ¬X.HangAt D) ∧
      (∀ i < n, ∃ st, X.Writes st ∧ ¬X.IsInit st ∧ X.fp st = word a2 (o2 + 4 * i) ∧
        (∀ w, X.Writes w → X.Overlap w st → w ≠ st → X.co w st) ∧
        ∀ w, X.Writes w → ¬X.IsInit w → X.Overlap w st → w = st) ∧
      (∀ w, X.Writes w → ¬X.IsInit w → ∃ i < n, X.fp w = word a2 (o2 + 4 * i)) ∧
      (pout ≤ pin ∨ pin + 4 * n ≤ pout → Output (launch G B n pin pout allocs) d n a1 o1 a2 o2 X) := by
  have hD := KDecoded.is_of decoded hd
  obtain ⟨hG0, hG, hB0, hB⟩ := KLaunch.line_shape hℓ
  have hn := n_lt hD.params hℓ
  have hb1 := hℓ.2.2.2.2.1 A1 (List.mem_of_getElem? hA1)
  have hb2 := hℓ.2.2.2.2.1 A2 (List.mem_of_getElem? hA2)
  have hs := (threads hD).solo hG hB plain hG0 hB0 hc.valid
  obtain ⟨s, g, hxs⟩ := hc.run (hc.not_cancels (hD.noCancel (by simp [body]))) (KLaunch.th0 hG0 hB0)
  rcases (threads hD).th_exited hG hB _ g hxs with
    ⟨-, -, u, w1, w2, n0, n1, n2, xs, hn0, hn1, hn2, hlen, hits, hsums, hg, hr⟩ | ⟨h, -⟩
  swap; · exact absurd ⟨rfl, rfl⟩ h
  -- the writes are the stores, at positions from 19 on
  have hwpos : ∀ i' fp' m', (i', 0, 0, .acc ⟨fp', .write .weak m'⟩) ∈ positions (runs (KLaunch.th0 hG0 hB0)) →
      ∃ j it, xs[j]? = some it ∧ i' = 19 + 10 * j ∧ fp' = it.out := by
    intro i' fp' m' h
    rw [hr] at h; exact mem_pos0_write h
  have hread : ∀ i fp v (y : Nat), (i, 0, 0, .acc ⟨fp, .read .weak .ret v⟩) ∈ positions (runs (KLaunch.th0 hG0 hB0)) →
      i < 19 →
      (∀ j l, fp[j]? = some l → (launch G B n pin pout allocs).init d l = .num (y / 256 ^ j % 256)) →
      ∃ x, v = .num x ∧ x % 256 ^ fp.length = y % 256 ^ fp.length := fun i fp v y hp hi hy =>
    Solo.read hx hs hadm hp (fun i' fp' m hw hlt => by
      obtain ⟨j, it, -, rfl, -⟩ := hwpos i' fp' m hw; exact absurd hlt (by omega)) y hy
  -- the parameters' loads return the arguments
  obtain ⟨x0, rfl, hx0⟩ := hread 5 p0 u n (by rw [hr, mem_pos0]; simp) (by omega) (init_p0 hD.params)
  obtain ⟨x1, rfl, hx1⟩ := hread 6 p1 w1 pin (by rw [hr, mem_pos0]; simp) (by omega) (init_p1 hD.params)
  obtain ⟨x2, rfl, hx2⟩ := hread 7 p2 w2 pout (by rw [hr, mem_pos0]; simp) (by omega) (init_p2 hD.params)
  have hn0' : n0 = n := by simp [Loaded, p0] at hn0 hx0 hn ⊢; omega
  have hpp := ptr_lt hD.params hℓ
  have hn1' : n1 = pin := by simp [Loaded, p1] at hn1 hx1 hpp ⊢; omega
  have hn2' : n2 = pout := by simp [Loaded, p2] at hn2 hx2 hpp ⊢; omega
  subst hn0' hn1' hn2'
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
  have hst : ∀ i (it : It), xs[i]? = some it → ∃ st, X.Writes st ∧ ¬X.IsInit st ∧ X.fp st = word a2 (o2 + 4 * i) ∧
      X.wv st = .num (it.f % 2 ^ (8 * 4)) ∧
      (∀ w, X.Writes w → X.Overlap w st → w ≠ st → X.co w st) ∧
      ∀ w, X.Writes w → ¬X.IsInit w → X.Overlap w st → w = st := fun i it hj => by
    obtain ⟨st, -, h1, h2, h3, h4, h5, h6⟩ := Solo.write hx hs hadm (i := 19 + 10 * i) (fp := it.out)
      (n := it.f % 2 ^ (8 * 4)) (by rw [hr, mem_pos0]; exact .inr (.inr (.inr (.inl ⟨i, it, hj, .inr rfl⟩))))
      fun i' fp' m' hw hne l hl hl' => by
        obtain ⟨j, it', hj', rfl, rfl⟩ := hwpos i' fp' m' hw
        rw [(hit j it' hj').2] at hl; rw [(hit i it hj).2] at hl'
        obtain ⟨t, ht, rfl⟩ := mem_word.1 hl
        obtain ⟨t', ht', h⟩ := mem_word.1 hl'
        simp only [Loc.heap.injEq] at h
        omega
    exact ⟨st, h1, h2, by rw [h3, (hit i it hj).2], h4, h5, h6⟩
  refine ⟨hsafe.1, hsafe.2, fun i hi => ?_, fun w hw hwi => ?_, fun hdis => ?_⟩
  · obtain ⟨it, hj⟩ : ∃ it, xs[i]? = some it := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨st, h1, h2, h3, -, h5, h6⟩ := hst i it hj
    exact ⟨st, h1, h2, h3, h5, h6⟩
  · obtain ⟨i', fp', m', hm, hev⟩ := Solo.writes hx hs hw hwi
    obtain ⟨j, it, hj, -, rfl⟩ := hwpos i' fp' m' hm
    refine ⟨j, hlen' ▸ (List.getElem?_eq_some_iff.1 hj).1, ?_⟩
    simp [Exec.fp, hev, Ev.fp, (hit j it hj).2]
  · refine ⟨fun i => (xs[i]?.map It.f).getD 0, fun i hi => ?_⟩
    obtain ⟨it, hj⟩ : ∃ it, xs[i]? = some it := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    obtain ⟨m, hxm, hgf⟩ := hsums i it hj
    have hinp := (hit i it hj).1
    have hapart : ∀ j', j' < i → ∀ l ∈ word a2 (o2 + 4 * j'), l ∉ word a1 (o1 + 4 * i) :=
      fun j' hji => word_apart fun h => by
        subst h; obtain rfl : A1 = A2 := Option.some.inj (hA1.symm.trans hA2); omega
    obtain ⟨x, hxval, hxm'⟩ := Solo.read hx hs hadm
      (i := 16 + 10 * i) (fp := word a1 (o1 + 4 * i)) (u := it.x)
      (by rw [hr, mem_pos0, ← hinp]; exact .inr (.inr (.inr (.inl ⟨i, it, hj, .inl rfl⟩))))
      (fun i' fp' m' hw hlt => by
        obtain ⟨j', it', hj', rfl, rfl⟩ := hwpos i' fp' m' hw
        rw [(hit j' it' hj').2]; exact hapart j' (by omega))
      (elem (launch G B n0 n1 n2 allocs) d a1 o1 i) (elem_byte hi hin)
    have helt := elem_lt (ℓ := launch G B n0 n1 n2 allocs) (d := d) (a := a1) (o := o1) hi hin
    have hm_eq : m = elem (launch G B n0 n1 n2 allocs) d a1 o1 i := by
      rw [hxval] at hxm; simp [Loaded, word] at hxm hxm' helt ⊢; omega
    have hyi : ((xs[i]?.map It.f).getD 0) = it.f := by simp [hj]
    have hprev : ∀ j, (match j with | 0 => 0 | k + 1 => (xs[k]?.map It.f).getD 0) = sumBefore xs j :=
      fun j => by cases j <;> rfl
    dsimp only
    rw [hyi, hprev i, ← hm_eq]
    obtain ⟨st, h1, h2, h3, h4, h5, -⟩ := hst i it hj
    have hf32 : it.f % 2 ^ (8 * 4) = it.f := Nat.mod_eq_of_lt (AluOp.gives_f32_lt hgf)
    exact ⟨hgf, st, h1, h2, h3, by rw [h4, hf32], h5⟩

#print axioms scan

/-- **Where no NaN occurs up to element `i`, `k4-row-scan` stores the single rounded `.f32` running sum `r`**. -/
theorem rounded_scan
    (hin : ∀ j < 4 * n, (launch G B n pin pout allocs).init d (.heap a1 (o1 + j)) ≠ .leftover)
    (hdis : pout ≤ pin ∨ pin + 4 * n ≤ pout) {i r : Nat} (hi : i < n)
    (hr : roundSum (elem (launch G B n pin pout allocs) d a1 o1) i = some r)
    {runs : Fin (launch G B n pin pout allocs).nctas × Fin (launch G B n pin pout allocs).nthreads → List (StepOut Loc)}
    (hc : ((launch G B n pin pout allocs).prog d).Complete runs) {E : Type}
    {X : Exec (ids (Fin (launch G B n pin pout allocs).nctas × Fin (launch G B n pin pout allocs).nthreads) Nat Nat Loc) E}
    (hx : ((launch G B n pin pout allocs).prog d).Executes runs X) (hadm : X.Admitted) :
    ∃ st, X.Writes st ∧ ¬X.IsInit st ∧ X.fp st = word a2 (o2 + 4 * i) ∧ X.wv st = .num r ∧
      (∀ w, X.Writes w → X.Overlap w st → w ≠ st → X.co w st) ∧
      ∀ w, X.Writes w → ¬X.IsInit w → X.Overlap w st → w = st := by
  have hsc := scan hd hℓ hA1 hp1 ho1 hal1 hA2 hp2 ho2 hal2 hin hc hx hadm
  obtain ⟨st, h1, h2, h3, h5, h6⟩ := hsc.2.2.1 i hi
  obtain ⟨_, -, -, -, -, -, huniq⟩ := output_roundSum hadm (hsc.2.2.2.2 hdis) hi hr
  exact ⟨st, h1, h2, h3, huniq st h1 h3 h5, h5, h6⟩

#print axioms rounded_scan

/-- **`k4` is not undefined, for every 1-D launch the contract admits** whose second and third arguments point to `n`
aligned words inside allocations: no admitted execution of runs of its threads stopped anywhere, with records issued
past failed lines, leaves a thread where no step is valid. The input's load and the output's store are the steps that
could fail (their addresses must name bytes): no step writes a parameter's byte (`Warp.param_reads`), so the parameters'
loads return `n` and the pointers, and the loop's element `i` (`i < n`) has bytes. The loop always steps. -/
theorem defined : ¬((launch G B n pin pout allocs).prog d).Undefined := by
  rintro ⟨runs, hstuck, issued, hb, -, -, E, X, hx, hadm⟩
  have hpi : ∀ th, runs th <+: issued th := fun th => let ⟨_, tl, _, he, _⟩ := hb th; ⟨tl, he.symm⟩
  have hD := KDecoded.is_of decoded hd
  obtain ⟨hG0, hG, hB0, hB⟩ := KLaunch.line_shape hℓ
  have hn := n_lt hD.params hℓ
  have hpp := ptr_lt hD.params hℓ
  -- a parameter load returns its argument: no step writes a parameter's byte (`Warp.param_reads`)
  have hrd : ∀ (i : Nat) (fp : List Loc) (v : Val) (y : Nat), (runs (KLaunch.th0 hG0 hB0))[i]? = some ⟨[[.acc ⟨fp, .read .weak .ret v⟩]], []⟩ →
      (∀ l ∈ fp, d.V.spaceOf l = .param) →
      (∀ j l, fp[j]? = some l → (launch G B n pin pout allocs).init d l = .num (y / 256 ^ j % 256)) →
      ∃ x, v = .num x ∧ x % 256 ^ fp.length = y % 256 ^ fp.length := fun i fp v y hg hsp hy => by
    obtain ⟨r, hr⟩ := hx.own_event ((ownAt_prefix hpi).1 (ownAt_of_mem (mem_positions hg)))
    refine load_of_inits hx.upTo hadm hr hy fun w l hrf => Warp.param_reads hD.paired
      (by simpa [hd, Except.toOption] using names) (by rw [hD.body]; decide)
      (fun th => let ⟨_, _, h, he, ht⟩ := hb th; Prog.issued_later h he ht) hx.upTo hadm ?_ hrf
    rw [hx.space]
    exact hsp l (by simpa [Exec.In, Exec.fp, Ev.fp, hr] using (hadm.wf.rf_wf w l r hrf).2.2.2)
  have hsp : ∀ k (hk : k < 3), ∀ l ∈ (List.range params[k].size).map (.byte params[k].name none),
      d.V.spaceOf l = .param := fun k hk l hl => by
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hl
    exact Warp.param_space (by rw [hD.params]; exact List.getElem_mem hk) j
  -- thread `(0, 0)`'s parameter loads return the arguments
  have hpar : ∀ {u w1 w2 : Val} {n0 n1 n2 : Nat} {xs : List It} {tl : List (StepOut Loc)} (it : It),
      runs (KLaunch.th0 hG0 hB0) = pre u w1 w2 ++ loopR xs ++ tl → tl <+: it.recs →
      Loaded 4 u n0 → Loaded 8 w1 n1 → Loaded 8 w2 n2 → n0 = n ∧ n1 = pin ∧ n2 = pout := by
    intro u w1 w2 n0 n1 n2 xs tl it hrs htl hn0 hn1 hn2
    have hget : ∀ k, k < 12 → (runs (KLaunch.th0 hG0 hB0))[k]? = (pre u w1 w2)[k]? := fun k hk => by
      rw [hrs, List.append_assoc, List.getElem?_append_left (by simp [pre]; omega)]
    obtain ⟨x0, rfl, hx0⟩ := hrd 5 p0 u n (by rw [hget 5 (by omega)]; rfl) (hsp 0 (by decide)) (init_p0 hD.params)
    obtain ⟨x1, rfl, hx1⟩ := hrd 6 p1 w1 pin (by rw [hget 6 (by omega)]; rfl) (hsp 1 (by decide)) (init_p1 hD.params)
    obtain ⟨x2, rfl, hx2⟩ := hrd 7 p2 w2 pout (by rw [hget 7 (by omega)]; rfl) (hsp 2 (by decide)) (init_p2 hD.params)
    refine ⟨?_, ?_, ?_⟩
    · simp [Loaded, p0] at hn0 hx0 hn ⊢; omega
    · simp [Loaded, p1] at hn1 hx1 hpp ⊢; omega
    · simp [Loaded, p2] at hn2 hx2 hpp ⊢; omega
  refine Prog.not_stuck (fun th => (threads hD).th_inv hG hB th) (fun th s hAs hxs => ?_) hstuck
  refine (fun ⟨r, s', hv, _⟩ => ⟨r, s', hv⟩)
    ((threads hD).th_progress hG hB th (fun _ => .num 0) hAs hxs ⟨fun hpc => ?_, fun hpc => ?_⟩)
  · -- the input's load: element `xs.length < n`
    obtain ⟨-, -, hA'⟩ := hAs
    rw [hpc] at hA'; simp only [ann, H] at hA'
    obtain ⟨h0, h1, u, w1, w2, n0, n1, n2, f, xs, ⟨hn0, hn1, hn2, -, -, -, -, hlen, -⟩, -, -, hge, -, h15, hrs⟩ := hA'
    obtain rfl : th = KLaunch.th0 hG0 hB0 := Prod.ext (Fin.ext h0) (Fin.ext h1)
    obtain ⟨rfl, rfl, -⟩ := hpar ⟨[], .num 0, [], 0⟩ hrs ⟨_, rfl⟩ hn0 hn1 hn2
    rw [num_disp h15, addr_mod]; simp [bytes_in hD hℓ hA1 hp1 ho1 hal1 (loop_lt hn hlen hge)]
  · -- the output's store: element `xs.length < n`
    obtain ⟨-, -, hA'⟩ := hAs
    rw [hpc] at hA'; simp only [ann, H] at hA'
    obtain ⟨h0, h1, u, w1, w2, n0, n1, n2, f, xs, ls, x, m, f0,
      ⟨hn0, hn1, hn2, -, -, -, -, hlen, -⟩, -, -, -, -, hge, h17, -, hrs⟩ := hA'
    obtain rfl : th = KLaunch.th0 hG0 hB0 := Prod.ext (Fin.ext h0) (Fin.ext h1)
    obtain ⟨rfl, -, rfl⟩ := hpar ⟨ls, x, [], 0⟩ hrs ⟨_, rfl⟩ hn0 hn1 hn2
    rw [num_disp h17, addr_mod]; simp [bytes_out hD hℓ hA2 hp2 ho2 hal2 (loop_lt hn hlen hge)]

#print axioms defined

omit hA1 hp1 ho1 hal1 hA2 hp2 ho2 hal2 in
/-- **`k4-row-scan` does not hang** (`Prog.Hangs`), for every 1-D launch the contract admits, over every run of its
threads stopped anywhere: one thread alone accesses memory, and nothing blocks (`Solo.not_hangs`). -/
theorem not_hangs : ¬((launch G B n pin pout allocs).prog d).Hangs := by
  obtain ⟨hG0, hG, hB0, hB⟩ := KLaunch.line_shape hℓ
  exact Solo.not_hangs fun _ hrun => (threads (KDecoded.is_of decoded hd)).solo hG hB plain hG0 hB0 hrun

#print axioms not_hangs

/-- **`k4` is realizable, for every 1-D launch the contract admits** whose second argument points to `n` aligned words
of an allocation whose bytes the host wrote (`hin`, as `scan`'s) and whose third points to `n` aligned words of an
allocation at or before the input or past its end (`hdis`, in place included): a complete run of every thread (thread
`(0, 0)` loads `n` and the pointers, and for `i < n` loads the input's element `i` and stores to the output's, every
other thread exits), meeting no warp instance, has an admitted execution (`Real.X`), its loads reading their bytes'
initial numbers (`KLaunch.inits`), satisfying `Output`. -/
theorem realizable
    (hin : ∀ j < 4 * n, (launch G B n pin pout allocs).init d (.heap a1 (o1 + j)) ≠ .leftover)
    (hdis : pout ≤ pin ∨ pin + 4 * n ≤ pout) :
    ∃ runs, ((launch G B n pin pout allocs).prog d).Complete runs ∧ ((launch G B n pin pout allocs).prog d).Met runs ∧
      ∃ (E : Type) (X : Exec (ids (Fin (launch G B n pin pout allocs).nctas ×
        Fin (launch G B n pin pout allocs).nthreads) Nat Nat Loc) E),
        ((launch G B n pin pout allocs).prog d).Executes runs X ∧ X.Admitted ∧
        Output (launch G B n pin pout allocs) d n a1 o1 a2 o2 X := by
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
        rw [num_disp h15, addr_mod]; simp [bytes_in hD hℓ hA1 hp1 ho1 hal1 (loop_lt hn hlen hge)]) fun hpc => by
        obtain ⟨-, -, hA'⟩ := hAs
        rw [hpc] at hA'; simp only [ann, H] at hA'
        obtain ⟨-, -, u, w1, w2, n0, n1, n2, f, xs, ls, x, m, f0,
          ⟨hn0, -, hn2, -, -, -, -, hlen, -⟩, -, -, -, -, hge, h17, -, rfl⟩ := hA'
        obtain rfl : u = .num n := (hq (ld0 u) (by simp [pre]) p0 u rfl).trans hf0
        obtain rfl : w2 = .num pout := (hq (ld2 w2) (by simp [pre]) p2 w2 rfl).trans hf2
        obtain rfl : n0 = n := by simp [Loaded] at hn0 hn ⊢; omega
        obtain rfl : n2 = pout := by simp [Loaded] at hn2 hpp ⊢; omega
        rw [num_disp h17, addr_mod]; simp [bytes_out hD hℓ hA2 hp2 ho2 hal2 (loop_lt hn hlen hge)]
    exact ⟨rs, s, g, hxs, hq⟩
  have hs := (threads hD).solo hG hB plain hG0 hB0 hc.valid
  obtain ⟨s, g, hxs⟩ := hc.run (hc.not_cancels (hD.noCancel (by simp [body]))) (KLaunch.th0 hG0 hB0)
  rcases (threads hD).th_exited hG hB _ g hxs with
    ⟨-, -, u, w1, w2, n0, n1, n2, xs, hn0, hn1, hn2, hlen, hits, -, -, hr⟩ | ⟨h, -⟩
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
    have hpar : i < 19 → ∀ i' fp' m, (i', 0, 0, .acc ⟨fp', .write .weak m⟩) ∈ positions (runs (KLaunch.th0 hG0 hB0)) →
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
          (List.mem_flatMap.2 ⟨it, List.mem_of_getElem? hj, by simp [It.recs]⟩))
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
    (scan hd hℓ hA1 hp1 ho1 hal1 hA2 hp2 ho2 hal2 hin hc hx hadm).2.2.2.2 hdis⟩

#print axioms realizable

end Thm

end Lachesis.K4
