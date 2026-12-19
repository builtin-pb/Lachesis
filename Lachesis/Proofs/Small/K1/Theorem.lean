import Proofs.Kit.Kit
import Proofs.Kit.Input

/-!
# A store guarded by the thread's index

**What is proved.** Take any 1-D launch the contract admits whose pointer argument names a 4-byte-aligned word inside
an allocation. In every admitted execution of every complete run, nothing faults (a race included) and nothing stalls;
the kernel's one store writes the value argument `v` to that word, it is the only write besides the initial values,
and it is the word's last write in coherence order (`guarded_store`). The program is not undefined: no run of its
threads, stopped anywhere, with an admitted execution, leaves a thread where no step is valid (`defined`). It does not
hang under fair scheduling (`not_hangs`, D-FAIR), no thread's run exceeds 11 steps (`ends`), and a complete run with
an admitted execution exists (`realizable`). With a misaligned pointer the program is undefined
(`undefined_misaligned`), so the alignment premise is needed.

**The kernel** (`kernels/k1-guarded-store.ptx`). The thread whose `%ctaid.x | %tid.x` is zero, thread 0 of
CTA 0, loads its two parameters, a `.u32` value and a pointer, and stores the value through the pointer. Every other
thread branches to its `ret`.

**The launch contract** (`KLaunch.Admits`, for `launch`): a 1-D grid of `G` CTAs of `B` threads, no dynamic shared
memory and no stated cluster shape; `0 < G < 2^31` and `0 < B ≤ 1024`; the arguments `v` and `p` fit their parameters;
the allocations lie below `2^64`, disjoint from each other and from the kernel's variables. The text names
`.target sm_90a`, whose code runs on `sm_90` alone (S:47985–47988); a launch's architecture defaults to the B300's,
which the model reads only for `mma` steps, so it does not matter here.

**The premises.** The pointer `p` is `A'.base + off` for an allocation `A'`, with `off + 4 ≤ A'.size` and `p % 4 = 0`.
`guarded_store`, `defined` and `realizable` take them; `ends` and `not_hangs` need only the contract.

**The limits.** 2-D and 3-D launches are left out: the kernel tests `%ctaid.x` and `%tid.x` alone, so there every
thread `(0, y)` stores too, and several weak stores reach one word. A launch that states a cluster shape is outside the
statements, though an explicit launch of one CTA per cluster runs the same program (`Tests/ClusterLaunch.lean`,
`explicit_singleton`).

**The proof** uses the kit in `Proofs/Kit/Kit.lean`. One `native_decide` checks the decode of the file's text
(`decoded`). An annotation of each line (`ann`) holds of every run (`annot`), and at every annotated state a step is
valid (`progress`). Only thread `(0, 0)` accesses memory (`plain`), so the kit's one-thread lemmas say what the loads
read (`Solo.read`) and that the store is the last write (`Solo.write_only`).
-/

namespace Lachesis.K1

open Lachesis Lachesis.Front Lachesis.Exec

set_option linter.unusedSectionVars false

/-- The file's text. -/
def text : String := include_str "../../../../kernels/k1-guarded-store.ptx"

/-- The code with `%ctaid.x` in register 0 and `%tid.x` in register 1 at entry. -/
def body : List (Guard Reg × Instr Reg) :=
  [(none, .alu .mov 2 [.reg 0]), (none, .alu .mov 3 [.reg 1]), (none, .alu (.or 32) 4 [.reg 3, .reg 2]),
   (none, .alu (.setp .ne 32 true) 5 [.reg 4, .imm 0]), (some (5, true), .bra 9),
   (none, .ld .weak (.sp .param) 4 [6] (.imm (2 ^ 18))),
   (none, .ld .weak (.sp .param) 8 [7] (.imm (2 ^ 18 * 2))),
   (none, .alu .mov 8 [.reg 7]), (none, .st .weak (.sp .global) 4 (.disp 8 64 0) [.reg 6]),
   (none, .exit), (none, .exit)]

/-- The parameters as the decode places them. -/
def params : List Var :=
  [{ name := "k1_param_0", space := .param, base := 2 ^ 18, size := 4, align := 4 },
   { name := "k1_param_1", space := .param, base := 2 ^ 18 * 2, size := 8, align := 8 }]

/-- The parameters' bytes. -/
def p0 : List Loc := (List.range 4).map (.byte "k1_param_0" none)
def p1 : List Loc := (List.range 8).map (.byte "k1_param_1" none)

/-- **The decode, from the file's text** (`decodeKernelText`): the body, the
initial special registers (`%ctaid.x`, `%tid.x`), the parameters, no declared variable but them, the parameters' bytes. -/
theorem decoded : checkText text body [.ctaid .x, .tid .x] params = true := by native_decide

/-- The guard: `%tid.x | %ctaid.x` is nonzero exactly off thread `(0, 0)` (both below `2^32`). -/
theorem flag {c t : Nat} (hc : c < 2 ^ 32) (ht : t < 2 ^ 32) :
    AluOp.apply (.setp .ne 32 true) [AluOp.apply (.or 32) [t, c], 0] = if c = 0 ∧ t = 0 then 0 else 1 := by
  have hor : (t ||| c) < 2 ^ 32 := Nat.or_lt_two_pow ht hc
  simp only [AluOp.apply, Nat.mod_eq_of_lt hor, Cmp.on, Cmp.test, toInt]
  by_cases h0 : c = 0 ∧ t = 0
  · obtain ⟨rfl, rfl⟩ := h0; simp
  · have hne : t ||| c ≠ 0 := fun h => h0 ⟨(Nat.or_eq_zero_iff.1 h).2, (Nat.or_eq_zero_iff.1 h).1⟩
    rw [if_neg h0]
    split_ifs with h1 h2 <;> simp_all <;> omega

/-! ## The threads -/

/-- The records: a register-only line's, the loads' (what they read), the store's (its bytes and value), the exit's. -/
def e : StepOut Loc := ⟨[], []⟩
def ld0 (u : Val) : StepOut Loc := ⟨[[.acc ⟨p0, .read .weak .ret u⟩]], []⟩
def ld1 (w : Val) : StepOut Loc := ⟨[[.acc ⟨p1, .read .weak .ret w⟩]], []⟩
def stw (ls : List Loc) (n : Nat) : StepOut Loc := ⟨[[.acc ⟨ls, .write .weak (n % 2 ^ (8 * 4))⟩]], []⟩
def ex : StepOut Loc := ⟨[[.exit]], []⟩

/-- Thread `(0, 0)`'s complete run, and every other thread's. -/
def recs0 (u w : Val) (n0 : Nat) (ls : List Loc) : List (StepOut Loc) :=
  [e, e, e, e, e, ld0 u, ld1 w, e, stw ls n0, ex]
def recs1 : List (StepOut Loc) := [e, e, e, e, e, ex]

/-- **The code's annotation**, line by line, for the thread whose `%ctaid.x` is `c` and `%tid.x` is `t`: the records
emitted so far, and the registers later lines read. Line 11 is the exited state. -/
def ann (env : Env Reg Loc) (c t : Nat) : Nat → TState Reg → List (StepOut Loc) → Prop
  | 0, s, rs => rs = [] ∧ s.regs 0 = some c ∧ s.regs 1 = some t
  | 1, s, rs => rs = [e] ∧ s.regs 1 = some t ∧ s.regs 2 = some c
  | 2, s, rs => rs = [e, e] ∧ s.regs 2 = some c ∧ s.regs 3 = some t
  | 3, s, rs => rs = [e, e, e] ∧ s.regs 4 = some (AluOp.apply (.or 32) [t, c])
  | 4, s, rs => rs = [e, e, e, e] ∧ s.regs 5 = some (if c = 0 ∧ t = 0 then 0 else 1)
  | 5, _, rs => c = 0 ∧ t = 0 ∧ rs = [e, e, e, e, e]
  | 6, s, rs => c = 0 ∧ t = 0 ∧ ∃ u n0, Loaded 4 u n0 ∧ s.regs 6 = some n0 ∧ rs = [e, e, e, e, e, ld0 u]
  | 7, s, rs => c = 0 ∧ t = 0 ∧ ∃ u w n0 n1, Loaded 4 u n0 ∧ Loaded 8 w n1 ∧ s.regs 6 = some n0 ∧
      s.regs 7 = some n1 ∧ rs = [e, e, e, e, e, ld0 u, ld1 w]
  | 8, s, rs => c = 0 ∧ t = 0 ∧ ∃ u w n0 n1, Loaded 4 u n0 ∧ Loaded 8 w n1 ∧ s.regs 6 = some n0 ∧
      s.regs 8 = some n1 ∧ rs = [e, e, e, e, e, ld0 u, ld1 w, e]
  | 9, _, rs => (c = 0 ∧ t = 0 ∧ ∃ u w n0 n1 ls, Loaded 4 u n0 ∧ Loaded 8 w n1 ∧
      env.bytes (.sp .global) 4 4 (n1 % 2 ^ 64) = some ls ∧ rs = [e, e, e, e, e, ld0 u, ld1 w, e, stw ls n0]) ∨
      (¬(c = 0 ∧ t = 0) ∧ rs = [e, e, e, e, e])
  | 11, _, rs => (c = 0 ∧ t = 0 ∧ ∃ u w n0 n1 ls, Loaded 4 u n0 ∧ Loaded 8 w n1 ∧
      env.bytes (.sp .global) 4 4 (n1 % 2 ^ 64) = some ls ∧ rs = recs0 u w n0 ls) ∨ (¬(c = 0 ∧ t = 0) ∧ rs = recs1)
  | _, _, _ => False

/-- Lines left. -/
def μ (s : TState Reg) : Nat := 11 - s.pc

/-- The parameters' bytes, in a thread environment of a decode with these parameters. -/
theorem bytes_p0 {env : Env Reg Loc} {d : KDecoded} {vals : PTX.SReg → Nat} (hk : KEnv env d vals) {code sr}
    (hD : d.Is code sr params) : env.bytes (.sp .param) 4 4 (2 ^ 18) = some p0 :=
  hk.bytes_is hD (q := params[0]) (by simp [params])
theorem bytes_p1 {env : Env Reg Loc} {d : KDecoded} {vals : PTX.SReg → Nat} (hk : KEnv env d vals) {code sr}
    (hD : d.Is code sr params) : env.bytes (.sp .param) 8 8 (2 ^ 18 * 2) = some p1 :=
  hk.bytes_is hD (q := params[1]) (by simp [params])

section Thread

variable {env : Env Reg Loc} {d : KDecoded} {vals : PTX.SReg → Nat} (hk : KEnv env d vals)
  (hD : d.Is body [.ctaid .x, .tid .x] params)
include hk hD

/-- **The annotation holds of every run**, each step lowering the lines left. -/
theorem annot (hc : vals (.ctaid .x) < 2 ^ 32) (ht : vals (.tid .x) < 2 ^ 32) : Annot env (KAnn 11 (ann env (vals (.ctaid .x)) (vals (.tid .x)))) μ := by
  have hcode := hk.code_is hD
  have hp0 := bytes_p0 hk hD
  have hp1 := bytes_p1 hk hD
  refine ⟨⟨rfl, by simp [Env.start, hk.entry], by simp [Env.start, hk.entry, ann, hk.initial_is hD]⟩, ?_⟩
  rintro s rs r s' ⟨hf, hle, hA⟩ hv
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle
  interval_cases k
  all_goals try (simp [ann] at hA; done)
  all_goals kstep hcode hpc hv [KAnn, ann, μ, TState.adv, TState.set, TState.num, TState.val, e, ld0, ld1, stw, flag,
    recs0, recs1, body]

/-- **Progress**: at every annotated state not exited a step is valid, its loads reading what `f` picks, the store's
where its address names bytes. -/
theorem progress (f : List Loc → Val) {s : TState Reg} {rs : List (StepOut Loc)}
    (hA : KAnn 11 (ann env (vals (.ctaid .x)) (vals (.tid .x))) s rs)
    (hx : ¬Exited env s) (hst : s.pc = 8 → (env.bytes (.sp .global) 4 4 (s.num env (.disp 8 64 0))).isSome) :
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
theorem threads {d : KDecoded} (hD : d.Is body [.ctaid .x, .tid .x] params) :
    KThreads d 11 ann fun env s => s.pc = 8 → (env.bytes (.sp .global) 4 4 (s.num env (.disp 8 64 0))).isSome :=
  ⟨fun _ _ hk => by simp [hk.code_is hD, body], fun _ _ hk hc ht => (annot hk hD hc ht).inv,
    fun _ _ hk f _ _ hA hx hP => progress hk hD f hA hx hP⟩

/-- **Each step isolates its records** (`isolated_param_loads`): the kernel loads only its parameters and stores only to
`.global`. -/
theorem isolated {ℓ : KLaunch} {d : KDecoded} (hD : d.Is body [.ctaid .x, .tid .x] params) (t s r u)
    (h : Valid ((ℓ.prog d).env t) s r u) : Prog.Isolated (fun _ l => ∃ a b, l = .heap a b) t r := by
  refine isolated_param_loads hD.vars (by decide) (hD.body ▸ by decide) (fun g sp k ds a m => ?_)
    (fun g k ds a m => ?_) (fun g sp k a xs m => ?_) t h <;> simp [hD.body, body] at m <;> tauto

/-- The records of a launch's thread are plain, and none but thread `(0, 0)` accesses memory. -/
theorem plain {ℓ : KLaunch} {d : KDecoded} {c t : Nat} {s : TState Reg} {rs : List (StepOut Loc)}
    (hA : KAnn 11 (ann (ℓ.env d c t) c t) s rs) :
    (∀ r ∈ rs, r.Plain) ∧ (¬(c = 0 ∧ t = 0) → ∀ r ∈ rs, r.own = [] ∨ r.own = [[.exit]]) := by
  obtain ⟨-, hle, hA⟩ := hA
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle
  interval_cases k <;> simp only [ann] at hA
  all_goals try casesm* _ ∨ _, _ ∧ _, ∃ _, _
  all_goals subst_vars
  all_goals simp_all [StepOut.Plain, Ev.Plain, e, ld0, ld1, stw, ex, recs0, recs1, p0, p1]
  all_goals simpa using KLaunch.bytes_plain _ _ _ _ _ _ _ ‹_›

/-- The events of thread `(0, 0)`'s complete run, by position. -/
theorem pos0 (u w : Val) (n0 : Nat) (ls : List Loc) : positions (recs0 u w n0 ls) =
    [(5, 0, 0, .acc ⟨p0, .read .weak .ret u⟩), (6, 0, 0, .acc ⟨p1, .read .weak .ret w⟩),
     (8, 0, 0, .acc ⟨ls, .write .weak (n0 % 2 ^ (8 * 4))⟩), (9, 0, 0, .exit)] := rfl

/-! ## The launch -/

/-- The 1-D launches: `G` CTAs of `B` threads, the value `v` and the pointer `p`. -/
abbrev launch (G B v p : Nat) (allocs : List Alloc) : KLaunch := KLaunch.line G B 0 [v, p] allocs

/-- The word the pointer names: its four bytes, least significant first. -/
def word (a off : Nat) : List Loc := (List.range 4).map fun j => .heap a (off + j)

section Launch

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {G B v p : Nat} {allocs : List Alloc}
include hd

theorem th_annot (hG : G < 2 ^ 31) (hB : B ≤ 1024)
    (th : Fin (launch G B v p allocs).nctas × Fin (launch G B v p allocs).nthreads) :
    Annot ((launch G B v p allocs).env d th.1 th.2)
      (KAnn 11 (ann ((launch G B v p allocs).env d th.1 th.2) th.1 th.2)) μ :=
  KLaunch.line_th (Q := fun env c t => Annot env (KAnn 11 (ann env c t)) μ)
    (fun _ _ hk hc ht => annot hk (KDecoded.is_of decoded hd) hc ht) hG hB th

/-- **No thread's run has more than 11 steps**, for every 1-D launch the contract admits: no run of a thread from its
start is longer (a bound on length; that a thread not exited can step is `defined`'s). -/
theorem ends (hℓ : (launch G B v p allocs).Admits d)
    (th : Fin (launch G B v p allocs).nctas × Fin (launch G B v p allocs).nthreads) {rs : List (StepOut Loc)}
    {s : TState Reg}
    (g : Run ((launch G B v p allocs).env d th.1 th.2) ((launch G B v p allocs).env d th.1 th.2).start rs s) :
    rs.length ≤ 11 := by
  obtain ⟨⟨hG, -⟩, ⟨hB, -⟩, -⟩ := hℓ
  have := (th_annot hd hG hB th).bound g
  simpa only [μ, KLaunch.start_pc, Nat.sub_zero] using this

#print axioms ends

end Launch

/-! ## The parameters, for every decode with `K1`'s (the broken copy's in `Neg.lean` too) -/

section Params

variable {d : KDecoded} {code : List (Guard Reg × Instr Reg)} {sr : List PTX.SReg} (hD : d.Is code sr params)
  {G B v p : Nat} {allocs : List Alloc}
include hD

/-- The parameters' bytes start as their arguments'. -/
theorem init_p0 : ∀ j l, p0[j]? = some l → (launch G B v p allocs).init d l = .num (v / 256 ^ j % 256) :=
  KLaunch.init_locs (q := params[0]) (k := 4) (by rw [hD.params]; simp [params, launch, KLaunch.line])
theorem init_p1 : ∀ j l, p1[j]? = some l → (launch G B v p allocs).init d l = .num (p / 256 ^ j % 256) :=
  KLaunch.init_locs (q := params[1]) (k := 8) (by rw [hD.params]; simp [params, launch, KLaunch.line])

variable (hℓ : (launch G B v p allocs).Admits d) {a off : Nat} {A' : Alloc} (hA : allocs[a]? = some A')
  (hp : p = A'.base + off) (ho : off + 4 ≤ A'.size) (hal : p % 4 = 0)
include hℓ hA hp ho hal

/-- The word's bytes, for every thread. -/
theorem bytes_word (c t : Nat) :
    ((launch G B v p allocs).env d c t).bytes (.sp .global) 4 4 p = some (word a off) :=
  KLaunch.elem_bytes hD hℓ hA hp ho hal (by decide) c t

/-- The arguments' ranges: `v` a `.u32`, `p` below `2^64`. -/
theorem args_lt : v < 2 ^ 32 ∧ p < 2 ^ 64 := by
  obtain ⟨-, -, -, hargs, hbelow, -, -⟩ := hℓ
  have hAb : A'.base + A'.size ≤ 2 ^ 64 := hbelow A' (List.mem_of_getElem? hA)
  have := hargs params[0] v (by rw [hD.params]; simp [params, launch, KLaunch.line])
  exact ⟨by simpa [params] using this, by omega⟩

end Params

/-! ## The theorems -/

section Thm

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {G B v p : Nat} {allocs : List Alloc}
  (hℓ : (launch G B v p allocs).Admits d) {a off : Nat} {A' : Alloc} (hA : allocs[a]? = some A')
  (hp : p = A'.base + off) (ho : off + 4 ≤ A'.size) (hal : p % 4 = 0)
include hd hℓ hA hp ho hal

/-- **The guarded store writes `v` to the word, for every 1-D launch the contract admits.** Let the code be what the
file's text decodes to, and let the second argument `p` point to byte `off` of an allocation `A'`, 4-byte aligned, the
word inside `A'`. Every admitted execution of every complete run has no fault (`Exec.Faulty`: no race, no read of
leftover contents, no invalid access, …) and no stall (`Exec.HangAt`). One store `st` writes the first argument `v` to
the word; every other write overlapping it precedes it in coherence order, and every write but the initial values is
`st`. -/
theorem guarded_store
    {runs : Fin (launch G B v p allocs).nctas × Fin (launch G B v p allocs).nthreads → List (StepOut Loc)}
    (hc : ((launch G B v p allocs).prog d).Complete runs) {E : Type}
    {X : Exec (ids (Fin (launch G B v p allocs).nctas × Fin (launch G B v p allocs).nthreads) Nat Nat Loc) E}
    (hx : ((launch G B v p allocs).prog d).Executes runs X) (hadm : X.Admitted) :
    ¬X.Faulty ∧ (∀ D, ¬X.HangAt D) ∧ ∃ st, X.Writes st ∧ ¬X.IsInit st ∧ X.fp st = word a off ∧ X.wv st = .num v ∧
      (∀ w, X.Writes w → X.Overlap w st → w ≠ st → X.co w st) ∧ ∀ w, X.Writes w → ¬X.IsInit w → w = st := by
  obtain ⟨hG0, hG, hB0, hB⟩ := KLaunch.line_shape hℓ
  have hD := KDecoded.is_of decoded hd
  obtain ⟨hv, hp64⟩ := args_lt hD hℓ hA hp ho hal
  have hs := (threads hD).solo hG hB plain hG0 hB0 hc.valid
  obtain ⟨s, g, hxs⟩ := hc.run (hc.not_cancels (hD.noCancel (by simp [body]))) (KLaunch.th0 hG0 hB0)
  rcases (threads hD).th_exited hG hB _ g hxs with ⟨-, -, u, w, n0, n1, ls, hn0, hn1, hls, hr⟩ | ⟨h, -⟩
  swap; · exact absurd ⟨rfl, rfl⟩ h
  -- the loads return the arguments; the store writes `v` to the word, the one store
  obtain ⟨x0, rfl, hx0⟩ := Solo.read hx hs hadm (i := 5) (fp := p0) (u := u) (by rw [hr, pos0]; simp +contextual)
    (by rw [hr, pos0]; simp +contextual) v (init_p0 hD)
  obtain ⟨x1, rfl, hx1⟩ := Solo.read hx hs hadm (i := 6) (fp := p1) (u := w) (by rw [hr, pos0]; simp +contextual)
    (by rw [hr, pos0]; simp +contextual) p (init_p1 hD)
  have hn0' : n0 % 2 ^ (8 * 4) = v := by simp [Loaded, p0] at hn0 hx0 hv ⊢; omega
  have hn1' : n1 = p := by simp [Loaded, p1] at hn1 hx1 hp64 ⊢; omega
  rw [hn1', Nat.mod_eq_of_lt hp64, bytes_word hD hℓ hA hp ho hal] at hls
  cases hls
  obtain ⟨st, -, hw, hi, hfp, hwv, hco, honly⟩ := Solo.write_only hx hs hadm (i := 8) (fp := word a off)
    (n := n0 % 2 ^ (8 * 4)) (by rw [hr, pos0]; simp +contextual) (by rw [hr, pos0]; simp +contextual)
  have hsafe := Solo.safe hx hs hadm
    (fun i fp u hm l hl => by
      rw [hr, pos0] at hm; simp at hm
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hl
      rcases hm with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
      · rw [init_p0 hD j l hj]; simp
      · rw [init_p1 hD j l hj]; simp)
  exact ⟨hsafe.1, hsafe.2, st, hw, hi, hfp, by rw [hwv, hn0'], hco, honly⟩

#print axioms guarded_store

/-- **`k1` is not undefined, for every 1-D launch the contract admits whose second argument `p` points to a 4-byte-aligned word inside an allocation (`hA`, `hp`, `ho`, `hal`)**: no admitted execution of runs of its threads
stopped anywhere, with records issued past failed lines (each step isolates its records, `isolated`), leaves a thread
where no step is valid. The store is the one step that could fail (its address must
name bytes): an admitted execution has no non-initial write before it, so the pointer load returns `p`, whose word has
bytes. -/
theorem defined : ¬((launch G B v p allocs).prog d).Undefined := by
  rw [Prog.undefined_iff_of_isolated (isolated (KDecoded.is_of decoded hd))]
  rintro ⟨runs, ⟨hrun, -⟩, hstuck, E, X, hx, hadm⟩
  obtain ⟨hG0, hG, hB0, hB⟩ := KLaunch.line_shape hℓ
  have hD := KDecoded.is_of decoded hd
  obtain ⟨-, hp64⟩ := args_lt hD hℓ hA hp ho hal
  have hs := (threads hD).solo hG hB plain hG0 hB0 hrun
  refine Prog.not_stuck (fun th => (th_annot hd hG hB th).inv) (fun th s hAs hxs => ?_) hstuck
  refine (fun ⟨r, s', hv, _⟩ => ⟨r, s', hv⟩) ((threads hD).th_progress hG hB th (fun _ => .num 0) hAs hxs fun hpc => ?_)
  -- at the store, thread `(0, 0)`'s pointer load read `p`
  obtain ⟨-, -, hA'⟩ := hAs
  rw [hpc] at hA'; simp only [ann] at hA'
  obtain ⟨h0, h1, u, w, n0, n1, -, hn1, -, h8, hrs⟩ := hA'
  obtain rfl : th = KLaunch.th0 hG0 hB0 := Prod.ext (Fin.ext h0) (Fin.ext h1)
  have hpos : positions [e, e, e, e, e, ld0 u, ld1 w, e] =
      [(5, 0, 0, .acc ⟨p0, .read .weak .ret u⟩), (6, 0, 0, .acc ⟨p1, .read .weak .ret w⟩)] := rfl
  obtain ⟨x1, rfl, hx1⟩ := Solo.read hx hs hadm (i := 6) (fp := p1) (u := w) (by rw [hrs, hpos]; simp +contextual)
    (by rw [hrs, hpos]; simp +contextual) p (init_p1 hD)
  have hn1' : n1 = p := by simp [Loaded, p1] at hn1 hx1 hp64 ⊢; omega
  rw [num_disp h8, hn1', Nat.mod_eq_of_lt hp64]; simp [bytes_word hD hℓ hA hp ho hal]

#print axioms defined

omit hA hp ho hal in
/-- **`k1-guarded-store` does not hang** (`Prog.Hangs`), for every 1-D launch the contract admits, over every run of its threads
stopped anywhere: one thread alone accesses memory, and nothing blocks (`Solo.not_hangs`). -/
theorem not_hangs : ¬((launch G B v p allocs).prog d).Hangs := by
  obtain ⟨hG0, hG, hB0, hB⟩ := KLaunch.line_shape hℓ
  exact Solo.not_hangs fun _ hrun => (threads (KDecoded.is_of decoded hd)).solo hG hB plain hG0 hB0 hrun

#print axioms not_hangs

/-- **`k1` is realizable, for every 1-D launch the contract admits whose second argument `p` points to a 4-byte-aligned word inside an allocation (`hA`, `hp`, `ho`, `hal`)**: a complete run of every thread (thread `(0, 0)`
loads `v` and `p` and stores `v` to the word, every other thread exits), meeting no warp instance, has an admitted
execution (`Real.X`), in which the store writes `v` to the word. -/
theorem realizable : ∃ runs, ((launch G B v p allocs).prog d).Complete runs ∧ ((launch G B v p allocs).prog d).Met runs ∧
    ∃ (E : Type) (X : Exec (ids (Fin (launch G B v p allocs).nctas × Fin (launch G B v p allocs).nthreads) Nat Nat Loc) E),
      ((launch G B v p allocs).prog d).Executes runs X ∧ X.Admitted ∧
      ∃ st, X.Writes st ∧ ¬X.IsInit st ∧ X.fp st = word a off ∧ X.wv st = .num v := by
  obtain ⟨hG0, hG, hB0, hB⟩ := KLaunch.line_shape hℓ
  have hD := KDecoded.is_of decoded hd
  obtain ⟨hv, hp64⟩ := args_lt hD hℓ hA hp ho hal
  have hf0 : (launch G B v p allocs).inits d p0 = .num v := KLaunch.inits_eq (init_p0 hD) (by simpa [p0] using hv)
  have hf1 : (launch G B v p allocs).inits d p1 = .num p := KLaunch.inits_eq (init_p1 hD) (by simpa [p1] using hp64)
  -- every thread runs to its exit, its loads reading `v` and `p`
  obtain ⟨runs, hc, hq⟩ := KLaunch.choose_runs (ℓ := launch G B v p allocs) (Q := ReadsBy ((launch G B v p allocs).inits d)) fun th => by
    obtain ⟨rs, s, g, hxs, -, hq⟩ := (th_annot hd hG hB th).exists_complete (ReadsBy ((launch G B v p allocs).inits d))
      fun s rs hAs hq hxs => (threads hD).th_progress hG hB th _ hAs hxs fun hpc => by
        obtain ⟨-, -, hA'⟩ := hAs
        rw [hpc] at hA'; simp only [ann] at hA'
        obtain ⟨-, -, u, w, n0, n1, -, hn1, -, h8, rfl⟩ := hA'
        obtain rfl : w = .num p := (hq (ld1 w) (by simp) p1 w rfl).trans hf1
        have : n1 = p := by simp [Loaded] at hn1 hp64 ⊢; omega
        rw [num_disp h8, this, Nat.mod_eq_of_lt hp64]; simp [bytes_word hD hℓ hA hp ho hal]
    exact ⟨rs, s, g, hxs, hq⟩
  have hs := (threads hD).solo hG hB plain hG0 hB0 hc.valid
  obtain ⟨s, g, hxs⟩ := hc.run (hc.not_cancels (hD.noCancel (by simp [body]))) (KLaunch.th0 hG0 hB0)
  rcases (threads hD).th_exited hG hB _ g hxs with ⟨-, -, u, w, n0, n1, ls, hn0, hn1, hls, hr⟩ | ⟨h, -⟩
  swap; · exact absurd ⟨rfl, rfl⟩ h
  have hmem : ∀ r ∈ recs0 u w n0 ls, ReadsBy ((launch G B v p allocs).inits d) r := hr ▸ hq _
  obtain rfl : u = .num v := (hmem (ld0 u) (by simp [recs0]) p0 u rfl).trans hf0
  obtain rfl : w = .num p := (hmem (ld1 w) (by simp [recs0]) p1 w rfl).trans hf1
  have hn0' : n0 % 2 ^ (8 * 4) = v := by simp [Loaded] at hn0 hv ⊢; omega
  have hn1' : n1 = p := by simp [Loaded] at hn1 hp64 ⊢; omega
  rw [hn1', Nat.mod_eq_of_lt hp64, bytes_word hD hℓ hA hp ho hal] at hls
  cases hls
  -- its execution: the loads read the parameters' initial bytes
  have hadm := Real.solo_admitted hs fun i fp u hm => by
    rw [hr, pos0] at hm; simp at hm
    rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨by rw [hr, pos0]; simp +contextual, by simp [p0],
        (List.nodup_range).map fun _ _ h => by cases h; rfl, KLaunch.init_num (init_p0 hD), hf0.symm⟩
    · exact ⟨by rw [hr, pos0]; simp +contextual, by simp [p1],
        (List.nodup_range).map fun _ _ h => by cases h; rfl, KLaunch.init_num (init_p1 hD), hf1.symm⟩
  have hx := Real.executes (P := (launch G B v p allocs).prog d) fun t r hr => StepOut.Closed.of_nil (hs.plain t r hr).1
  obtain ⟨st, -, hw, hi, hfp, hwv, -⟩ := Solo.write_only hx hs hadm (i := 8) (fp := word a off)
    (n := n0 % 2 ^ (8 * 4)) (by rw [hr, pos0]; simp +contextual) (by rw [hr, pos0]; simp +contextual)
  exact ⟨runs, hc, KLaunch.met_plain hs.plain, _, _, hx, hadm, st, hw, hi, hfp, by rw [hwv, hn0']⟩

#print axioms realizable

end Thm

/-! ## A misaligned pointer: undefined -/

section Undefined

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {G B v p : Nat} {allocs : List Alloc}
  (hℓ : (launch G B v p allocs).Admits d)
include hd hℓ

/-- **`k1` is undefined where its pointer is not 4-byte aligned**, for every 1-D launch the contract admits with
`p % 4 ≠ 0`: runs of its threads (thread `(0, 0)` loads `v` and `p` and stops at its store, every other thread exits),
meeting no warp instance, have an admitted execution (`Real.X`) and leave thread `(0, 0)` at its store, where no step
is valid (the address names no bytes, S:5605–5614). So `guarded_store`'s, `defined`'s and `realizable`'s premise `hal`
does work. -/
theorem undefined_misaligned (hal' : p % 4 ≠ 0) : ((launch G B v p allocs).prog d).Undefined := by
  obtain ⟨hG0, hG, hB0, hB⟩ := KLaunch.line_shape hℓ
  have hD := KDecoded.is_of decoded hd
  have hp64 : p < 2 ^ 64 := by
    have := hℓ.2.2.2.1 params[1] p (by rw [hD.params]; simp [params, launch, KLaunch.line]); simpa [params] using this
  have hnone : ∀ c t, ((launch G B v p allocs).env d c t).bytes (.sp .global) 4 4 p = none := fun c t => by
    have hloc : ((launch G B v p allocs).env d c t).locate (.sp .global) 4 p = none := by
      simp only [KLaunch.env, Front.threadEnv, KLaunch.locate, hD.locateIn_global c t 4 p]
      unfold KLaunch.allocLoc; rw [if_neg hal']
    simp [Env.bytes, hloc]
  have hf1 : (launch G B v p allocs).inits d p1 = .num p := KLaunch.inits_eq (init_p1 hD) (by simpa [p1] using hp64)
  -- every thread runs to its exit or to the store, its loads reading `v` and `p`
  have hrun := fun (th : Fin (launch G B v p allocs).nctas × Fin (launch G B v p allocs).nthreads) =>
    (th_annot hd hG hB th).exists_until (ReadsBy ((launch G B v p allocs).inits d)) (fun s _ => s.pc = 8)
    fun s rs hAs _ hxs hs => (threads hD).th_progress hG hB th _ hAs hxs fun h => absurd h hs
  choose rs s g hxs hAs hq using hrun
  let t0 := KLaunch.th0 (D := 0) (args := [v, p]) (allocs := allocs) hG0 hB0
  -- thread `(0, 0)` stops at its store: past it, its pointer would have named bytes
  have h10 : (s t0).pc = 8 := by
    rcases hxs t0 with hx | h
    · exfalso
      rcases (threads hD).th_exited hG hB t0 (g t0) hx with ⟨-, -, u, w, n0, n1, ls, -, hn1, hls, hr⟩ | ⟨h, -⟩
      · obtain rfl : w = .num p := (hq t0 (ld1 w) (by rw [hr]; simp [recs0]) p1 w rfl).trans hf1
        have : n1 = p := by simp [Loaded] at hn1 hp64 ⊢; omega
        rw [this, Nat.mod_eq_of_lt hp64, hnone] at hls; cases hls
      · exact h ⟨rfl, rfl⟩
    · exact h
  have hA0 := (hAs t0).2.2
  rw [h10] at hA0; simp only [ann] at hA0
  obtain ⟨-, -, u, w, n0, n1, -, hn1, -, h8, hr⟩ := hA0
  have hu : u = (launch G B v p allocs).inits d p0 := hq t0 (ld0 u) (by rw [hr]; simp) p0 u rfl
  obtain rfl : w = .num p := (hq t0 (ld1 w) (by rw [hr]; simp) p1 w rfl).trans hf1
  have hn1' : n1 = p := by simp [Loaded] at hn1 hp64 ⊢; omega
  have hs := (threads hD).solo hG hB plain hG0 hB0 (runs := rs) fun th => ⟨s th, g th⟩
  have hpos : positions [e, e, e, e, e, ld0 u, ld1 (.num p), e] =
      [(5, 0, 0, .acc ⟨p0, .read .weak .ret u⟩), (6, 0, 0, .acc ⟨p1, .read .weak .ret (.num p)⟩)] := rfl
  have hadm := Real.solo_admitted hs fun i fp u hm => by
    rw [hr, hpos] at hm; simp at hm
    rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨by rw [hr, hpos]; simp +contextual, by simp [p0],
        (List.nodup_range).map fun _ _ h => by cases h; rfl, KLaunch.init_num (init_p0 hD), hu⟩
    · exact ⟨by rw [hr, hpos]; simp +contextual, by simp [p1],
        (List.nodup_range).map fun _ _ h => by cases h; rfl, KLaunch.init_num (init_p1 hD), hf1.symm⟩
  have hcode := (KLaunch.kenv (launch G B v p allocs) d t0.1 t0.2).code_is hD
  have hruns := Prog.runs_of (hD.noCancel (by simp [body])) (fun th => ⟨s th, g th⟩)
    (KLaunch.met_plain hs.plain)
  refine Prog.OrdinaryFailure.undefined ⟨rs, hruns, ⟨t0, s t0, g t0, fun hx => ?_, fun r s' hv => ?_⟩,
    _, _, Real.executes fun t r hr => StepOut.Closed.of_nil (hs.plain t r hr).1, hadm⟩
  · have : ((launch G B v p allocs).env d t0.1 t0.2).code[(s t0).pc]? = none := hx
    simp [hcode, h10, body] at this
  · have hv' : Valid ((launch G B v p allocs).env d t0.1 t0.2) (s t0) r s' := hv
    obtain ⟨l, -, hl, -⟩ := valid_st (by rw [hcode, h10]; rfl) hv'
    rw [num_disp h8, hn1', Nat.mod_eq_of_lt hp64, hnone] at hl; cases hl

#print axioms undefined_misaligned

end Undefined

end Lachesis.K1
