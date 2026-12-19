import Proofs.Small.K1.Theorem

/-!
# A correctly rounded float scaling

**What is proved.** Take any 1-D launch the contract admits whose pointer argument names a 4-byte-aligned word inside
an allocation, and whose first argument is the bits `v` of an `.f32`. In every admitted execution of every complete
run, nothing faults (a race included) and nothing stalls; the kernel's one store is the only write besides the initial
values and the word's last write in coherence order, and it writes a result PTX allows for `mul.rn.f32` on `v` and
`1.5` (`scaled_store`). Where the product is not a NaN (`v` is not one), that result is the exact product `v · 1.5`
rounded to nearest, ties to even, into `.f32`: the correctly rounded product (`rounded_store`). Where it is a NaN, the
result may be any `.f32` NaN, since single-precision instructions return an unspecified NaN (S:11218–11219;
`gives_nan`). At the tie `v = 1 + 2⁻²³` (`0x3F800001`) the word gets the even neighbour `0x3FC00002`, not the
truncated `0x3FC00001` (`rounded_tie`). The program is not undefined (`defined`) and does not hang under fair
scheduling (`not_hangs`, D-FAIR), no thread's run exceeds 12 steps (`ends`), and where the product is not a NaN a
complete run storing it exists (`realizable`).

**The kernel** (`text`, in this file) is `kernels/k1-guarded-store.ptx` with an `.f32` value and one more
instruction. Thread 0 of CTA 0 loads its two parameters, an `.f32` value and a pointer, computes `mul.rn.f32 %f2, %f1,
0f3FC00000` (`1.5`), and stores the product through the pointer. Every other thread branches to its `ret`.

**The launch contract** is `K1`'s: a 1-D grid of `G` CTAs of `B` threads, no dynamic shared memory and no stated cluster
shape, admitted by `KLaunch.Admits`.

**The premises.** The pointer `p` is `A'.base + off` for an allocation `A'`, with `off + 4 ≤ A'.size` and `p % 4 = 0`;
`scaled_store`, `rounded_store`, `rounded_tie`, `defined` and `realizable` take them. `rounded_store` and `realizable`
take the rounded product `r` (`Float.Fmt.round` of `Float.Ex.mul`), which exists exactly where the product is not a
NaN.

**The limits** are `K1`'s: 2-D and 3-D launches, and launches that state a cluster shape, are left out. The misaligned
pointer, which `K1` proves makes its program undefined, is not treated here.

**The proof** is `K1`'s on `Proofs/Kit/Kit.lean`, with the floating-point line added: at it a step is always valid
(`gives_apply`), and where the product is not a NaN the one value PTX allows is its rounding (`gives_some`).
-/

namespace Lachesis.KScale

open Lachesis Lachesis.Exec
open Lachesis.Front hiding flag R
open Lachesis.K1 (e ex stw recs1 flag launch word)

set_option linter.unusedSectionVars false

/-- The kernel's text. -/
def text : String :=
  ".version 9.0\n.target sm_90a\n.address_size 64\n\n" ++
  ".visible .entry kscale(.param .f32 kscale_param_0, .param .u64 kscale_param_1)\n{\n" ++
  "\t.reg .pred \t%p<2>;\n\t.reg .b32 \t%r<4>;\n\t.reg .f32 \t%f<3>;\n\t.reg .b64 \t%rd<3>;\n\n" ++
  "\tmov.u32 \t%r1, %ctaid.x;\n\tmov.u32 \t%r2, %tid.x;\n\tor.b32 \t%r3, %r2, %r1;\n" ++
  "\tsetp.ne.s32 \t%p1, %r3, 0;\n\t@%p1 bra \t$L__BB0_2;\n" ++
  "\tld.param.f32 \t%f1, [kscale_param_0];\n\tld.param.u64 \t%rd1, [kscale_param_1];\n" ++
  "\tcvta.to.global.u64 \t%rd2, %rd1;\n\tmul.rn.f32 \t%f2, %f1, 0f3FC00000;\n\tst.global.f32 \t[%rd2], %f2;\n" ++
  "$L__BB0_2:\n\tret;\n}\n"

/-- The floating-point line's computation: `mul.rn.f32`, one element, no `.ftz`, no `.sat`. -/
abbrev o : AluOp := .flt .mul Float.f32 1 .rn false false

/-- `1.5`'s bits. -/
def c15 : Nat := 0x3FC00000

/-- The code with `%ctaid.x` in register 0 and `%tid.x` in register 1 at entry. -/
def body : List (Guard Reg × Instr Reg) :=
  [(none, .alu .mov 2 [.reg 0]), (none, .alu .mov 3 [.reg 1]), (none, .alu (.or 32) 4 [.reg 3, .reg 2]),
   (none, .alu (.setp .ne 32 true) 5 [.reg 4, .imm 0]), (some (5, true), .bra 10),
   (none, .ld .weak (.sp .param) 4 [6] (.imm (2 ^ 18))),
   (none, .ld .weak (.sp .param) 8 [7] (.imm (2 ^ 18 * 2))),
   (none, .alu .mov 8 [.reg 7]), (none, .alu o 9 [.reg 6, .imm c15]),
   (none, .st .weak (.sp .global) 4 (.disp 8 64 0) [.reg 9]),
   (none, .exit), (none, .exit)]

/-- The parameters as the decode places them. -/
def params : List Var :=
  [{ name := "kscale_param_0", space := .param, base := 2 ^ 18, size := 4, align := 4 },
   { name := "kscale_param_1", space := .param, base := 2 ^ 18 * 2, size := 8, align := 8 }]

/-- The parameters' bytes. -/
def p0 : List Loc := (List.range 4).map (.byte "kscale_param_0" none)
def p1 : List Loc := (List.range 8).map (.byte "kscale_param_1" none)

/-- **The decode, from the text** (`decodeKernelText`). -/
theorem decoded : checkText text body [.ctaid .x, .tid .x] params = true := by native_decide

/-! ## The floating-point line -/

/-- `o` on `x` and 1.5 has one element (`AluOp.lanes`): the exact product of the two `.f32` values rounded to nearest,
ties to even, into `.f32` (`Float.Fmt.round`), `none` where it is a NaN. -/
theorem lanes_o (x : Nat) : o.lanes [x, c15] = some (Float.f32,
    [Float.f32.round .rn false false ((Float.f32.ex false x).mul (Float.f32.ex false c15))]) := by
  simp [Float.Arith.eval, c15]

/-- PTX gives `o` on any `x` and 1.5 its value `AluOp.apply`: the rounded product, or where that is a NaN the canonical
`.f32` NaN, one of the NaNs PTX allows there. -/
theorem gives_apply (x : Nat) : o.gives [x, c15] (o.apply [x, c15]) :=
  AluOp.gives_f32_apply .mul .rn false false [x, c15]

/-- Where the product is not a NaN, the one value PTX gives is its rounding. -/
theorem gives_some {x r y : Nat}
    (hr : Float.f32.round .rn false false ((Float.f32.ex false x).mul (Float.f32.ex false c15)) = some r)
    (hy : o.gives [x, c15] y) : y = r := by
  exact (AluOp.gives_flt_some (o := .mul) (f := Float.f32) (m := .rn) (ftz := false) (sat := false)
    (xs := [x, c15]) hr).1 hy

/-- Where the product is a NaN (`x` a NaN), PTX gives any `.f32` NaN. -/
theorem gives_nan {x y : Nat}
    (hr : Float.f32.round .rn false false ((Float.f32.ex false x).mul (Float.f32.ex false c15)) = none) :
    o.gives [x, c15] y ↔ y < 2 ^ 32 ∧ (Float.f32.model y).isNaN := by
  exact AluOp.gives_flt_none (o := .mul) (f := Float.f32) (m := .rn) (ftz := false) (sat := false)
    (xs := [x, c15]) hr

/-- A rounded `.f32` value has 32 bits. -/
theorem round_lt {m : Float.Mode} {ftz sf : Bool} {x : Float.Ex} {r : Nat}
    (h : Float.f32.round m ftz sf x = some r) : r < 2 ^ 32 :=
  Float.f32_round_lt h

/-- `1 + 2⁻²³` times 1.5 is `1.5 + 2⁻²³ + 2⁻²⁴`, halfway between `1.5 + 2⁻²³` (`0x3FC00001`) and `1.5 + 2⁻²²`
(`0x3FC00002`): rounded to the even one. -/
theorem tie_value :
    Float.f32.round .rn false false ((Float.f32.ex false 0x3F800001).mul (Float.f32.ex false c15)) = some 0x3FC00002 := by
  decide

/-! ## The threads -/

/-- The loads of this kernel's parameters; the rest are K1's (`K1.e`, `K1.stw`, `K1.ex`, `K1.recs1`). -/
def ld0 (u : Val) : StepOut Loc := ⟨[[.acc ⟨p0, .read .weak .ret u⟩]], []⟩
def ld1 (w : Val) : StepOut Loc := ⟨[[.acc ⟨p1, .read .weak .ret w⟩]], []⟩

/-- Thread `(0, 0)`'s complete run, storing `y`. -/
def recs0 (u w : Val) (y : Nat) (ls : List Loc) : List (StepOut Loc) :=
  [e, e, e, e, e, ld0 u, ld1 w, e, e, stw ls y, ex]

/-- **The code's annotation**, line by line, for the thread whose `%ctaid.x` is `c` and `%tid.x` is `t`: the records
emitted so far, and the registers later lines read. Line 12 is the exited state. -/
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
  | 9, s, rs => c = 0 ∧ t = 0 ∧ ∃ u w n0 n1 y, Loaded 4 u n0 ∧ Loaded 8 w n1 ∧ o.gives [n0, c15] y ∧
      s.regs 8 = some n1 ∧ s.regs 9 = some y ∧ rs = [e, e, e, e, e, ld0 u, ld1 w, e, e]
  | 10, _, rs => (c = 0 ∧ t = 0 ∧ ∃ u w n0 n1 y ls, Loaded 4 u n0 ∧ Loaded 8 w n1 ∧ o.gives [n0, c15] y ∧
      env.bytes (.sp .global) 4 4 (n1 % 2 ^ 64) = some ls ∧ rs = [e, e, e, e, e, ld0 u, ld1 w, e, e, stw ls y]) ∨
      (¬(c = 0 ∧ t = 0) ∧ rs = [e, e, e, e, e])
  | 12, _, rs => (c = 0 ∧ t = 0 ∧ ∃ u w n0 n1 y ls, Loaded 4 u n0 ∧ Loaded 8 w n1 ∧ o.gives [n0, c15] y ∧
      env.bytes (.sp .global) 4 4 (n1 % 2 ^ 64) = some ls ∧ rs = recs0 u w y ls) ∨ (¬(c = 0 ∧ t = 0) ∧ rs = recs1)
  | _, _, _ => False

/-- Lines left. -/
def μ (s : TState Reg) : Nat := 12 - s.pc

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
theorem annot (hc : vals (.ctaid .x) < 2 ^ 32) (ht : vals (.tid .x) < 2 ^ 32) : Annot env (KAnn 12 (ann env (vals (.ctaid .x)) (vals (.tid .x)))) μ := by
  have hcode := hk.code_is hD
  have hp0 := bytes_p0 hk hD
  have hp1 := bytes_p1 hk hD
  refine ⟨⟨rfl, by simp [Env.start, hk.entry], by simp [Env.start, hk.entry, ann, hk.initial_is hD]⟩, ?_⟩
  rintro s rs r s' ⟨hf, hle, hA⟩ hv
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle
  interval_cases k
  on_goal 9 =>
    -- 8: `mul.rn.f32`, a value PTX gives
    obtain ⟨rfl, y, hy, rfl⟩ := valid_alu_gives (by rw [hcode, hpc]; rfl) hv
    simp only [ann] at hA
    obtain ⟨h0, h1, u, w, n0, n1, hn0, hn1, h6, h8, rfl⟩ := hA
    simp only [List.map, TState.num, TState.val, h6, Option.getD_some] at hy
    refine ⟨⟨hf, by simp [TState.adv, TState.set, hpc], ?_⟩, by simp [μ, TState.adv, TState.set, hpc]⟩
    simp only [TState.adv, TState.set, hpc, ann]
    exact ⟨h0, h1, u, w, n0, n1, y, hn0, hn1, hy, by simp [h8], by simp, rfl⟩
  all_goals try (simp [ann] at hA; done)
  all_goals kstep hcode hpc hv [KAnn, ann, μ, TState.adv, TState.set, TState.num, TState.val, e, ld0, ld1, stw,
    flag, recs0, recs1, body]

/-- **Progress**: at every annotated state not exited a step is valid, its loads reading what `f` picks, the store's
where its address names bytes. -/
theorem progress (f : List Loc → Val) {s : TState Reg} {rs : List (StepOut Loc)}
    (hA : KAnn 12 (ann env (vals (.ctaid .x)) (vals (.tid .x))) s rs)
    (hx : ¬Exited env s) (hst : s.pc = 9 → (env.bytes (.sp .global) 4 4 (s.num env (.disp 8 64 0))).isSome) :
    ∃ r s', Valid env s r s' ∧ ReadsBy f r := by
  have hcode := hk.code_is hD
  have hp0 := bytes_p0 hk hD
  have hp1 := bytes_p1 hk hD
  obtain ⟨hf, hle, hA⟩ := hA
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle
  interval_cases k
  all_goals try (simp [ann] at hA; done)
  -- 8: `mul.rn.f32`, a value PTX gives
  on_goal 9 =>
    simp only [ann] at hA
    obtain ⟨y, hy⟩ := AluOp.exists_gives_f32 .mul .rn false false [s.num env (.reg 6), s.num env (.imm c15)]
    refine progress_at hcode hpc (ReadsBy f) ?_
    simp only [body, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.getElem?_cons_succ,
      List.getElem?_cons_zero]
    refine ⟨y, ⟨[], []⟩, (s.set 9 y).adv, ?_, by simp [ReadsBy]⟩
    obtain ⟨-, -, _, _, _, _, _, _, h6, _, _⟩ := hA
    simp only [TState.num, TState.val, h6, Option.getD_some] at hy
    simp [step, hf, Guard.eval, Instr.step, TState.val, AluOp.arity,
      Float.Arith.arity, hy, h6]
  all_goals kprog hcode hpc (ReadsBy f) [KAnn, ann, Exited, body]

end Thread

/-- **The kernel's threads** (`KThreads`): the annotation, and progress where the store's address names bytes. -/
theorem threads {d : KDecoded} (hD : d.Is body [.ctaid .x, .tid .x] params) :
    KThreads d 12 ann fun env s => s.pc = 9 → (env.bytes (.sp .global) 4 4 (s.num env (.disp 8 64 0))).isSome :=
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
    (hA : KAnn 12 (ann (ℓ.env d c t) c t) s rs) :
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
theorem pos0 (u w : Val) (y : Nat) (ls : List Loc) : positions (recs0 u w y ls) =
    [(5, 0, 0, .acc ⟨p0, .read .weak .ret u⟩), (6, 0, 0, .acc ⟨p1, .read .weak .ret w⟩),
     (9, 0, 0, .acc ⟨ls, .write .weak (y % 2 ^ (8 * 4))⟩), (10, 0, 0, .exit)] := rfl

/-! ## The launch and parameters -/

section Launch

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {G B v p : Nat} {allocs : List Alloc}
include hd

theorem th_annot (hG : G < 2 ^ 31) (hB : B ≤ 1024)
    (th : Fin (launch G B v p allocs).nctas × Fin (launch G B v p allocs).nthreads) :
    Annot ((launch G B v p allocs).env d th.1 th.2)
      (KAnn 12 (ann ((launch G B v p allocs).env d th.1 th.2) th.1 th.2)) μ :=
  KLaunch.line_th (Q := fun env c t => Annot env (KAnn 12 (ann env c t)) μ)
    (fun _ _ hk hc ht => annot hk (KDecoded.is_of decoded hd) hc ht) hG hB th

/-- **No thread's run has more than 12 steps**, for every 1-D launch the contract admits. -/
theorem ends (hℓ : (launch G B v p allocs).Admits d)
    (th : Fin (launch G B v p allocs).nctas × Fin (launch G B v p allocs).nthreads) {rs : List (StepOut Loc)}
    {s : TState Reg}
    (g : Run ((launch G B v p allocs).env d th.1 th.2) ((launch G B v p allocs).env d th.1 th.2).start rs s) :
    rs.length ≤ 12 := by
  obtain ⟨⟨hG, -⟩, ⟨hB, -⟩, -⟩ := hℓ
  have := (th_annot hd hG hB th).bound g
  simpa only [μ, KLaunch.start_pc, Nat.sub_zero] using this

end Launch

section Params

variable {d : KDecoded} {code : List (Guard Reg × Instr Reg)} {sr : List PTX.SReg} (hD : d.Is code sr params)
  {G B v p : Nat} {allocs : List Alloc}
include hD

theorem init_p0 : ∀ j l, p0[j]? = some l → (launch G B v p allocs).init d l = .num (v / 256 ^ j % 256) :=
  KLaunch.init_locs (q := params[0]) (k := 4) (by rw [hD.params]; simp [params, launch, KLaunch.line])
theorem init_p1 : ∀ j l, p1[j]? = some l → (launch G B v p allocs).init d l = .num (p / 256 ^ j % 256) :=
  KLaunch.init_locs (q := params[1]) (k := 8) (by rw [hD.params]; simp [params, launch, KLaunch.line])

variable (hℓ : (launch G B v p allocs).Admits d) {a off : Nat} {A' : Alloc} (hA : allocs[a]? = some A')
  (hp : p = A'.base + off) (ho : off + 4 ≤ A'.size) (hal : p % 4 = 0)
include hℓ hA hp ho hal

theorem bytes_word (c t : Nat) :
    ((launch G B v p allocs).env d c t).bytes (.sp .global) 4 4 p = some (word a off) :=
  KLaunch.elem_bytes hD hℓ hA hp ho hal (by decide) c t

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

/-- **The scaled store writes a result PTX allows for `mul.rn.f32` on `v` and 1.5, for every 1-D launch the contract
admits.** Let the code be what the text decodes to, and let the second argument `p` point to byte `off` of an
allocation `A'`, 4-byte aligned, the word inside `A'`. Every admitted execution of every complete run has no fault
(`Exec.Faulty`: no race, no read of leftover contents, no invalid access, …) and no stall (`Exec.HangAt`). One store
`st` writes to the word a value `y` with `o.gives [v, c15] y` (`AluOp.gives`): the rounded product where it is not a
NaN (`gives_some`, `rounded_store`), any `.f32` NaN where it is (`gives_nan`). Every other write overlapping the word
precedes `st` in coherence order, and every write but the initial values is `st`. -/
theorem scaled_store
    {runs : Fin (launch G B v p allocs).nctas × Fin (launch G B v p allocs).nthreads → List (StepOut Loc)}
    (hc : ((launch G B v p allocs).prog d).Complete runs) {E : Type}
    {X : Exec (ids (Fin (launch G B v p allocs).nctas × Fin (launch G B v p allocs).nthreads) Nat Nat Loc) E}
    (hx : ((launch G B v p allocs).prog d).Executes runs X) (hadm : X.Admitted) :
    ¬X.Faulty ∧ (∀ D, ¬X.HangAt D) ∧ ∃ st, X.Writes st ∧ ¬X.IsInit st ∧ X.fp st = word a off ∧
      (∃ y, o.gives [v, c15] y ∧ X.wv st = .num (y % 2 ^ 32)) ∧
      (∀ w, X.Writes w → X.Overlap w st → w ≠ st → X.co w st) ∧ ∀ w, X.Writes w → ¬X.IsInit w → w = st := by
  obtain ⟨hG0, hG, hB0, hB⟩ := KLaunch.line_shape hℓ
  have hD := KDecoded.is_of decoded hd
  obtain ⟨hv, hp64⟩ := args_lt hD hℓ hA hp ho hal
  have hs := (threads hD).solo hG hB plain hG0 hB0 hc.valid
  obtain ⟨s, g, hxs⟩ := hc.run (hc.not_cancels (hD.noCancel (by simp [body]))) (KLaunch.th0 hG0 hB0)
  rcases (threads hD).th_exited hG hB _ g hxs with ⟨-, -, u, w, n0, n1, y, ls, hn0, hn1, hy, hls, hr⟩ | ⟨h, -⟩
  swap; · exact absurd ⟨rfl, rfl⟩ h
  obtain ⟨x0, rfl, hx0⟩ := Solo.read hx hs hadm (i := 5) (fp := p0) (u := u) (by rw [hr, pos0]; simp +contextual)
    (by rw [hr, pos0]; simp +contextual) v (init_p0 hD)
  obtain ⟨x1, rfl, hx1⟩ := Solo.read hx hs hadm (i := 6) (fp := p1) (u := w) (by rw [hr, pos0]; simp +contextual)
    (by rw [hr, pos0]; simp +contextual) p (init_p1 hD)
  have hn0' : n0 = v := by simp [Loaded, p0] at hn0 hx0 hv ⊢; omega
  have hn1' : n1 = p := by simp [Loaded, p1] at hn1 hx1 hp64 ⊢; omega
  rw [hn1', Nat.mod_eq_of_lt hp64, bytes_word hD hℓ hA hp ho hal] at hls
  cases hls
  obtain ⟨st, -, hw, hi, hfp, hwv, hco, honly⟩ := Solo.write_only hx hs hadm (i := 9) (fp := word a off)
    (n := y % 2 ^ (8 * 4)) (by rw [hr, pos0]; simp +contextual) (by rw [hr, pos0]; simp +contextual)
  have hsafe := Solo.safe hx hs hadm
    (fun i fp u hm l hl => by
      rw [hr, pos0] at hm; simp at hm
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hl
      rcases hm with ⟨-, rfl, -⟩ | ⟨-, rfl, -⟩
      · rw [init_p0 hD j l hj]; simp
      · rw [init_p1 hD j l hj]; simp)
  exact ⟨hsafe.1, hsafe.2, st, hw, hi, hfp, ⟨y, hn0' ▸ hy, hwv⟩, hco, honly⟩

/-- **`kscale` is not undefined, for every 1-D launch the contract admits**: no admitted execution of runs of its threads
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
  obtain ⟨-, -, hA'⟩ := hAs
  rw [hpc] at hA'; simp only [ann] at hA'
  obtain ⟨h0, h1, u, w, n0, n1, y, -, hn1, -, h8, -, hrs⟩ := hA'
  obtain rfl : th = KLaunch.th0 hG0 hB0 := Prod.ext (Fin.ext h0) (Fin.ext h1)
  have hpos : positions [e, e, e, e, e, ld0 u, ld1 w, e, e] =
      [(5, 0, 0, .acc ⟨p0, .read .weak .ret u⟩), (6, 0, 0, .acc ⟨p1, .read .weak .ret w⟩)] := rfl
  obtain ⟨x1, rfl, hx1⟩ := Solo.read hx hs hadm (i := 6) (fp := p1) (u := w) (by rw [hrs, hpos]; simp +contextual)
    (by rw [hrs, hpos]; simp +contextual) p (init_p1 hD)
  have hn1' : n1 = p := by simp [Loaded, p1] at hn1 hx1 hp64 ⊢; omega
  rw [num_disp h8, hn1', Nat.mod_eq_of_lt hp64]; simp [bytes_word hD hℓ hA hp ho hal]

omit hA hp ho hal in
/-- **`kscale` does not hang** (`Prog.Hangs`), for every 1-D launch the contract admits, over every run of its threads
stopped anywhere: one thread alone accesses memory, and nothing blocks (`Solo.not_hangs`). -/
theorem not_hangs : ¬((launch G B v p allocs).prog d).Hangs := by
  obtain ⟨hG0, hG, hB0, hB⟩ := KLaunch.line_shape hℓ
  exact Solo.not_hangs fun _ hrun => (threads (KDecoded.is_of decoded hd)).solo hG hB plain hG0 hB0 hrun

/-- **`kscale` stores the correctly rounded product**, for every 1-D launch the contract admits whose first argument `v`
times 1.5, rounded to nearest into `.f32`, is not a NaN, `r`: in every admitted execution of every complete run the
coherence-last write of the word is the store, the only non-initial write, and writes `r`. -/
theorem rounded_store {r : Nat}
    (hr : Float.f32.round .rn false false ((Float.f32.ex false v).mul (Float.f32.ex false c15)) = some r)
    {runs : Fin (launch G B v p allocs).nctas × Fin (launch G B v p allocs).nthreads → List (StepOut Loc)}
    (hc : ((launch G B v p allocs).prog d).Complete runs) {E : Type}
    {X : Exec (ids (Fin (launch G B v p allocs).nctas × Fin (launch G B v p allocs).nthreads) Nat Nat Loc) E}
    (hx : ((launch G B v p allocs).prog d).Executes runs X) (hadm : X.Admitted) :
    ∃ st, X.Writes st ∧ ¬X.IsInit st ∧ X.fp st = word a off ∧ X.wv st = .num r ∧
      (∀ w, X.Writes w → X.Overlap w st → w ≠ st → X.co w st) ∧ ∀ w, X.Writes w → ¬X.IsInit w → w = st := by
  obtain ⟨-, -, st, h1, h2, h3, ⟨y, hy, h4⟩, h5, h6⟩ := scaled_store hd hℓ hA hp ho hal hc hx hadm
  refine ⟨st, h1, h2, h3, ?_, h5, h6⟩
  rw [h4, gives_some hr hy, Nat.mod_eq_of_lt (round_lt hr)]

/-- At the tie `v = 1 + 2⁻²³` the word gets `0x3FC00002`, the even neighbour (truncation would give `0x3FC00001`). -/
theorem rounded_tie (hv1 : v = 0x3F800001)
    {runs : Fin (launch G B v p allocs).nctas × Fin (launch G B v p allocs).nthreads → List (StepOut Loc)}
    (hc : ((launch G B v p allocs).prog d).Complete runs) {E : Type}
    {X : Exec (ids (Fin (launch G B v p allocs).nctas × Fin (launch G B v p allocs).nthreads) Nat Nat Loc) E}
    (hx : ((launch G B v p allocs).prog d).Executes runs X) (hadm : X.Admitted) :
    ∃ st, X.Writes st ∧ ¬X.IsInit st ∧ X.fp st = word a off ∧ X.wv st = .num 0x3FC00002 := by
  obtain ⟨st, h1, h2, h3, h4, -⟩ := rounded_store hd hℓ hA hp ho hal (by rw [hv1]; exact tie_value) hc hx hadm
  exact ⟨st, h1, h2, h3, h4⟩

/-- **`kscale` is realizable, for every 1-D launch the contract admits whose product is not a NaN**: a complete run of
every thread (thread `(0, 0)` loads `v` and `p` and stores `r`, the rounded product, to the word, every other thread
exits), meeting no warp instance, has an admitted execution (`Real.X`), in which the store writes `r` to the word. So
`rounded_store` is not vacuous. -/
theorem realizable {r : Nat}
    (hr : Float.f32.round .rn false false ((Float.f32.ex false v).mul (Float.f32.ex false c15)) = some r) :
    ∃ runs, ((launch G B v p allocs).prog d).Complete runs ∧ ((launch G B v p allocs).prog d).Met runs ∧
    ∃ (E : Type) (X : Exec (ids (Fin (launch G B v p allocs).nctas × Fin (launch G B v p allocs).nthreads) Nat Nat Loc) E),
      ((launch G B v p allocs).prog d).Executes runs X ∧ X.Admitted ∧
      ∃ st, X.Writes st ∧ ¬X.IsInit st ∧ X.fp st = word a off ∧ X.wv st = .num r := by
  obtain ⟨hG0, hG, hB0, hB⟩ := KLaunch.line_shape hℓ
  have hD := KDecoded.is_of decoded hd
  obtain ⟨hv, hp64⟩ := args_lt hD hℓ hA hp ho hal
  have hf0 : (launch G B v p allocs).inits d p0 = .num v := KLaunch.inits_eq (init_p0 hD) (by simpa [p0] using hv)
  have hf1 : (launch G B v p allocs).inits d p1 = .num p := KLaunch.inits_eq (init_p1 hD) (by simpa [p1] using hp64)
  obtain ⟨runs, hc, hq⟩ := KLaunch.choose_runs (ℓ := launch G B v p allocs)
    (Q := ReadsBy ((launch G B v p allocs).inits d)) fun th => by
    obtain ⟨rs, s, g, hxs, -, hq⟩ := (th_annot hd hG hB th).exists_complete (ReadsBy ((launch G B v p allocs).inits d))
      fun s rs hAs hq hxs => (threads hD).th_progress hG hB th _ hAs hxs fun hpc => by
        obtain ⟨-, -, hA'⟩ := hAs
        rw [hpc] at hA'; simp only [ann] at hA'
        obtain ⟨-, -, u, w, n0, n1, y, -, hn1, -, h8, -, rfl⟩ := hA'
        obtain rfl : w = .num p := (hq (ld1 w) (by simp) p1 w rfl).trans hf1
        have : n1 = p := by simp [Loaded] at hn1 hp64 ⊢; omega
        rw [num_disp h8, this, Nat.mod_eq_of_lt hp64]; simp [bytes_word hD hℓ hA hp ho hal]
    exact ⟨rs, s, g, hxs, hq⟩
  have hs := (threads hD).solo hG hB plain hG0 hB0 hc.valid
  obtain ⟨s, g, hxs⟩ := hc.run (hc.not_cancels (hD.noCancel (by simp [body]))) (KLaunch.th0 hG0 hB0)
  rcases (threads hD).th_exited hG hB _ g hxs with ⟨-, -, u, w, n0, n1, y, ls, hn0, hn1, hy, hls, hr'⟩ | ⟨h, -⟩
  swap; · exact absurd ⟨rfl, rfl⟩ h
  have hmem : ∀ q ∈ recs0 u w y ls, ReadsBy ((launch G B v p allocs).inits d) q := hr' ▸ hq _
  obtain rfl : u = .num v := (hmem (ld0 u) (by simp [recs0]) p0 u rfl).trans hf0
  obtain rfl : w = .num p := (hmem (ld1 w) (by simp [recs0]) p1 w rfl).trans hf1
  have hn0' : n0 = v := by simp [Loaded] at hn0 hv ⊢; omega
  have hn1' : n1 = p := by simp [Loaded] at hn1 hp64 ⊢; omega
  rw [hn0'] at hy
  rw [hn1', Nat.mod_eq_of_lt hp64, bytes_word hD hℓ hA hp ho hal] at hls
  cases hls
  have hadm := Real.solo_admitted hs fun i fp u hm => by
    rw [hr', pos0] at hm; simp at hm
    rcases hm with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
    · exact ⟨by rw [hr', pos0]; simp +contextual, by simp [p0],
        (List.nodup_range).map fun _ _ h => by cases h; rfl, KLaunch.init_num (init_p0 hD), hf0.symm⟩
    · exact ⟨by rw [hr', pos0]; simp +contextual, by simp [p1],
        (List.nodup_range).map fun _ _ h => by cases h; rfl, KLaunch.init_num (init_p1 hD), hf1.symm⟩
  have hx := Real.executes (P := (launch G B v p allocs).prog d) fun t r hr => StepOut.Closed.of_nil (hs.plain t r hr).1
  obtain ⟨st, -, hw, hi, hfp, hwv, -⟩ := Solo.write_only hx hs hadm (i := 9) (fp := word a off)
    (n := y % 2 ^ (8 * 4)) (by rw [hr', pos0]; simp +contextual) (by rw [hr', pos0]; simp +contextual)
  have hyr : y % 2 ^ (8 * 4) = r := by rw [gives_some hr hy]; exact Nat.mod_eq_of_lt (round_lt hr)
  exact ⟨runs, hc, KLaunch.met_plain hs.plain, _, _, hx, hadm, st, hw, hi, hfp, by rw [hwv, hyr]⟩

end Thm

#print axioms scaled_store
#print axioms rounded_store
#print axioms rounded_tie
#print axioms defined
#print axioms not_hangs
#print axioms realizable
#print axioms ends
#print axioms gives_some
#print axioms gives_nan

end Lachesis.KScale
