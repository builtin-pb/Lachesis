import Proofs.Small.LastArriver.Kernel
import Proofs.Kit.Shape

/-!
# The last arriver is defined

**`defined`**: for every 1-D launch the contract admits whose first two arguments point to `G` aligned words of an
allocation each and whose last two to one word each (`Words`), no admitted execution of runs of its threads stopped
anywhere leaves a thread where no step is valid (`Prog.Undefined`).

Every annotated state not exited steps, its loads reading what any `f` picks and its atom any `v` (`Picks`; `progress`:
lines 0–19, 21 and 20–36 apart; `progress_th` for a launch's thread), where its five global accesses' addresses name
bytes. They do where the parameters' loads left the arguments (`progress_par`): the indices are the CTA's and the
loop's, below `G`, and a word of an allocation has its bytes (`bytes_w`, `bytes_1`). In an admitted execution the
parameters' loads return the arguments (`par_eq`; in `Theorem.lean`'s runs they picked them). A parameter's
load returns its argument because no step writes a parameter's byte (`Warp.param_reads`, records issued past failed
lines included), so a parameter byte's only writes are initial values, and its load reads them (`param_read`, through
`rv_of_inits`), in every launch however many CTAs store, where the kit's `Solo.read` needs one working thread.
-/

namespace Lachesis.LastArriver

open Lachesis Lachesis.Front Lachesis.Exec
open Lachesis.K1 (e stw ex word)
open Lachesis.K4 (ge off addr add ge_zero loop_lt ofInt_addr addr_mod)

set_option linter.unusedSectionVars false

/-- **A global address names an allocation's byte** in a launch of a kernel the kit pins (`KDecoded.Is`): its decode
declares no global (`KDecoded.Is.locateIn_global`; a `.param` variable is no global's, D-PWIN). -/
theorem global_alloc {d : KDecoded} {cd sr ps} (hD : d.Is cd sr ps) (ℓ : KLaunch) (c t : Nat) {al k n : Nat}
    {ls : List Loc} (h : (ℓ.env d c t).bytes (.sp .global) al k n = some ls) {l : Loc} (hl : l ∈ ls) :
    ∃ a o : Nat, l = .heap a o := by
  unfold Env.bytes at h
  by_cases hg : ((ℓ.env d c t).locate (.sp .global) al n).isSome
  swap
  · simp [hg, guard] at h
  simp only [hg, guard, ite_true, pure_bind] at h
  obtain ⟨j, -, hj⟩ := mapM_mem h l hl
  simp only [KLaunch.env, Front.threadEnv, KLaunch.locate, hD.locateIn_global] at hj
  obtain ⟨a, A, -, -, -, rfl⟩ := allocLoc_byte hj
  exact ⟨a, _, rfl⟩

/-- A record of the kernel: no unit's work, and no event or one, a write's bytes a global access's. -/
structure Glob (env : Env Reg Loc) (r : StepOut Loc) : Prop where
  unit : r.unit = []
  one : r.own = [] ∨ ∃ x, r.own = [[x]] ∧
    ∀ fp a, x = .acc ⟨fp, a⟩ → a.writes = true → ∃ al k n, env.bytes (.sp .global) al k n = some fp

theorem glob_e (env : Env Reg Loc) : Glob env e := ⟨rfl, .inl rfl⟩
theorem glob_ex (env : Env Reg Loc) : Glob env ex := ⟨rfl, .inr ⟨_, rfl, fun _ _ h => by cases h⟩⟩
theorem glob_fa (env : Env Reg Loc) : Glob env fa := ⟨rfl, .inr ⟨_, rfl, fun _ _ h => by cases h⟩⟩
theorem glob_fq (env : Env Reg Loc) : Glob env fq := ⟨rfl, .inr ⟨_, rfl, fun _ _ h => by cases h⟩⟩
theorem glob_ldx (env : Env Reg Loc) (ls : List Loc) (x : Val) : Glob env (ldx ls x) :=
  ⟨rfl, .inr ⟨_, rfl, fun _ _ h hw => by cases h; simp [Op.writes] at hw⟩⟩

/-- Such a record's event, by its position (`pos_plain`'s). -/
theorem pos_glob {env : Env Reg Loc} {rs : List (StepOut Loc)} (h : ∀ r ∈ rs, Glob env r) {i k j : Nat} {x : Ev Loc}
    (hp : (i, k, j, x) ∈ positions rs) : k = 0 ∧ j = 0 ∧ rs[i]? = some ⟨[[x]], []⟩ ∧
      ∀ fp a, x = .acc ⟨fp, a⟩ → a.writes = true → ∃ al k n, env.bytes (.sp .global) al k n = some fp := by
  simp only [positions, posFrom, List.mem_flatMap, List.mem_map, Prod.exists, Prod.mk.injEq] at hp
  obtain ⟨r, i', hr, st, k', hst, x', j', hx, rfl, rfl, rfl, rfl⟩ := hp
  simp only [List.mem_zipIdx_iff_getElem?] at hr hst hx
  obtain ⟨hu, ho | ⟨y, ho, hy⟩⟩ := h r (List.mem_of_getElem? hr)
  · rw [ho] at hst; simp at hst
  · rw [ho] at hst
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.1 hst
    simp at hk; subst hk
    obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.1 hx
    simp at hj; subst hj
    refine ⟨rfl, rfl, ?_, by simpa using hy⟩
    rw [hr]; cases r; simp_all

theorem loopR_glob (env : Env Reg Loc) (xs : List It) : ∀ r ∈ loopR xs, Glob env r := by
  intro r hr
  simp only [loopR, List.mem_flatMap, It.recs] at hr
  obtain ⟨it, -, hr⟩ := hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> first | exact glob_e env | exact glob_ldx env _ _

set_option maxHeartbeats 2000000 in
/-- **Every annotated run's records are such.** -/
theorem ann_glob {env : Env Reg Loc} {c t g : Nat} {s : TState Reg} {rs : List (StepOut Loc)}
    (hA : KAnn 33 (ann env c t g) s rs) : ∀ r ∈ rs, Glob env r := by
  obtain ⟨-, hle, hA⟩ := hA
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle
  have hs : ∀ {ls m al k n}, env.bytes (.sp .global) al k n = some ls → Glob env (stw ls m) :=
    fun h => ⟨rfl, .inr ⟨_, rfl, fun _ _ he _ => by cases he; exact ⟨_, _, _, h⟩⟩⟩
  have ha : ∀ {la u al k n}, env.bytes (.sp .global) al k n = some la → Glob env (atm la u) :=
    fun h => ⟨rfl, .inr ⟨_, rfl, fun _ _ he _ => by cases he; exact ⟨_, _, _, h⟩⟩⟩
  interval_cases k
  all_goals simp only [ann, Arr] at hA
  all_goals (try casesm* _ ∧ _, ∃ _, _, _ ∨ _)
  all_goals subst_vars
  all_goals try simp only [mid, pre, List.forall_mem_append, List.forall_mem_cons]
  all_goals and_intros
  all_goals first
    | exact loopR_glob env _
    | exact glob_e env
    | exact glob_ex env
    | exact glob_fa env
    | exact glob_fq env
    | exact glob_ldx env _ _
    | (apply hs; assumption)
    | (apply ha; assumption)
    | (intro _ h; cases h)

/-- **What a step picks**: a load's value as `f` picks it for its bytes, the atom's value `v`. -/
def Picks (f : List Loc → Val) (v : Val) (r : StepOut Loc) : Prop := ReadsBy f r ∧ ∀ la u, r = atm la u → u = v

section Thread

variable {env : Env Reg Loc} {d : KDecoded} {vals : PTX.SReg → Nat} (hk : KEnv env d vals) (hD : d.Is body sregs params)
include hk hD

set_option maxHeartbeats 4000000 in
/-- Lines 0–19 step, picking `f`'s and `v`, where the input's load, the partial's store and the atom name bytes. -/
theorem prog_a (f : List Loc → Val) (v : Val) {s : TState Reg} {rs : List (StepOut Loc)} (hhi : s.pc < 17)
    (hA : KAnn 33 (ann env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.nctaid .x))) s rs)
    (h13 : s.pc = 10 → (env.bytes (.sp .global) 4 4 (s.num env (.disp 11 64 0))).isSome)
    (h15 : s.pc = 12 → (env.bytes (.sp .global) 4 4 (s.num env (.disp 13 64 0))).isSome)
    (h17 : s.pc = 14 → (env.bytes (.sp .global) 4 4 (s.num env (.disp 7 64 0))).isSome) :
    ∃ r s', Valid env s r s' ∧ Picks f v r := by
  have hcode := hk.code_is hD
  have hp0 := bytes_p0 hk hD
  have hp1 := bytes_p1 hk hD
  have hp2 := bytes_p2 hk hD
  have hp3 := bytes_p3 hk hD
  obtain ⟨hf, hle, hA⟩ := hA
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle h13 h15 h17 hhi
  interval_cases k
  all_goals kprog hcode hpc (Picks f v) [KAnn, ann, Par, Regs, Arr, Exited, body, sregs, mid, pre, AtomOp.arity, AluOp.arity, Picks,
    atm]

set_option maxHeartbeats 4000000 in
/-- Line 21, `setp.ne.s32`: the comparison with `%nctaid.x - 1`, `AluOp.unspec` closed by `rfl` rather than unfolded
(unfolding it, the kernel's check recurses too deep). -/
theorem prog_18 (f : List Loc → Val) (v : Val) {s : TState Reg} {rs : List (StepOut Loc)} (hpc : s.pc = 18)
    (hA : KAnn 33 (ann env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.nctaid .x))) s rs) : ∃ r s', Valid env s r s' ∧ Picks f v r := by
  have hcode := hk.code_is hD
  obtain ⟨hf, -, hA⟩ := hA
  rw [hpc] at hA
  simp only [ann] at hA
  obtain ⟨-, -, _, _, _, _, _, _, _, _, _, _, _, _, _, _, k, -, -, -, -, h14, h16, -⟩ := hA
  generalize AluOp.apply (.add 32) [vals (.nctaid .x), 4294967295] = w at h16
  exact progress_at hcode hpc (Picks f v) (by
    clear hcode
    simp only [body, sregs, List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.getElem?_cons_succ,
      List.getElem?_cons_zero]
    have hu : (AluOp.setp .ne 32 true).unspec [k, w] = none := rfl
    exact ⟨AluOp.apply (.setp .ne 32 true) [k, w], ⟨[], []⟩, (s.set 17 (AluOp.apply (.setp .ne 32 true) [k, w])).adv, by
      simp [step, hf, Guard.eval, Instr.step, TState.val, AluOp.arity,
        AluOp.gives, hu, h14, h16], And.intro (fun _ _ h => by cases h) fun _ _ h => by cases h⟩)

set_option maxHeartbeats 4000000 in
/-- Lines 20 and 22–36 step, where a partial's load and the output's store name bytes; line 30's sum by hand
(`AluOp.exists_gives_f32`). -/
theorem prog_b (f : List Loc → Val) (v : Val) {s : TState Reg} {rs : List (StepOut Loc)} (hlo : 17 ≤ s.pc)
    (h21 : s.pc ≠ 18) (hA : KAnn 33 (ann env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.nctaid .x))) s rs) (hx : ¬Exited env s)
    (h29 : s.pc = 26 → (env.bytes (.sp .global) 4 4 (s.num env (.disp 22 64 0))).isSome)
    (h33 : s.pc = 30 → (env.bytes (.sp .global) 4 4 (s.num env (.disp 8 64 0))).isSome) :
    ∃ r s', Valid env s r s' ∧ Picks f v r := by
  have hcode := hk.code_is hD
  have hp0 := bytes_p0 hk hD
  have hp1 := bytes_p1 hk hD
  have hp2 := bytes_p2 hk hD
  have hp3 := bytes_p3 hk hD
  obtain ⟨hf, hle, hA⟩ := hA
  obtain ⟨k, hpc⟩ : ∃ k, s.pc = k := ⟨_, rfl⟩
  rw [hpc] at hA hle h29 h33 hlo h21
  interval_cases k
  all_goals try (simp at h21; done)
  on_goal 10 =>
    simp only [ann] at hA
    obtain ⟨n, hn⟩ := AluOp.exists_gives_f32 .add .rn false false [s.num env (.reg 18), s.num env (.reg 23)]
    refine progress_at hcode hpc (Picks f v)
      ⟨n, ⟨[], []⟩, (s.set 18 n).adv, ?_, And.intro (fun _ _ h => by cases h) fun _ _ h => by cases h⟩
    obtain ⟨-, -, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, -, h18, -, -, -,
      -, h23, -⟩ := hA
    simp only [TState.num, TState.val, h18, h23, Option.getD_some] at hn
    simp [step, hf, Guard.eval, Instr.step, TState.val, AluOp.arity,
      Float.Arith.arity, hn, h18, h23]
  all_goals kprog hcode hpc (Picks f v) [KAnn, ann, Par, Regs, Arr, Exited, body, sregs, mid, pre, AtomOp.arity, AluOp.arity, Picks,
    atm]

/-- **Progress**: at every annotated state not exited a step is valid, its loads reading what `f` picks and its atom
`v` (`Picks`), where the five global accesses' addresses name bytes. -/
theorem progress (f : List Loc → Val) (v : Val) {s : TState Reg} {rs : List (StepOut Loc)}
    (hA : KAnn 33 (ann env (vals (.ctaid .x)) (vals (.tid .x)) (vals (.nctaid .x))) s rs) (hx : ¬Exited env s)
    (h13 : s.pc = 10 → (env.bytes (.sp .global) 4 4 (s.num env (.disp 11 64 0))).isSome)
    (h15 : s.pc = 12 → (env.bytes (.sp .global) 4 4 (s.num env (.disp 13 64 0))).isSome)
    (h17 : s.pc = 14 → (env.bytes (.sp .global) 4 4 (s.num env (.disp 7 64 0))).isSome)
    (h29 : s.pc = 26 → (env.bytes (.sp .global) 4 4 (s.num env (.disp 22 64 0))).isSome)
    (h33 : s.pc = 30 → (env.bytes (.sp .global) 4 4 (s.num env (.disp 8 64 0))).isSome) :
    ∃ r s', Valid env s r s' ∧ Picks f v r := by
  by_cases h21 : s.pc = 18
  · exact prog_18 hk hD f v h21 hA
  by_cases h : s.pc < 17
  · exact prog_a hk hD f v h hA h13 h15 h17
  · exact prog_b hk hD f v (by omega) h21 hA hx h29 h33

end Thread

section Params

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {G B D pin ppart pctr pout : Nat} {allocs : List Alloc}
include hd

/-- `p` points to `n` aligned words of an allocation. -/
def Words (allocs : List Alloc) (p n : Nat) : Prop :=
  ∃ (a o : Nat) (A : Alloc), allocs[a]? = some A ∧ p = A.base + o ∧ o + 4 * n ≤ A.size ∧ p % 4 = 0

/-- The parameters' bytes start as their arguments'. -/
theorem init_p0 : ∀ j l, p0[j]? = some l →
    (launch G B D pin ppart pctr pout allocs).init d l = .num (pin / 256 ^ j % 256) :=
  KLaunch.init_locs (q := params[0]) (k := 8)
    (by rw [(KDecoded.is_of decoded hd).params]; simp [params, launch, KLaunch.line])
theorem init_p1 : ∀ j l, p1[j]? = some l →
    (launch G B D pin ppart pctr pout allocs).init d l = .num (ppart / 256 ^ j % 256) :=
  KLaunch.init_locs (q := params[1]) (k := 8)
    (by rw [(KDecoded.is_of decoded hd).params]; simp [params, launch, KLaunch.line])
theorem init_p2 : ∀ j l, p2[j]? = some l →
    (launch G B D pin ppart pctr pout allocs).init d l = .num (pctr / 256 ^ j % 256) :=
  KLaunch.init_locs (q := params[2]) (k := 8)
    (by rw [(KDecoded.is_of decoded hd).params]; simp [params, launch, KLaunch.line])
theorem init_p3 : ∀ j l, p3[j]? = some l →
    (launch G B D pin ppart pctr pout allocs).init d l = .num (pout / 256 ^ j % 256) :=
  KLaunch.init_locs (q := params[3]) (k := 8)
    (by rw [(KDecoded.is_of decoded hd).params]; simp [params, launch, KLaunch.line])

/-- The pointers are `.u64`s. -/
theorem ptr_lt (hℓ : (launch G B D pin ppart pctr pout allocs).Admits d) :
    pin < 2 ^ 64 ∧ ppart < 2 ^ 64 ∧ pctr < 2 ^ 64 ∧ pout < 2 ^ 64 := by
  have hP := (KDecoded.is_of decoded hd).params
  have h0 := hℓ.2.2.2.1 params[0] pin (by rw [hP]; simp [params, launch, KLaunch.line])
  have h1 := hℓ.2.2.2.1 params[1] ppart (by rw [hP]; simp [params, launch, KLaunch.line])
  have h2 := hℓ.2.2.2.1 params[2] pctr (by rw [hP]; simp [params, launch, KLaunch.line])
  have h3 := hℓ.2.2.2.1 params[3] pout (by rw [hP]; simp [params, launch, KLaunch.line])
  simp [params] at h0 h1 h2 h3; exact ⟨h0, h1, h2, h3⟩

/-- **Word `j < n` of `n` aligned words of an allocation has the allocation's bytes** at the kernel's 64-bit sum
`addr p j`, in every thread. -/
theorem bytes_w (hℓ : (launch G B D pin ppart pctr pout allocs).Admits d) {p n a o : Nat} {A : Alloc}
    (hA : allocs[a]? = some A) (hp : p = A.base + o) (ho : o + 4 * n ≤ A.size) (hal : p % 4 = 0) (hn : n < 2 ^ 32)
    {j : Nat} (hj : j < n) (c t : Nat) :
    ((launch G B D pin ppart pctr pout allocs).env d c t).bytes (.sp .global) 4 4 (addr p j) =
      some (word a (o + 4 * j)) := by
  have hb := hℓ.2.2.2.2.1 A (List.mem_of_getElem? hA)
  rw [K4.addr_eq (by omega) (by omega)]
  exact KLaunch.elem_bytes (p := p + 4 * j) (off := o + 4 * j) (k := 4) (KDecoded.is_of decoded hd) hℓ hA (by omega)
    (by omega) (by omega) (by decide) c t

/-- One aligned word of an allocation has its bytes at its 64-bit address, in every thread. -/
theorem bytes_1 (hℓ : (launch G B D pin ppart pctr pout allocs).Admits d) {p a o : Nat} {A : Alloc}
    (hA : allocs[a]? = some A) (hp : p = A.base + o) (ho : o + 4 ≤ A.size) (hal : p % 4 = 0) (c t : Nat) :
    ((launch G B D pin ppart pctr pout allocs).env d c t).bytes (.sp .global) 4 4 (p % 2 ^ 64) = some (word a o) := by
  have hb := hℓ.2.2.2.2.1 A (List.mem_of_getElem? hA)
  rw [Nat.mod_eq_of_lt (by omega)]
  exact KLaunch.elem_bytes (p := p) (off := o) (k := 4) (KDecoded.is_of decoded hd) hℓ hA hp ho hal (by decide) c t

/-- `progress` for a launch's thread (`line_th9`). -/
theorem progress_th (hG : G < 2 ^ 31) (hB : B ≤ 1024) (th : Th G B D pin ppart pctr pout allocs) (f : List Loc → Val)
    (v : Val) {s : TState Reg} {rs : List (StepOut Loc)}
    (hA : KAnn 33 (ann ((launch G B D pin ppart pctr pout allocs).env d th.1 th.2) th.1 th.2 G) s rs)
    (hx : ¬Exited ((launch G B D pin ppart pctr pout allocs).env d th.1 th.2) s)
    (h13 : s.pc = 10 → (((launch G B D pin ppart pctr pout allocs).env d th.1 th.2).bytes (.sp .global) 4 4
      (s.num ((launch G B D pin ppart pctr pout allocs).env d th.1 th.2) (.disp 11 64 0))).isSome)
    (h15 : s.pc = 12 → (((launch G B D pin ppart pctr pout allocs).env d th.1 th.2).bytes (.sp .global) 4 4
      (s.num ((launch G B D pin ppart pctr pout allocs).env d th.1 th.2) (.disp 13 64 0))).isSome)
    (h17 : s.pc = 14 → (((launch G B D pin ppart pctr pout allocs).env d th.1 th.2).bytes (.sp .global) 4 4
      (s.num ((launch G B D pin ppart pctr pout allocs).env d th.1 th.2) (.disp 7 64 0))).isSome)
    (h29 : s.pc = 26 → (((launch G B D pin ppart pctr pout allocs).env d th.1 th.2).bytes (.sp .global) 4 4
      (s.num ((launch G B D pin ppart pctr pout allocs).env d th.1 th.2) (.disp 22 64 0))).isSome)
    (h33 : s.pc = 30 → (((launch G B D pin ppart pctr pout allocs).env d th.1 th.2).bytes (.sp .global) 4 4
      (s.num ((launch G B D pin ppart pctr pout allocs).env d th.1 th.2) (.disp 8 64 0))).isSome) :
    ∃ r s', Valid ((launch G B D pin ppart pctr pout allocs).env d th.1 th.2) s r s' ∧ Picks f v r :=
  line_th9 (Q := fun env c t => ∀ s rs, KAnn 33 (ann env c t G) s rs → ¬Exited env s →
      (s.pc = 10 → (env.bytes (.sp .global) 4 4 (s.num env (.disp 11 64 0))).isSome) →
      (s.pc = 12 → (env.bytes (.sp .global) 4 4 (s.num env (.disp 13 64 0))).isSome) →
      (s.pc = 14 → (env.bytes (.sp .global) 4 4 (s.num env (.disp 7 64 0))).isSome) →
      (s.pc = 26 → (env.bytes (.sp .global) 4 4 (s.num env (.disp 22 64 0))).isSome) →
      (s.pc = 30 → (env.bytes (.sp .global) 4 4 (s.num env (.disp 8 64 0))).isSome) →
      ∃ r s', Valid env s r s' ∧ Picks f v r)
    (fun _ _ hk _ _ h9 => by
      rw [← h9]; exact fun s rs hA hx h13 h15 h17 h29 h33 => progress hk (KDecoded.is_of decoded hd) f v hA hx h13
        h15 h17 h29 h33) hG hB th s rs hA hx h13 h15 h17 h29 h33

end Params

section Exec

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {G B D pin ppart pctr pout : Nat} {allocs : List Alloc}
  (hG : G < 2 ^ 31) (hB : B ≤ 1024) {runs : Th G B D pin ppart pctr pout allocs → List (StepOut Loc)}
  (hrun : ∀ th, ∃ s, Run (((launch G B D pin ppart pctr pout allocs).prog d).env th)
    (((launch G B D pin ppart pctr pout allocs).prog d).env th).start (runs th) s)
include hd hG hB hrun

/-- Every thread's records are the kernel's (`ann_glob`). -/
theorem th_glob (th : Th G B D pin ppart pctr pout allocs) :
    ∀ r ∈ runs th, Glob ((launch G B D pin ppart pctr pout allocs).env d th.1 th.2) r :=
  let ⟨_, g⟩ := hrun th; ann_glob ((th_annot hd hG hB th).run g)

/-- No record starts a unit. -/
theorem th_units (t : Th G B D pin ppart pctr pout allocs) (i : Nat) (r : StepOut Loc) (hr : (runs t)[i]? = some r) :
    r.unit = [] :=
  (th_glob hd hG hB hrun t r (List.mem_of_getElem? hr)).unit

/-- **What each event of the runs is**, by its position: the one event of its record, a write's bytes a global
access's (`pos_glob`). -/
theorem glob_shape : EvShape (fun (t : Th G B D pin ppart pctr pout allocs) i k j x => k = 0 ∧ j = 0 ∧
    (runs t)[i]? = some ⟨[[x]], []⟩ ∧ ∀ fp a, x = .acc ⟨fp, a⟩ → a.writes = true →
      ∃ al m n, ((launch G B D pin ppart pctr pout allocs).env d t.1 t.2).bytes (.sp .global) al m n = some fp) runs where
  shape t i k j x h := pos_glob (th_glob hd hG hB hrun t) (ownAt_mem h)
  index h h' := h.2.1.trans h'.2.1.symm

variable {E : Type} {X : Exec (ids (Th G B D pin ppart pctr pout allocs) Nat Nat Loc) E}
  (hx : ((launch G B D pin ppart pctr pout allocs).prog d).Executes runs X)
include hx

omit hrun in
/-- **A parameter's load returns its argument** (`load_of_inits`), in an admitted execution of records issued past
failed lines too (`Prog.Later`): its bytes' only writes are their initial values (`Warp.param_reads`). -/
theorem param_read (hL : ∀ th, Prog.Later (((launch G B D pin ppart pctr pout allocs).prog d).env th)
      (((launch G B D pin ppart pctr pout allocs).prog d).env th).start (runs th))
    (hadm : X.Admitted) {r : E} {t : Th G B D pin ppart pctr pout allocs} {i : Nat}
    {fp : List Loc} {q : Val} {arg : Nat} (hr : X.ev r = .own t (t, i) 0 (.acc ⟨fp, .read .weak .ret q⟩))
    (hsp : ∀ l ∈ fp, d.V.spaceOf l = .param) (hlen : fp.length = 8)
    (hinit : ∀ j l, fp[j]? = some l → (launch G B D pin ppart pctr pout allocs).init d l = .num (arg / 256 ^ j % 256))
    (harg : arg < 2 ^ 64) : ∃ y, q = .num y ∧ y % 2 ^ 64 = arg := by
  have hD := KDecoded.is_of decoded hd
  have hsrc : ∀ w l, X.rf w l r → X.IsInit w := fun w l hrf => by
    refine Warp.param_reads (by simpa [hd, Except.toOption] using names) (by rw [hD.body]; decide) hL hx.upTo hadm ?_ hrf
    rw [hx.space]
    exact hsp l (by simpa [Exec.In, Exec.fp, Ev.fp, hr] using (hadm.wf.rf_wf w l r hrf).2.2.2)
  obtain ⟨y, hy1, hy2⟩ := load_of_inits hx.upTo hadm hr hinit hsrc
  refine ⟨y, hy1, ?_⟩
  rw [hlen, show (256 : Nat) ^ 8 = 2 ^ 64 by norm_num, Nat.mod_eq_of_lt harg] at hy2; exact hy2

omit hrun in
/-- A thread's record of one event is an event of the execution. -/
theorem rec_event {t : Th G B D pin ppart pctr pout allocs} {i : Nat} {x : Ev Loc}
    (h : (runs t)[i]? = some ⟨[[x]], []⟩) : ∃ e, X.ev e = .own t (t, i) 0 x := by
  obtain ⟨name, -, hcov, hn, -⟩ := hx
  have hown : ownAt runs t i 0 0 = some x := by simp [ownAt, h]
  obtain ⟨e, he⟩ := hcov (.own t i 0 0) (by simp [Prog.evAt, hown])
  exact ⟨e, Prog.ev_own hn he hown⟩

omit hrun in
/-- A parameter's load leaves its argument in its register (`param_read`). -/
theorem par_reg (hL : ∀ th, Prog.Later (((launch G B D pin ppart pctr pout allocs).prog d).env th)
      (((launch G B D pin ppart pctr pout allocs).prog d).env th).start (runs th))
    (hadm : X.Admitted) {t : Th G B D pin ppart pctr pout allocs} {i : Nat} {q : Var} (hq : q ∈ params) {w : Val}
    {n arg : Nat} (h : (runs t)[i]? = some (ldx ((List.range 8).map (.byte q.name none)) w))
    (hinit : ∀ j l, ((List.range 8).map (.byte q.name none))[j]? = some l →
      (launch G B D pin ppart pctr pout allocs).init d l = .num (arg / 256 ^ j % 256))
    (harg : arg < 2 ^ 64) (hw : Loaded 8 w n) : n = arg := by
  obtain ⟨r, hr⟩ := rec_event hd hG hB hx h
  obtain ⟨y, rfl, hy⟩ := param_read hd hG hB hx hL hadm hr
    (fun l hl => by
      obtain ⟨j, -, rfl⟩ := List.mem_map.1 hl
      exact Warp.param_space (by rw [(KDecoded.is_of decoded hd).params]; exact hq) j)
    (by simp) hinit harg
  simp only [Loaded] at hw; omega

omit hrun in
/-- **The parameters' loads leave the arguments** in their registers, in every thread that loads them, in an admitted
execution of records issued past failed lines too (`Prog.Later`). -/
theorem par_eq (hL : ∀ th, Prog.Later (((launch G B D pin ppart pctr pout allocs).prog d).env th)
      (((launch G B D pin ppart pctr pout allocs).prog d).env th).start (runs th))
    (hadm : X.Admitted) (hpp : pin < 2 ^ 64 ∧ ppart < 2 ^ 64 ∧ pctr < 2 ^ 64 ∧ pout < 2 ^ 64)
    {t : Th G B D pin ppart pctr pout allocs} {w0 w1 w2 w3 : Val} {n0 n1 n2 n3 : Nat}
    (hpre : pre w0 w1 w2 w3 <+: runs t) (hP : Par w0 w1 w2 w3 n0 n1 n2 n3) :
    n0 = pin ∧ n1 = ppart ∧ n2 = pctr ∧ n3 = pout := by
  obtain ⟨tl, htl⟩ := hpre
  obtain ⟨hl0, hl1, hl2, hl3⟩ := hP
  have hg : ∀ i, i < 7 → (runs t)[i]? = (pre w0 w1 w2 w3)[i]? := fun i hi => by
    rw [← htl, List.getElem?_append_left (by simp [pre]; omega)]
  exact ⟨par_reg hd hG hB hx hL hadm (i := 3) (q := params[0]) (by simp [params]) (hg 3 (by omega)) (init_p0 hd) hpp.1 hl0,
    par_reg hd hG hB hx hL hadm (i := 4) (q := params[1]) (by simp [params]) (hg 4 (by omega)) (init_p1 hd) hpp.2.1 hl1,
    par_reg hd hG hB hx hL hadm (i := 5) (q := params[2]) (by simp [params]) (hg 5 (by omega)) (init_p2 hd) hpp.2.2.1 hl2,
    par_reg hd hG hB hx hL hadm (i := 6) (q := params[3]) (by simp [params]) (hg 6 (by omega)) (init_p3 hd) hpp.2.2.2 hl3⟩

end Exec

section Defined

variable {d : KDecoded} (hd : decodeKernelText text = .ok d) {G B D pin ppart pctr pout : Nat} {allocs : List Alloc}
  (hG : G < 2 ^ 31) (hB : B ≤ 1024) (hℓ : (launch G B D pin ppart pctr pout allocs).Admits d)
include hd hG hB hℓ

set_option maxHeartbeats 1000000 in
/-- **Progress where the parameters' loads left the arguments**: at a launch's thread's annotated state not exited,
whose records' parameter loads left `pin`, `ppart`, `pctr` and `pout` in their registers, a step picking `f`'s and `v` is
valid; the five global accesses' indices are the CTA's and the loop's, below `G`. -/
theorem progress_par (h0 : Words allocs pin G) (h1 : Words allocs ppart G) (h2 : Words allocs pctr 1)
    (h3 : Words allocs pout 1) (th : Th G B D pin ppart pctr pout allocs) (f : List Loc → Val) (v : Val)
    {s : TState Reg} {rs : List (StepOut Loc)}
    (hAs : KAnn 33 (ann ((launch G B D pin ppart pctr pout allocs).env d th.1 th.2) th.1 th.2 G) s rs)
    (hxs : ¬Exited ((launch G B D pin ppart pctr pout allocs).env d th.1 th.2) s)
    (hpar : ∀ {w0 w1 w2 w3 : Val} {n0 n1 n2 n3 : Nat}, pre w0 w1 w2 w3 <+: rs → Par w0 w1 w2 w3 n0 n1 n2 n3 →
      n0 = pin ∧ n1 = ppart ∧ n2 = pctr ∧ n3 = pout) :
    ∃ r s', Valid ((launch G B D pin ppart pctr pout allocs).env d th.1 th.2) s r s' ∧ Picks f v r := by
  have hG32 : G < 2 ^ 32 := by omega
  have hc : th.1.val < G := by have := th.1.isLt; simpa [KLaunch.nctas, KLaunch.line] using this
  obtain ⟨-, -, hA'⟩ := id hAs
  refine progress_th hd hG hB th f v hAs hxs (fun hpc => ?_) (fun hpc => ?_) (fun hpc => ?_) (fun hpc => ?_)
    (fun hpc => ?_) <;> rw [hpc] at hA' <;> simp only [ann] at hA'
  · obtain ⟨-, -, -, w0, w1, w2, w3, n0, n1, n2, n3, hP, -, h11, hrs⟩ := hA'
    obtain ⟨rfl, -, -, -⟩ := hpar (by rw [hrs]; exact List.prefix_append _ _) hP
    obtain ⟨a, o, A, hA, hp, ho, hal⟩ := h0
    rw [num_disp h11, addr_mod, bytes_w hd hℓ hA hp ho hal hG32 hc]; rfl
  · obtain ⟨-, -, w0, w1, w2, w3, n0, n1, n2, n3, ls, x, m, hP, -, -, -, -, h13r, hrs⟩ := hA'
    obtain ⟨-, rfl, -, -⟩ := hpar (by rw [hrs]; exact List.prefix_append _ _) hP
    obtain ⟨a, o, A, hA, hp, ho, hal⟩ := h1
    rw [num_disp h13r, addr_mod, bytes_w hd hℓ hA hp ho hal hG32 hc]; rfl
  · obtain ⟨-, -, w0, w1, w2, w3, n0, n1, n2, n3, ls, x, m, ls', hP, ⟨-, -, h7, -⟩, -, -, -, hrs⟩ := hA'
    obtain ⟨-, -, rfl, -⟩ := hpar (by rw [hrs]; exact List.prefix_append _ _) hP
    obtain ⟨a, o, A, hA, hp, ho, hal⟩ := h2
    rw [num_disp h7, bytes_1 hd hℓ hA hp (by omega) hal]; rfl
  · obtain ⟨-, -, w0, w1, w2, w3, n0, n1, n2, n3, ls, x, m, ls', la, u, k, f, xs, hP, -, -, -, -, -, -, hlen, -, -,
      hge, h22, hrs⟩ := hA'
    obtain ⟨-, rfl, -, -⟩ := hpar (by rw [hrs]; simp only [mid, List.append_assoc]; exact List.prefix_append _ _) hP
    obtain ⟨a, o, A, hA, hp, ho, hal⟩ := h1
    rw [num_disp h22, addr_mod, bytes_w hd hℓ hA hp ho hal hG32 (loop_lt hG32 hlen hge)]; rfl
  · obtain ⟨-, w0, w1, w2, w3, n0, n1, n2, n3, ls, x, m, ls', la, u, k, f, xs, hP, ⟨-, -, -, h8⟩, -, -, -, -, -, -, -,
      -, hrs⟩ := hA'
    obtain ⟨-, -, -, rfl⟩ := hpar (by rw [hrs]; simp only [mid, List.append_assoc]; exact List.prefix_append _ _) hP
    obtain ⟨a, o, A, hA, hp, ho, hal⟩ := h3
    rw [num_disp h8, bytes_1 hd hℓ hA hp (by omega) hal]; rfl

/-- **The last arriver is defined**, for every 1-D launch the contract admits whose first two arguments point to `G`
aligned words of an allocation each and whose last two to one: no admitted execution of runs of its threads stopped
anywhere, with records issued past failed lines, leaves a thread where no step is valid. The five global accesses are
the steps that could fail; their pointers are the arguments (`par_eq`: no step writes a parameter), their indices the
CTA's and the loop's, below `G` (`progress_par`). -/
theorem defined (h0 : Words allocs pin G) (h1 : Words allocs ppart G) (h2 : Words allocs pctr 1)
    (h3 : Words allocs pout 1) : ¬((launch G B D pin ppart pctr pout allocs).prog d).Undefined := by
  rintro ⟨runs, hstuck, issued, hb, -, -, E, X, hx, hadm⟩
  have hpi : ∀ th, runs th <+: issued th := fun th => let ⟨_, tl, _, he, _⟩ := hb th; ⟨tl, he.symm⟩
  refine Prog.not_stuck (P := (launch G B D pin ppart pctr pout allocs).prog d) (fun th => th_annot hd hG hB th)
    (fun th s hAs hxs => ?_) hstuck
  obtain ⟨r, s', hv, -⟩ := progress_par hd hG hB hℓ h0 h1 h2 h3 th (fun _ => .num 0) (.num 0) hAs hxs
    fun hpre hP => par_eq hd hG hB hx (fun th => let ⟨_, _, h, he, ht⟩ := hb th; Prog.issued_later h he ht) hadm
      (ptr_lt hd hℓ) (hpre.trans (hpi th)) hP
  exact ⟨r, s', hv⟩

end Defined

end Lachesis.LastArriver
