import Proofs.Kit.Annot
import Proofs.Kit.Solo
import Proofs.Kit.Real
import Mathlib.Tactic.IntervalCases
import Mathlib.Data.Fintype.BigOperators

/-!
# Proving a kernel: the page to read first

A kernel's claim has two parts, both for every launch that its contract admits: it is **safe** (no thread comes to a line without a step, every execution is free of races and faults, none stops for good) and **some run comes to its end**. What it computes, and how near that is to the exact numbers, are theorems after it. The way below is that of two finished proofs, which are the examples: vLLM's routing kernel (**R**, `Kernels/Llama4Routing`; 1,872 lines, atomics and a block's barrier, what comes next hangs on what is loaded) and DeepGEMM's FP8 product (**P**, `Kernels/MoeGemm`; 1,465 lines, pairs of blocks, asynchronous copies and products, a ring of barriers). Neither says of a line of the text what must hold there. They say **what each thread does**, show once that the text does it, and then forget the text.

**1. The text** (`Tools/Decode/Command`; R, P `Text.lean`, `Code.lean`). `decode_kernel text` proves by Lean's kernel what the text decodes to: `text.decoded`, and `text.line`, whose `line 1234 = …` is `rfl`. The rest that you need of the decoded kernel is `rfl` or `by decide +kernel`; put it into one structure (`Decoded`).

**2. What a thread finds** (`Launch`, `Input`, `Field`; R, P `Host.lean`). From the contract: its first registers, its parameters, which byte each address names. Prove it all here, about a `Setup` (contract, launch, decoded text); nothing later opens the launch.

**3. The plan** (`Flow/Plan`; R `Plan.lean`, `Tree.lean`; P `Acts.lean`, `Trace.lean`, `Sim.lean`). Write down, before any proof, what each thread does in order: the loads, stores, copies, arrivals, waits and meetings, each with its place and with the number of the warp's meetings before it. A list if all of it is known beforehand (P), a tree if the next action hangs on an answer (R). `Plan` makes either a small machine: which record takes it where, and which record shows that the thread was told something wrong (`stops`), which is no fault of this thread (R `treePlan`, P `script`). A number that the host gave is told too: let a wrong one stop the plan (P `Heard`), or assume it right of each step by `Sim`'s `Ok` and show it later (R, `Warp.ParamOk`). The plan is what the proof is really about: most of the thinking is here, and every later file cites it and not the text.

**4. The walk** (`Flow/Rules`, `Flow/Arith`; R `Sym.lean`, `Walk*.lean`; P `Rules.lean`, `Meets*.lean`, `Walk*.lean`, `Follow*.lean`). `Go … pc m b q`: from line `pc` with the numbers `b` in the registers the thread does what the plan says from `q`. The Kit has the rules for arithmetic and branches, plain or under a guard `@p`; for a line that makes a record write a rule of your own by `Go.step` (P's `Go.act`, from which its others follow, is the one to copy), and by `Go.silent` for the rare silent line that is missing (P's `Go.policy`, `Go.mapa`). The walk is then one `refine` a line. Where it is long do not write it: a script reads the lines (`lines.txt`: `repr (line i)`, the heads of the names cut) and writes the walk with every register's number (P's `Walk0a` to `WalkS`; `scripts/`). Stretches that differ in their registers alone are one lemma over the registers (R's `Walk7`). Short stretches go by a tactic (R's `go`, `Walk0.lean`). By hand are the loops, one induction each. The end is `follows`: whatever its reads return, every thread does what its plan says, within a bound.

**5. What threads are told** (`Warp`; R `Meet.lean`, P `Truth.lean`). `Sim.follow` reads a run up to the first wrong thing told. Show that there is none, by one induction on the number of the meeting: a lane's offer is what its plan says, so what the others hear is right (`Warp.instance_full`, `Warp.lane_joined`: a returned wait of a meeting has heard all 32). Show it once for whole runs, stopped runs and runs before a failure, all three of which are needed: for any admitted execution of what the threads issued (`Prog.ExecutesUpTo`) that has with each event what came before it in its thread (R's `Ctx`, P's `View`). The premise `Warp.Apart` is free unless blocks are paired; P proves it in `Foot.lean`, `Keep.lean`.

**6. Who uses which place when** (`ByLocation`, `Warp/Protect`, `Allocator`; R `Who.lean`, `Use.lean`, `Order.lean`, `Safe.lean`; P `Ring/`, `Bars.lean`, `Law*.lean`, `Paths.lean`, then a file for each kind of place, `Right.lean`). For each place list its uses in order and name what puts each after the one before: a barrier's phase, a meeting, a completed copy. That a returned wait has heard its phase's arrivals is one theorem about the barriers (P's `Ring/`, for mbarriers, is general: its sibling imports it; for a block's `bar.sync` alone take `Exec.BarWord` of `Round`, as R's `Bar.lean` does). A place without races, read only where written and alive while used is `Exec.Protected`.

**7. Nothing waits for ever, and a run ends** (`Warp/Answer`, `Warp/Idle`, `Ordinary`, `Proofs/Exist`; R `Stall.lean`; P `Stall.lean`, `Least.lean`, `Answers.lean`, `NoHang.lean`). In a stopped execution take the wait that is least in the plan's order; all it waits for has come, so it goes. `Prog.safe_of` joins steps 4 to 7 into `Safe`; `Exist.realizable_of_safe` then gives the run, with a fact about the text's instructions from `Exist.fit_of_decoded` or `Exist.fit_of_tiled` (R `Claim.lean`, P `Exists.lean`).

**8. What it computes** (`Value`; R `Results.lean`, `Compute.lean`; P `Results.lean`, `Sources.lean`, `Summing.lean`, `Output.lean`, `Bound.lean`). Follow the bytes backwards: which write each read takes its number from (step 6 has it), then the numbers by induction over the loops. `Value/Dot` and `Value/Round` have the errors of sums, products and roundings. State it only after a call reckoned by hand agrees with it.

**What it costs.** P's safety took about five hours: the text 1.1, what threads are told 1.2, the places 0.9, no waiting for ever 0.4, the library 0.45, Lean 1; its results and bound 1.4 more. Its sibling, another size of the same source (`Kernels/MoeGemmSecond`), took 22 minutes, by moving the files.

**What we would do from the start.** Keep the text's line numbers in one table beside the walks, not in the plan. Name a step by its loop counters, not by one number with `/` and `%` in it, and keep every statement linear, so that `omega` closes it. Take the sizes as variables with what is used of them. Make the definitions of the call's numbers `irreducible` in the walks. Give each action's record in one inductive type (`Did`), and unfold the model's step only in the rule that makes it.

**The folders.** `Flow` a thread and its text; `Warp` the meetings of a warp; `Allocator`, `Matrix`, `Barriers`, `Protocol` Tensor Memory and waits; `Value` numbers; `Realizable`, `Proofs/Exist` that a run exists; the files beside this one, facts about one execution (`Facts`, `Sync`, `Phase`, `Round`, `ByLocation`).

## The older way: an invariant for each line

For a small kernel on a one-dimensional launch, one invariant a line is shorter, and the rest of this file serves it. The decode is checked by `checkText` (`KDecoded.Is`); `KAnn` gives each line its invariant, checked by `kstep` (`Step`, `Annot`), and `kprog` its progress; `KLaunch.line`, `KThreads` carry both to every thread; `Solo` and `Real.solo_admitted` do the memory and the execution where one thread makes every access. For threads that wait in rounds: `Phased`, `Finish`.
-/

namespace Lachesis

open Lachesis.Front Lachesis.Exec

set_option linter.unusedSectionVars false

/-! ## The decode -/

namespace Front

/-- **What a kernel proof reads of its decode**: its body, its special registers, its parameters, its declared
variables (other than `.shared` ones, exactly the parameters, each a `.param` variable at its `Var.base`: no
`.global` variable, so a `.global` address names nothing, a parameter's address in the `.param` window included
(D-PWIN), and a generic one a shared variable's byte or nothing, `Is.locateIn_eq`) and each parameter's bytes (`Var.locs`), named by one access of its size aligned to its
size (not covered: a parameter whose alignment is not a multiple of its size, such as `.param .align 64 .b8 tmap[128]`),
and its pairing: no statement pairs CTAs (`KDecoded.peers`), its `tcgen05` unpaired (`KDecoded.paired`).
A decidable conjunction: one `native_decide` of `checkText` decides it from the text, and its parts are read off it
(`Is.body`, …). -/
def KDecoded.Is (d : KDecoded) (c : List (Guard Reg × Instr Reg)) (sr : List PTX.SReg) (ps : List Var) : Prop :=
  d.body = c ∧ d.sregs = sr ∧ d.params = ps ∧ d.V.vars.filter (·.space != .shared) = ps ∧
    (∀ q ∈ ps, d.bytes q.size q.size q.base = some (q.locs q.size)) ∧ d.peers = false ∧ d.paired = false

instance (d : KDecoded) (c : List (Guard Reg × Instr Reg)) (sr : List PTX.SReg) (ps : List Var) :
    Decidable (d.Is c sr ps) := by
  unfold KDecoded.Is; infer_instance

theorem KDecoded.Is.body {d : KDecoded} {c sr ps} (h : d.Is c sr ps) : d.body = c := h.1
theorem KDecoded.Is.sregs {d : KDecoded} {c sr ps} (h : d.Is c sr ps) : d.sregs = sr := h.2.1
theorem KDecoded.Is.params {d : KDecoded} {c sr ps} (h : d.Is c sr ps) : d.params = ps := h.2.2.1
theorem KDecoded.Is.vars {d : KDecoded} {c sr ps} (h : d.Is c sr ps) : d.V.vars.filter (·.space != .shared) = ps :=
  h.2.2.2.1
theorem KDecoded.Is.bytes {d : KDecoded} {c sr ps} (h : d.Is c sr ps) :
    ∀ q ∈ ps, d.bytes q.size q.size q.base = some (q.locs q.size) := h.2.2.2.2.1
theorem KDecoded.Is.peers {d : KDecoded} {c sr ps} (h : d.Is c sr ps) : d.peers = false := h.2.2.2.2.2.1
theorem KDecoded.Is.paired {d : KDecoded} {c sr ps} (h : d.Is c sr ps) : d.paired = false := h.2.2.2.2.2.2

/-- A kernel text's decode checked: it decodes, to these (`KDecoded.Is`). -/
def checkText (text : String) (body : List (Guard Reg × Instr Reg)) (sregs : List PTX.SReg)
    (params : List Var) : Bool :=
  match decodeKernelText text with
  | .ok d => decide (d.Is body sregs params)
  | .error _ => false

theorem KDecoded.is_of {text : String} {body : List (Guard Reg × Instr Reg)} {sregs : List PTX.SReg}
    {params : List Var} (h : checkText text body sregs params = true) {d : KDecoded}
    (hd : decodeKernelText text = .ok d) : d.Is body sregs params := by
  simpa only [checkText, hd, decide_eq_true_eq] using h

theorem KDecoded.dirs_of {text : String} {dirs : List PTX.EntryDir} {d : KDecoded}
    (h : (decodeKernelText text).toOption.map (·.dirs) = some dirs)
    (hd : decodeKernelText text = .ok d) : d.dirs = dirs := by
  rw [hd] at h
  exact Option.some.inj h

theorem KDecoded.unfused_of {text : String} {d : KDecoded}
    (h : (decodeKernelText text).toOption.map (·.warned.unfused) = some 0)
    (hd : decodeKernelText text = .ok d) : d.warned.unfused = 0 := by
  rw [hd] at h
  exact Option.some.inj h

/-- A declared variable of a kernel's decode not `.shared` is a parameter. -/
theorem KDecoded.Is.param_of {d : KDecoded} {c sr ps} (h : d.Is c sr ps) {v : Var} (hv : v ∈ d.V.vars)
    (hs : v.space ≠ .shared) : v ∈ ps ∧ v.space = .param := by
  have hm : v ∈ ps := h.vars ▸ List.mem_filter.2 ⟨hv, by simpa using hs⟩
  have hp : v ∈ d.params := h.params ▸ hm
  exact ⟨hm, by simpa using (List.mem_filter.1 hp).2⟩

/-- A byte `Vars.locate` names in space `sp` lies in a variable of `V.vars`, shared exactly where `sp` is, whose base is
below the address, at an offset aligned to `al`. -/
theorem Vars.locate_some {V : Vars} {c t : Nat} {sp : Space} {al n : Nat} {l : Loc} (h : V.locate c t sp al n = some l) :
    ∃ v ∈ V.vars, (v.space = .shared ↔ sp = .shared) ∧ v.base ≤ n ∧ (n - v.base) % al = 0 := by
  unfold Vars.locate at h
  obtain ⟨v, hv, hf⟩ := List.exists_of_findSome?_eq_some h
  obtain ⟨hmem, hsp⟩ := List.mem_filter.1 hv
  refine ⟨v, hmem, by cases sp <;> cases hvs : v.space <;> simp_all, ?_⟩
  split_ifs at hf with hc <;> simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc <;>
    exact ⟨hc.1.1.1, hc.2⟩

/-- A `.shared` lookup depends only on the CTA, not on the thread index. -/
theorem Vars.locate_shared_tid (V : Vars) (cta t t' al n : Nat) :
    V.locate cta t .shared al n = V.locate cta t' .shared al n := by
  unfold Vars.locate
  rw [findSome?_filter, findSome?_filter]
  congr 1; funext v
  cases hv : v.space <;> simp_all

/-- A kernel's decode declares no variable outside `.param` and `.shared`. -/
theorem KDecoded.Is.locate_none {d : KDecoded} {c sr ps} (h : d.Is c sr ps) {sp : Space} (hp : sp ≠ .param)
    (hs : sp ≠ .shared) (cta tid al m : Nat) : d.V.locate cta tid sp al m = none := by
  cases hl : d.V.locate cta tid sp al m with
  | none => rfl
  | some l =>
    obtain ⟨v, hv, hsh, -⟩ := Vars.locate_some hl
    obtain ⟨-, hvp⟩ := h.param_of hv (fun h' => hs (hsh.1 h'))
    unfold Vars.locate at hl
    obtain ⟨v', hv', -⟩ := List.exists_of_findSome?_eq_some hl
    obtain ⟨hmem, hsp⟩ := List.mem_filter.1 hv'
    obtain ⟨-, hvp'⟩ := h.param_of hmem (by cases sp <;> cases hvs : v'.space <;> simp_all)
    cases sp <;> simp_all

/-- **What a `.global` or generic address names in a kernel's decode**, at any dynamic shared size `dyn`
(`KDecoded.vars`): a generic address in the CTA's shared window from `sharedGeneric` a shared variable's byte
(S:5652–5661), any other nothing (the decode declares no `.global` variable, and no such address names a parameter's
byte, D-PWIN), in clusters of one CTA. -/
theorem KDecoded.Is.locateIn_eq {d : KDecoded} {c sr ps} (h : d.Is c sr ps) {w : Win}
    (hw : w = .generic ∨ w = .sp .global) {dyn : Nat} {K : Clusters} (single : K.shape = (1, 1, 1))
    (cta tid al n : Nat) :
    (d.vars dyn).locateIn K cta tid w al n =
      if w = .generic ∧ sharedGeneric ≤ n ∧ n - sharedGeneric < PTX.ctaSharedWindow then
        (d.vars dyn).locate cta tid .shared al (n - sharedGeneric)
      else none := by
  obtain ⟨g, s⟩ := K
  obtain rfl : s = (1, 1, 1) := single
  rcases hw with rfl | rfl
  · simp only [Vars.locateIn_generic, d.vars_locate dyn (sp := .local) (by decide), d.vars_locate dyn (sp := .global) (by decide),
      h.locate_none (sp := .local) (by decide) (by decide), h.locate_none (sp := .global) (by decide) (by decide),
      true_and, Nat.one_mul, PTX.vol, Nat.mul_one]
    split_ifs with h1
    · rw [Nat.div_eq_of_lt h1.2, Nat.mod_eq_of_lt h1.2, Clusters.cta_one]
    · rfl
    · rfl
  · simp only [Vars.locateIn, d.vars_locate dyn (sp := .global) (by decide),
      h.locate_none (sp := .global) (by decide) (by decide), reduceCtorEq, false_and, if_false]

/-- **A `.global` address names nothing in a kernel's decode**, at any dynamic shared size (no `.global` variable;
D-PWIN). -/
theorem KDecoded.Is.locateIn_global {d : KDecoded} {c sr ps} (h : d.Is c sr ps) {dyn : Nat} {K : Clusters}
    (cta tid al n : Nat) : (d.vars dyn).locateIn K cta tid (.sp .global) al n = none := by
  simp only [Vars.locateIn, d.vars_locate dyn (sp := .global) (by decide),
    h.locate_none (sp := .global) (by decide) (by decide)]

/-- **A parameter's bytes start as its argument's**, least significant first. -/
theorem KLaunch.init_locs {ℓ : KLaunch} {d : KDecoded} {q : Var} {a : Nat}
    (h : (d.params.zip ℓ.args).find? (·.1.name == q.name) = some (q, a)) {k : Nat} :
    ∀ j l, (q.locs k)[j]? = some l → ℓ.init d l = .num (a / 256 ^ j % 256) := by
  intro j l hj
  obtain ⟨-, rfl⟩ := Var.locs_get.1 hj
  simp [KLaunch.init, Loc.init, h, bits, pow_mul]

/-- A thread environment of a decode `Is` checked: the decoded body. -/
theorem KEnv.code_is {env : Env Reg Loc} {d : KDecoded} {vals : PTX.SReg → Nat} (hk : KEnv env d vals)
    {c sr ps} (h : d.Is c sr ps) : env.code = c :=
  hk.code.trans h.body

/-- A thread environment of a decode `Is` checked: the initial values of its special registers. -/
theorem KEnv.initial_is {env : Env Reg Loc} {d : KDecoded} {vals : PTX.SReg → Nat} (hk : KEnv env d vals)
    {c sr ps} (h : d.Is c sr ps) (r : Reg) : env.initial r = sr[r]?.map vals := by
  rw [hk.initial, h.sregs]

/-- A thread environment of a decode `Is` checked: a parameter's bytes. -/
theorem KEnv.bytes_is {env : Env Reg Loc} {d : KDecoded} {vals : PTX.SReg → Nat} (hk : KEnv env d vals)
    {c sr ps} (h : d.Is c sr ps) {q : Var} (hq : q ∈ ps) :
    env.bytes (.sp .param) q.size q.size q.base = some (q.locs q.size) :=
  hk.bytes _ _ _ _ (h.bytes q hq)

theorem mapM_mem {α β : Type} {f : α → Option β} :
    ∀ {l : List α} {ys : List β}, l.mapM f = some ys → ∀ y ∈ ys, ∃ x ∈ l, f x = some y
  | [], ys, hl => by simp at hl; subst hl; simp
  | x :: l, ys, hl => by
    rw [List.mapM_cons] at hl
    cases hfx : f x with
    | none => simp [hfx] at hl
    | some y =>
      cases hfl : l.mapM f with
      | none => simp [hfx, hfl] at hl
      | some ys' =>
        simp only [hfx, hfl, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at hl
        subst hl
        intro z hz
        rcases List.mem_cons.1 hz with rfl | hz
        · exact ⟨x, by simp, hfx⟩
        · obtain ⟨x', hx', h'⟩ := mapM_mem hfl z hz; exact ⟨x', by simp [hx'], h'⟩

/-- **A `mapM`'s result, index by index.** -/
theorem mapM_getElem? {α β : Type} {f : α → Option β} :
    ∀ {xs : List α} {ys : List β}, xs.mapM f = some ys → ys.length = xs.length ∧ ∀ i : Nat, (xs[i]?).bind f = ys[i]?
  | [], ys, h => by simp at h; subst h; exact ⟨rfl, fun _ => rfl⟩
  | x :: xs, ys, h => by
    rw [List.mapM_cons] at h
    cases hfx : f x with
    | none => rw [hfx] at h; simp at h
    | some y0 =>
      cases htl : xs.mapM f with
      | none => rw [hfx, htl] at h; simp at h
      | some ytl =>
        simp only [hfx, htl, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.some.injEq] at h
        subst h
        obtain ⟨hlen, hget⟩ := mapM_getElem? htl
        refine ⟨by simp [hlen], fun i => ?_⟩
        rcases i with _ | i
        · simpa using hfx
        · simpa using hget i

private theorem map_place {R L : Type} {env : Env R L} {sz : Span R} {k : Nat} {lm : Option (List L)}
    (h : (if !(sz matches .bytes _) && (env.tmap k).isNone then some <$> env.bytes (.sp .global) 128 128 k else pure none) = some lm) :
    (∀ l, lm = some l → env.bytes (.sp .global) 128 128 k = some l ∧ (∀ k, sz ≠ .bytes k) ∧ env.tmap k = none) ∧
      (lm = none → (∀ k, sz ≠ .bytes k) → env.tmap k ≠ none) := by
  generalize env.bytes (.sp .global) 128 128 k = b at h ⊢
  cases sz <;> cases lm <;> by_cases hm : env.tmap k = none <;> cases b <;> simp_all

private theorem bulk_out {R L : Type} {copy : Option (List (List (Access L Nat .unit)))} {alt : List (List (Access L Nat .unit))}
    {o : AsyncOp} {s' z : TState R} {r : StepOut L}
    (h : (let us := copy.getD alt
      let r : StepOut L := ⟨[us.map fun _ => .issue o], us⟩
      (pure (if copy.isSome then r else r.fail, s') : Option (StepOut L × TState R))) = some (r, z)) :
    (∃ us, copy = some us ∧ r.unit = us ∧ r.own = [r.unit.map fun _ => .issue o] ∧ z = s') ∨ copy = none ∧ r.unit = alt := by
  cases copy with
  | none => cases h; exact .inr ⟨rfl, rfl⟩
  | some us => cases h; exact .inl ⟨us, rfl, rfl, rfl, rfl⟩

/-- **A bulk copy's units**, `lm` being its map's bytes in memory, if it lies there, and `v` what they are told to hold:
one for each destination, or, where the copy cannot be made, the map's read alone. -/
theorem bulk_units {R L : Type} [DecidableEq R] {env : Env R L} {s z : TState R} {dw sw : Win} {dst src : Src R} {sz : Span R}
    {mb cm : Option (Src R)} {g : Bool} {told : Told} {pick : Pick} {r : StepOut L}
    (h : Instr.step env s told pick (.cpBulk dw sw dst src sz mb cm g) = some (r, z)) :
    ∃ (d a : Nat) (b cm' : Option Nat) (lm : Option (List L)), s.val env dst = some d ∧ s.val env src = some a ∧ mb.mapM (s.val env) = some b ∧
      cm.mapM (s.val env) = some cm' ∧
      (∀ l, lm = some l → env.bytes (.sp .global) 128 128 (if sw = .sp .global then a else d) = some l ∧
        (∀ k, sz ≠ .bytes k) ∧ env.tmap (if sw = .sp .global then a else d) = none) ∧
      (lm = none → (∀ k, sz ≠ .bytes k) → env.tmap (if sw = .sp .global then a else d) ≠ none) ∧ r.unit.length = (env.dests dw cm').length ∧ env.dests dw cm' ≠ [] ∧
      let rm : List (Access L Nat .unit) := lm.toList.map fun l => ⟨l, .read .weak (.feed (.map (if sw = .sp .global then a else d))) (told.unit 0 0)⟩
      ((∃ l, lm = some l ∧ r.unit = (env.dests dw cm').map fun _ => rm) ∨
      ∃ (ps : List (Option Nat × Nat)) (ls : List L), 
        env.copies s dw sw d a (if lm.isSome then (match told.unit 0 0 with | .num n => env.mapOf n | _ => none)
          else env.tmap (if sw = .sp .global then a else d)) sz = some ps ∧
        ((ps.partition (·.1.isSome)).1.filterMap (·.1)).mapM (env.locate sw 1) = some ls ∧
        ((env.dests dw cm').zipIdx.mapM fun ((w, ad), u) => do
          let ld ← (ps.partition (·.1.isSome)).1.mapM fun p => do env.locate w 1 (← ad p.2)
          let lf ← (ps.partition (·.1.isSome)).2.mapM fun p => do env.locate w 1 (← ad p.2)
          let sg ← b.mapM fun m => do
            let a ← ad m
            let a ← if g then env.mapa a (route g (← env.rank a) (← env.rank m)) else pure a
            pure (Access.signal (← env.mbar w a) (.mb 0 (-ps.length)) (told.unit u 2))
          pure (rm ++ [⟨ls, .read .weak (.feed .src) (told.unit u 1)⟩, ⟨ld, .copy rm.length⟩] ++ sg.toList ++
            (if lf.isEmpty then [] else [⟨lf, .write .weak 0⟩]))) = some r.unit ∧
        r.own = [r.unit.map fun _ => .issue (if mb.isSome then .bulkMb else .bulkGroup)]) := by
  obtain ⟨d, hd, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨a, ha, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨b, hb, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨lm, hlm, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨cm', hcm, h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_, hg, h⟩ := Option.bind_eq_some_iff.mp h
  simp only [Option.guard_eq_some'] at hg
  obtain ⟨hg, hne⟩ := hg
  refine ⟨d, a, b, cm', lm, hd, ha, hb, hcm, (map_place hlm).1, (map_place hlm).2, ?_⟩
  dsimp only
  rcases bulk_out h with ⟨us, hc, hr, own, -⟩ | ⟨hc, hr⟩
  · have own : r.own = [r.unit.map fun _ => .issue (if mb.isSome then .bulkMb else .bulkGroup)] := by
      rw [own]; congr 3; cases mb <;> [cases hb; (obtain ⟨_, -, rfl⟩ := Option.map_eq_some_iff.1 hb)] <;> rfl
    clear h hg
    obtain ⟨ps, hps, hc⟩ := Option.bind_eq_some_iff.mp hc
    obtain ⟨ls, hls, hc⟩ := Option.bind_eq_some_iff.mp hc
    exact ⟨by simpa [hr] using (mapM_getElem? hc).1, hne, .inr ⟨ps, ls, hps, hls, hr ▸ hc, own⟩⟩
  · simp only [hc, Option.isSome_none, Bool.false_eq_true, false_or] at hg
    obtain ⟨l, rfl⟩ := Option.isSome_iff_exists.1 hg
    exact ⟨by simp [hr], hne, .inl ⟨l, rfl, hr⟩⟩

/-- **What unit `i` of a bulk copy does** (`bulk_units`): it reads the map alone, or, for the `i`-th destination, it reads
the map if it lies in memory, reads the source (`ls`), writes the copy (`ld`), signals the mbarrier (`lb`) and writes the
zeros (`lf`), each byte at its place. -/
theorem bulk_unit {R L : Type} [DecidableEq R] {env : Env R L} {s z : TState R} {dw sw : Win} {dst src : Src R} {sz : Span R}
    {mb cm : Option (Src R)} {g : Bool} {told : Told} {pick : Pick} {r : StepOut L}
    (h : Instr.step env s told pick (.cpBulk dw sw dst src sz mb cm g) = some (r, z)) {i : Nat} {u : List (Access L Nat .unit)} (hu : r.unit[i]? = some u) :
    ∃ (d a : Nat) (b cm' : Option Nat) (lm : Option (List L)), s.val env dst = some d ∧ s.val env src = some a ∧ mb.mapM (s.val env) = some b ∧
      cm.mapM (s.val env) = some cm' ∧
      (∀ l, lm = some l → env.bytes (.sp .global) 128 128 (if sw = .sp .global then a else d) = some l ∧
        (∀ k, sz ≠ .bytes k) ∧ env.tmap (if sw = .sp .global then a else d) = none) ∧
      (lm = none → (∀ k, sz ≠ .bytes k) → env.tmap (if sw = .sp .global then a else d) ≠ none) ∧
      let rm : List (Access L Nat .unit) := lm.toList.map fun l => ⟨l, .read .weak (.feed (.map (if sw = .sp .global then a else d))) (told.unit 0 0)⟩
      ((∃ l, lm = some l ∧ u = rm) ∨
      ∃ (w : Win) (ad : Nat → Option Nat) (lb : Option (List L)) (ps : List (Option Nat × Nat)) (ls ld lf : List L),
        (env.dests dw cm')[i]? = some (w, ad) ∧
        env.copies s dw sw d a (if lm.isSome then (match told.unit 0 0 with | .num n => env.mapOf n | _ => none)
          else env.tmap (if sw = .sp .global then a else d)) sz = some ps ∧
        ((ps.partition (·.1.isSome)).1.filterMap (·.1)).mapM (env.locate sw 1) = some ls ∧
        ((ps.partition (·.1.isSome)).1.mapM fun p => (ad p.2).bind (env.locate w 1)) = some ld ∧
        ((ps.partition (·.1.isSome)).2.mapM fun p => (ad p.2).bind (env.locate w 1)) = some lf ∧
        lb.isSome = b.isSome ∧ (∀ l, lb = some l → ∃ k n, b = some k ∧ env.mbar w n = some l ∧
          ((ad k).bind fun a => if g = true then (env.rank a).bind fun x => (env.rank k).bind fun y => env.mapa a (route g x y) else some a) = some n) ∧
        u = rm ++ [⟨ls, .read .weak (.feed .src) (told.unit i 1)⟩, ⟨ld, .copy rm.length⟩] ++
          (lb.map fun l => .signal l (.mb 0 (-ps.length)) (told.unit i 2)).toList ++ if lf.isEmpty then [] else [⟨lf, .write .weak 0⟩]) := by
  obtain ⟨d, a, b, cm', lm, hd, ha, hb, hcm, hlm, hln, -, -, h⟩ := bulk_units h
  refine ⟨d, a, b, cm', lm, hd, ha, hb, hcm, hlm, hln, ?_⟩
  rcases h with ⟨l, hl, h⟩ | ⟨ps, ls, hps, hls, h, -⟩
  · rw [h] at hu
    simp only [List.getElem?_map, Option.map_eq_some_iff] at hu
    exact .inl ⟨l, hl, let ⟨_, _, e⟩ := hu; e.symm⟩
  rw [← (mapM_getElem? h).2 i, List.getElem?_zipIdx] at hu
  obtain ⟨⟨⟨w, ad⟩, j⟩, hx, he⟩ := Option.bind_eq_some_iff.1 hu
  obtain ⟨_, hw, e⟩ := Option.map_eq_some_iff.1 hx
  cases e
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Nat.zero_add] at he
  obtain ⟨ld, hld, lf, hlf, sg, bar, rfl⟩ := he
  cases b with
  | none =>
    cases bar
    exact .inr ⟨w, ad, none, ps, ls, ld, lf, hw, hps, hls, hld, hlf, rfl, nofun, rfl⟩
  | some m =>
    simp only [Option.mapM_some, Option.map_eq_map, Option.map_eq_some_iff] at bar
    obtain ⟨sg, hs, rfl⟩ := bar
    obtain ⟨n, hn, h⟩ := Option.bind_eq_some_iff.1 hs
    cases g with
    | true =>
      obtain ⟨x, hx', h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨y, hy, h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨n', hn', h⟩ := Option.bind_eq_some_iff.1 h
      obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      exact .inr ⟨w, ad, some l, ps, ls, ld, lf, hw, hps, hls, hld, hlf, rfl,
        fun _ e => by cases e; exact ⟨m, n', rfl, hl, by simp only [hn, Option.bind_some, if_true, hx', hy]; exact hn'⟩, rfl⟩
    | false =>
      obtain ⟨l, hl, h⟩ := Option.bind_eq_some_iff.1 h
      cases h
      exact .inr ⟨w, ad, some l, ps, ls, ld, lf, hw, hps, hls, hld, hlf, rfl,
        fun _ e => by cases e; exact ⟨m, n, rfl, hl, by rw [hn]; rfl⟩, rfl⟩

/-- A bulk copy has a unit for each destination, of which there is one at least. -/
theorem bulk_count {R L : Type} [DecidableEq R] {env : Env R L} {s z : TState R} {dw sw : Win} {dst src : Src R} {sz : Span R}
    {mb cm : Option (Src R)} {g : Bool} {told : Told} {pick : Pick} {r : StepOut L}
    (h : Instr.step env s told pick (.cpBulk dw sw dst src sz mb cm g) = some (r, z)) :
    ∃ cm', cm.mapM (s.val env) = some cm' ∧ r.unit.length = (env.dests dw cm').length ∧ env.dests dw cm' ≠ [] := by
  obtain ⟨d, a, b, cm', lm, -, -, -, hcm, -, -, h, hne, -⟩ := bulk_units h
  exact ⟨cm', hcm, h, hne⟩

/-- **What an access of a bulk copy's unit is**: the map's read, the source's, the mbarrier's signal at a destination, or
the write of the copy or of the zeros there. -/
theorem bulk_access {R L : Type} [DecidableEq R] {env : Env R L} {s z : TState R} {dw sw : Win} {dst src : Src R} {sz : Span R}
    {mb cm : Option (Src R)} {g : Bool} {told : Told} {pick : Pick} {r : StepOut L}
    (h : Instr.step env s told pick (.cpBulk dw sw dst src sz mb cm g) = some (r, z)) {u : List (Access L Nat .unit)} (hu : u ∈ r.unit)
    {x : Access L Nat .unit} (hx : x ∈ u) :
    (∃ l b, x = ⟨l, .read .weak (.feed (.map b)) (told.unit 0 0)⟩ ∧ s.val env (if sw = .sp .global then src else dst) = some b ∧
      env.bytes (.sp .global) 128 128 b = some l ∧ (∀ k, sz ≠ .bytes k) ∧ env.tmap b = none) ∨
    (∃ ls v, x = ⟨ls, .read .weak (.feed .src) v⟩ ∧ ∀ l ∈ ls, ∃ n, env.locate sw 1 n = some l) ∨
    ∃ w ad cm', cm.mapM (s.val env) = some cm' ∧ (w, ad) ∈ env.dests dw cm' ∧
      ((∃ l dt v n, mb.isSome ∧ x = .signal l (.mb 0 dt) v ∧ env.mbar w n = some l) ∨
      (∀ l ∈ x.fp, ∃ a n, ad a = some n ∧ env.locate w 1 n = some l) ∧
        (x.op = .write .weak 0 ∨ ∃ j ls o v, x.op = .copy j ∧ u[j]? = some ⟨ls, .read .weak (.feed o) v⟩)) := by
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 hu
  obtain ⟨d, a, b, cm', lm, hd, ha, hb, hcm, hlm, -, h⟩ := bulk_unit h hi
  have at_ : s.val env (if sw = .sp .global then src else dst) = some (if sw = .sp .global then a else d) := by split <;> assumption
  rcases h with ⟨l, rfl, rfl⟩ | ⟨w, ad, lb, ps, ls, ld, lf, hw, -, hls, hld, hlf, hbar, bar, rfl⟩
  · exact .inl ⟨l, _, List.mem_singleton.1 hx, at_, hlm l rfl⟩
  have place {qs : List (Option Nat × Nat)} {fp : List L} (h : (qs.mapM fun p => (ad p.2).bind (env.locate w 1)) = some fp) :
      ∀ l ∈ fp, ∃ a n, ad a = some n ∧ env.locate w 1 n = some l := fun l hl => by
    obtain ⟨p, -, hp⟩ := mapM_mem h l hl
    obtain ⟨n, h, hp⟩ := Option.bind_eq_some_iff.1 hp
    exact ⟨_, n, h, hp⟩
  simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_ite_nil_left] at hx
  rcases hx with ((hx | rfl | rfl) | hx) | ⟨-, rfl⟩
  · simp only [List.mem_map, Option.mem_toList] at hx
    obtain ⟨l, rfl, rfl⟩ := hx
    exact .inl ⟨l, _, rfl, at_, hlm l rfl⟩
  · refine .inr (.inl ⟨ls, _, rfl, fun l hl => ?_⟩)
    obtain ⟨n, -, hn⟩ := mapM_mem hls l hl
    exact ⟨n, hn⟩
  · exact .inr (.inr ⟨w, ad, cm', hcm, List.mem_of_getElem? hw, .inr ⟨place hld, .inr ⟨_, ls, _, _, rfl, by
      rw [List.append_assoc, List.append_assoc, List.getElem?_append_right le_rfl, Nat.sub_self]; rfl⟩⟩⟩)
  · simp only [Option.mem_toList, Option.map_eq_some_iff] at hx
    obtain ⟨l, rfl, rfl⟩ := hx
    obtain ⟨_, n, -, hn, -⟩ := bar l rfl
    refine .inr (.inr ⟨w, ad, cm', hcm, List.mem_of_getElem? hw, .inl ⟨l, _, _, n, ?_, rfl, hn⟩⟩)
    cases mb <;> [(cases hb; cases hbar); rfl]
  · exact .inr (.inr ⟨w, ad, cm', hcm, List.mem_of_getElem? hw, .inr ⟨place hlf, .inl rfl⟩⟩)

/-- A copy of boxes whose map lies in memory has a unit, and each begins with the map's read. -/
theorem bulk_reads_map {R L : Type} [DecidableEq R] {env : Env R L} {s z : TState R} {dw sw : Win} {dst src : Src R} {sz : Span R}
    {mb cm : Option (Src R)} {g : Bool} {told : Told} {pick : Pick} {r : StepOut L} {m : Nat}
    (h : Instr.step env s told pick (.cpBulk dw sw dst src sz mb cm g) = some (r, z)) (box : ∀ k, sz ≠ .bytes k)
    (hm : s.val env (if sw = .sp .global then src else dst) = some m) (mem : env.tmap m = none) :
    r.unit ≠ [] ∧ ∀ u ∈ r.unit, ∃ l xs, u = ⟨l, .read .weak (.feed (.map m)) (told.unit 0 0)⟩ :: xs := by
  obtain ⟨d, a, b, cm', lm, hd, ha, -, -, -, none_, len, some_, us⟩ := bulk_units h
  have e : (if sw = .sp .global then a else d) = m := by
    clear h none_ len some_ us box mem
    split at hm <;> simp_all
  rw [e] at none_ us
  obtain ⟨l, rfl⟩ : ∃ l, lm = some l := Option.ne_none_iff_exists'.1 fun k => none_ k box mem
  refine ⟨fun k => some_ (List.length_eq_zero_iff.1 (by rw [← len, k]; rfl)), fun u hu => ?_⟩
  rcases us with ⟨_, _, h'⟩ | ⟨_, _, _, _, h', _⟩
  · rw [h'] at hu; obtain ⟨_, _, rfl⟩ := List.mem_map.1 hu; exact ⟨l, [], rfl⟩
  · obtain ⟨_, _, h⟩ := mapM_mem h' u hu
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨_, -, h⟩ := Option.bind_eq_some_iff.1 h
    cases h
    exact ⟨l, _, rfl⟩

/-- Concatenating equal-length rows preserves a property of their entries. -/
theorem flatMapM_info {α β : Type} {xs : List α} {ys : List β} {f : α → Option (List β)}
    {P : β → Prop} {n : Nat} (h : xs.flatMapM f = some ys)
    (hf : ∀ x ∈ xs, ∀ zs, f x = some zs → zs.length = n ∧ ∀ z ∈ zs, P z) :
    ys.length = n * xs.length ∧ ∀ y ∈ ys, P y := by
  induction xs generalizing ys with
  | nil =>
    have he : [] = ys := Option.some.inj h
    subst ys; simp
  | cons x xs ih =>
    simp only [List.flatMapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
    obtain ⟨a,ha,b,hb,rfl⟩ := h
    obtain ⟨la,ma⟩ := hf x List.mem_cons_self a ha
    obtain ⟨lb,mb⟩ := ih hb (fun z hz => hf z (List.mem_cons_of_mem _ hz))
    exact ⟨by rw [List.length_append,la,lb,List.length_cons,Nat.mul_succ,Nat.add_comm],
      fun y hy => (List.mem_append.mp hy).elim (ma y) (mb y)⟩

/-- A `tcgen05.ld` or `tcgen05.st` of `n` registers reaches `n` cells, two for each register with `.pack::16b` or
`.unpack::16b` (`Env.tcCells`). -/
theorem tcCells_length {R L : Type} {env : Env R L} {sh : TcShape} {pk : Bool} {n a h : Nat} {ls : List L}
    (hc : env.tcCells sh pk n a h = some ls) : ls.length = n * if pk then 2 else 1 := by
  unfold Env.tcCells at hc
  simp [(mapM_getElem? hc).1, List.length_flatMap]

/-- Unpacked, a `tcgen05.st` writes each source value's low 32 bits (`tcUnpack`). -/
theorem flatMap_tcUnpack_false (ws : List Nat) : ws.flatMap (tcUnpack false) = ws.map (· % 2^32) := by
  induction ws with
  | nil => rfl
  | cons w ws ih => simp [tcUnpack, ih]

/-- **A global access's byte is an allocation's**, in a launch of a kernel the kit pins (`KDecoded.Is`): of a `k`-byte
access at `n`, the byte `j < k` its address `n + j` names, in the allocation holding it (`KLaunch.allocLoc`); its decode
declares no global (`KDecoded.Is.locateIn_global`; a `.param` variable is no global's, D-PWIN). -/
theorem KDecoded.Is.global_byte {d : KDecoded} {cd sr ps} (hD : d.Is cd sr ps) (ℓ : KLaunch)
    (c t : Nat) {al k n : Nat} {ls : List Loc} (h : (ℓ.env d c t).bytes (.sp .global) al k n = some ls) {l : Loc}
    (hl : l ∈ ls) : ∃ j < k, ∃ (a : Nat) (A : Alloc), ℓ.allocs[a]? = some A ∧ A.base ≤ n + j ∧
      l = .heap a (n + j - A.base) := by
  unfold Env.bytes at h
  by_cases hg : ((ℓ.env d c t).locate (.sp .global) al n).isSome
  swap
  · simp [hg, guard] at h
  simp only [hg, guard, ite_true, pure_bind] at h
  obtain ⟨j, hj, hjl⟩ := mapM_mem h l hl
  simp only [KLaunch.env, Front.threadEnv, KLaunch.locate, hD.locateIn_global] at hjl
  obtain ⟨a, A, hA, hb, -, rfl⟩ := allocLoc_byte hjl
  exact ⟨j, List.mem_range.1 hj, a, A, hA, hb, rfl⟩

/-- A grid-wide variable's or parameter's byte is a non-placed byte. -/
theorem Vars.locate_plain {V : Vars} {sp : Space} (hsp : sp ≠ .shared) (hl : sp ≠ .local) {c t al n : Nat} {l : Loc}
    (h : V.locate c t sp al n = some l) : ∃ nm b, l = .byte nm none b := by
  unfold Vars.locate at h
  obtain ⟨v, hv, hf⟩ := List.exists_of_findSome?_eq_some h
  split_ifs at hf
  cases hf
  have hm := (List.mem_filter.1 hv).2
  cases sp <;> cases hvs : v.space <;> simp_all

/-- **What a launch's global address names is a grid-wide byte**. -/
theorem KLaunch.bytes_plain (ℓ : KLaunch) (d : KDecoded) (c t al k n : Nat) {ls : List Loc}
    (h : (ℓ.env d c t).bytes (.sp .global) al k n = some ls) : ∀ l ∈ ls, l.ByteAt none := by
  intro l hl
  simp only [Env.bytes, Option.bind_eq_bind, Option.bind_eq_some_iff] at h
  obtain ⟨_, -, h⟩ := h
  obtain ⟨j, -, hj⟩ := mapM_mem h l hl
  simp only [KLaunch.env, Front.threadEnv, KLaunch.locate, Vars.locateIn] at hj
  split at hj
  · rename_i l' hh
    cases hj
    obtain ⟨_, _, rfl⟩ := Vars.locate_plain (by decide) (by decide) hh
    rfl
  · obtain ⟨_, _, _, _, _, rfl⟩ := Front.allocLoc_byte hj
    rfl

/-! ## A 1-D launch -/

/-- The 1-D launches: `G` CTAs of `B` threads, with `D` bytes of dynamic shared memory (`<<<G, B, D>>>`). -/
def KLaunch.line (G B D : Nat) (args : List Nat) (allocs : List Alloc) : KLaunch :=
  { grid := (G, 1, 1), block := (B, 1, 1), arch := Env.b300, dyn := D, args, allocs, leader := fun _ _ _ => 0, policy := fun _ => false }

/-- **Every thread of a 1-D launch** has a property every thread environment of the kernel has at its `%ctaid.x` and
`%tid.x` (both below `2^32`). -/
theorem KLaunch.line_th {d : KDecoded} {G B D : Nat} {args : List Nat} {allocs : List Alloc}
    {Q : Env Reg Loc → Nat → Nat → Prop}
    (h : ∀ env vals, KEnv env d vals → vals (.ctaid .x) < 2 ^ 32 → vals (.tid .x) < 2 ^ 32 → Q env (vals (.ctaid .x)) (vals (.tid .x)))
    (hG : G < 2 ^ 31) (hB : B ≤ 1024)
    (th : Fin (line G B D args allocs).nctas × Fin (line G B D args allocs).nthreads) :
    Q ((line G B D args allocs).env d th.1 th.2) th.1 th.2 := by
  have h1 : th.1.val < G := by have := th.1.isLt; simpa [KLaunch.nctas, line] using this
  have h2 : th.2.val < B := by have := th.2.isLt; simpa [KLaunch.nthreads, line] using this
  let ℓ := line G B D args allocs
  let env := ℓ.env d th.1 th.2
  let vals := sregOf (ℓ.clusters) ℓ.block ℓ.gridid th.1 env
  have hc : vals (.ctaid .x) = th.1 := Nat.mod_eq_of_lt h1
  have ht : vals (.tid .x) = th.2 := Nat.mod_eq_of_lt h2
  simpa [hc, ht] using h env vals (KLaunch.kenv ℓ d th.1 th.2) (by rw [hc]; omega) (by rw [ht]; omega)

/-- A 1-D launch the contract admits: its shape. -/
theorem KLaunch.line_shape {d : KDecoded} {G B D : Nat} {args : List Nat} {allocs : List Alloc}
    (h : (line G B D args allocs).Admits d) : 0 < G ∧ G < 2 ^ 31 ∧ 0 < B ∧ B ≤ 1024 := by
  obtain ⟨⟨hg, -⟩, ⟨hb, -⟩, ⟨x, y, -⟩, -⟩ := h
  exact ⟨by simpa [line, PTX.vol] using x, hg, by simpa [line, PTX.vol] using y, hb⟩

/-- A thread of a one-CTA 1-D launch is in CTA 0. -/
theorem KLaunch.line_cta {B D : Nat} {args : List Nat} {allocs : List Alloc} (c : Fin (line 1 B D args allocs).nctas) :
    (c : Nat) = 0 := by
  have := c.isLt; simp [KLaunch.nctas, KLaunch.line] at this; omega

/-- Two threads of a one-CTA 1-D launch with one `%tid.x` are one. -/
theorem KLaunch.line_th_eq {B D : Nat} {args : List Nat} {allocs : List Alloc}
    {th th' : Fin (line 1 B D args allocs).nctas × Fin (line 1 B D args allocs).nthreads} (h : (th.2 : Nat) = th'.2) :
    th = th' :=
  Prod.ext (Fin.ext ((line_cta th.1).trans (line_cta th'.1).symm)) (Fin.ext h)

/-- **The lanes of a thread's warp** in a 1-D launch: the warp's threads its CTA holds, `B` less the warp's first,
at most 32. -/
theorem KLaunch.line_peers {d : KDecoded} {G B D : Nat} {args : List Nat} {allocs : List Alloc} (c : Nat)
    (t : Fin (line G B D args allocs).nthreads) :
    ((line G B D args allocs).env d c t).peers full = min 32 (B - t / 32 * 32) := by
  simp only [Env.peers_full, KLaunch.env_lanes, KLaunch.nthreads, PTX.vol, KLaunch.line, Nat.mul_one]
  have hf : ((List.range 32).filter fun k => decide (↑t / 32 * 32 + k < B)) =
      (List.range 32).filter fun k => decide (k < B - ↑t / 32 * 32) := by
    apply List.filter_congr; intro k _; simp only [decide_eq_decide]; omega
  rw [hf]
  generalize B - ↑t / 32 * 32 = n
  rcases Nat.lt_or_ge n 32 with h | h
  · interval_cases n <;> decide
  · rw [List.filter_eq_self.2 (fun k hk => decide_eq_true (by have := List.mem_range.1 hk; omega)),
      Nat.min_eq_left h]
    decide

/-- **A lane's arrival weight** at a 1-D launch's CTA barrier (`weight`): a warp's first lane adds the lanes the CTA does
not hold (`KLaunch.line_peers`), every other lane one. -/
theorem KLaunch.line_weight {d : KDecoded} {G B D : Nat} {args : List Nat} {allocs : List Alloc} (c : Nat)
    (t : Fin (line G B D args allocs).nthreads) :
    weight ((line G B D args allocs).env d c t) = if (t : Nat) % 32 = 0 then 33 - min 32 (B - t / 32 * 32) else 1 := by
  have ht : (t : Nat) < B := by have := t.isLt; simpa [KLaunch.nthreads, line] using this
  -- the warp's lowest lane the launch holds is its lane 0
  have hfind : (List.finRange 32).find? (fun k => ((line G B D args allocs).env d c t).lanes.testBit k.val) = some 0 := by
    simp only [KLaunch.env_lanes, KLaunch.nthreads, PTX.vol, KLaunch.line, Nat.mul_one]
    have hf : ((List.range 32).filter fun k => decide (↑t / 32 * 32 + k < B)) =
        (List.range 32).filter fun k => decide (k < B - ↑t / 32 * 32) := by
      apply List.filter_congr; intro k _; simp only [decide_eq_decide]; omega
    rw [hf]
    have hn : 0 < B - ↑t / 32 * 32 := by have := Nat.div_mul_le_self (t : Nat) 32; omega
    generalize B - ↑t / 32 * 32 = n at hn
    rcases Nat.lt_or_ge n 32 with h | h
    · interval_cases n <;> decide
    · rw [List.filter_eq_self.2 (fun k hk => decide_eq_true (by have := List.mem_range.1 hk; omega))]
      decide
  rw [weight, Env.leads, hfind, KLaunch.line_peers]
  by_cases h0 : (t : Nat) % 32 = 0
  · simp [Env.lane, KLaunch.env_tid, h0, Fin.ext_iff]
  · rw [if_neg (fun e => h0 (by simpa [Env.lane, KLaunch.env_tid, Fin.ext_iff, eq_comm] using e)), if_neg h0]

/-- **A 1-D launch's CTA weighs its barrier's count**: its threads' arrival weights (`KLaunch.line_weight`) sum to its
threads in whole warps (`Env.ctaSize`), 32 for each warp. -/
theorem KLaunch.line_weight_sum {d : KDecoded} {G B D : Nat} {args : List Nat} {allocs : List Alloc} (c : Nat) :
    ∑ t : Fin (line G B D args allocs).nthreads, weight ((line G B D args allocs).env d c t) = 32 * ((B + 31) / 32) := by
  -- by warps: a whole warp weighs 32, and the last, of `r` threads, `33 - r` and `r - 1`
  have key : ∀ B, ∑ t ∈ Finset.range B, (if t % 32 = 0 then 33 - min 32 (B - t) else 1) = 32 * ((B + 31) / 32) := by
    intro B
    induction B using Nat.strong_induction_on with
    | _ B ih =>
    rcases Nat.lt_or_ge B 32 with hB | hB
    · rcases Nat.eq_zero_or_pos B with rfl | hpos
      · simp
      · obtain ⟨n, rfl⟩ : ∃ n, B = n + 1 := ⟨B - 1, by omega⟩
        rw [Finset.sum_range_succ', Finset.sum_congr rfl (g := fun _ => 1)
          (fun x hx => by have := Finset.mem_range.1 hx; rw [if_neg (by omega)])]
        rw [← Finset.card_eq_sum_ones, Finset.card_range]
        simp only [Nat.zero_mod, ite_true, Nat.sub_zero]
        omega
    · obtain ⟨m, rfl⟩ : ∃ m, B = 32 + m := ⟨B - 32, by omega⟩
      rw [Finset.sum_range_add]
      have h1 : ∑ x ∈ Finset.range 32, (if x % 32 = 0 then 33 - min 32 (32 + m - x) else 1) = 32 := by
        rw [Finset.sum_congr rfl (g := fun _ => 1) (fun x hx => by
          have := Finset.mem_range.1 hx
          split_ifs with h
          · have : x = 0 := by omega
            subst this; omega
          · rfl)]
        simp
      have h2 : ∀ x, (if (32 + x) % 32 = 0 then 33 - min 32 (32 + m - (32 + x)) else 1) =
          if x % 32 = 0 then 33 - min 32 (m - x) else 1 := by
        intro x
        rw [show (32 + x) % 32 = x % 32 by omega, show 32 + m - (32 + x) = m - x by omega]
      simp only [h2]
      rw [h1, ih m (by omega)]
      omega
  have hn : (line G B D args allocs).nthreads = B := by simp [KLaunch.nthreads, line]
  calc ∑ t : Fin (line G B D args allocs).nthreads, weight ((line G B D args allocs).env d c t)
      = ∑ t : Fin (line G B D args allocs).nthreads,
          (fun t : Nat => if t % 32 = 0 then 33 - min 32 (B - t) else 1) t := by
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [KLaunch.line_weight]
        dsimp only
        by_cases h0 : (t : Nat) % 32 = 0
        · rw [if_pos h0, if_pos h0, show (t : Nat) / 32 * 32 = t by omega]
        · rw [if_neg h0, if_neg h0]
    _ = ∑ t ∈ Finset.range (line G B D args allocs).nthreads, (if t % 32 = 0 then 33 - min 32 (B - t) else 1) :=
        Fin.sum_univ_eq_sum_range (fun t : Nat => if t % 32 = 0 then 33 - min 32 (B - t) else 1) _
    _ = 32 * ((B + 31) / 32) := by rw [hn]; exact key B

/-- **A one-CTA 1-D launch's threads weigh its barrier's count** (`KLaunch.line_weight_sum`). -/
theorem KLaunch.line_one_weight_sum {d : KDecoded} {B D : Nat} {args : List Nat} {allocs : List Alloc} :
    ∑ t : Fin (line 1 B D args allocs).nctas × Fin (line 1 B D args allocs).nthreads,
      weight ((line 1 B D args allocs).env d t.1 t.2) = 32 * ((B + 31) / 32) := by
  rw [← Finset.univ_product_univ, Finset.sum_product]
  simp only [line_weight_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  simp [nctas, line]

/-- **A launch of one CTA**: every thread's CTA is 0. -/
theorem KLaunch.one_cta {d : KDecoded} {B D : Nat} {args : List Nat} {allocs : List Alloc}
    (t : Fin (line 1 B D args allocs).nctas × Fin (line 1 B D args allocs).nthreads) : ((line 1 B D args allocs).prog d).cta t = 0 := by
  have h1 : (line 1 B D args allocs).nctas = 1 := rfl
  have : (t.1 : Nat) = 0 := by have := t.1.isLt; omega
  simp [KLaunch.prog, this]

/-- **Thread `n` of a launch of one CTA**, for `n < B`. -/
def KLaunch.th (B D : Nat) (args : List Nat) (allocs : List Alloc) (n : Nat) (h : n < B) :
    Fin (line 1 B D args allocs).nctas × Fin (line 1 B D args allocs).nthreads :=
  (⟨0, by simp [KLaunch.nctas, KLaunch.line]⟩, ⟨n, by simpa [KLaunch.nthreads, KLaunch.line] using h⟩)

/-- A 1-D launch's `%tid.x` is below its block size. -/
theorem KLaunch.tid_lt {G B D : Nat} {args : List Nat} {allocs : List Alloc} (t : Fin (line G B D args allocs).nthreads) :
    (t : Nat) < B := by
  have := t.isLt; simpa [KLaunch.nthreads, KLaunch.line] using this

/-- **Warp `w`'s instance at line `c`** of a 1-D launch's CTA of `B` threads: every lane the CTA holds offers line `c`
(`Prog.Met`'s instance where the warp meets at one line). -/
def KLaunch.lineIns (c B w : Nat) : Offers := fun q => if 32 * w + q.val < B then some { site := c, arg := 0 } else none

theorem KLaunch.lineIns_all (c B w : Nat) : (lineIns c B w).all (·.site == c) = true := by
  simp only [Offers.all, List.all_eq_true]
  intro q _
  simp only [lineIns]; split <;> simp

theorem KLaunch.lineIns_args (c B w : Nat) : (lineIns c B w).all (·.arg == 0) = true := by
  simp only [Offers.all, List.all_eq_true]
  intro q _
  simp only [lineIns]; split <;> simp

/-- **An aligned `k`-byte element inside an allocation** of a launch the contract admits (no variable or parameter
in the allocation's generic range): its bytes, the allocation's from the element's offset. -/
theorem KLaunch.elem_bytes {d : KDecoded} {c sr ps} (hD : d.Is c sr ps)
    {ℓ : KLaunch} (hℓ : ℓ.Admits d) {a off k p : Nat} {A' : Alloc} (hA : ℓ.allocs[a]? = some A') (hp : p = A'.base + off)
    (ho : off + k ≤ A'.size) (hal : p % k = 0) (hk : 0 < k) (c' t : Nat) :
    (ℓ.env d c' t).bytes (.sp .global) k k p = some ((List.range k).map fun j => .heap a (off + j)) := by
  rw [bytes_alloc ℓ d c' t hA (by omega) (by omega) hal hk (fun k' A'' hk' hne => hℓ.apart k' a A'' A' hk' hA hne)
    (fun al j _ => hD.locateIn_global c' t al (p + j)), hp, Nat.add_sub_cancel_left]

/-- A launch's thread starts at its first line. -/
@[simp] theorem KLaunch.start_pc (ℓ : KLaunch) (d : KDecoded) (c t : Nat) : (ℓ.env d c t).start.pc = 0 := rfl

/-- A 1-D launch's thread `(0, 0)`. -/
def KLaunch.th0 {G B D : Nat} {args : List Nat} {allocs : List Alloc} (hG : 0 < G) (hB : 0 < B) :
    Fin (line G B D args allocs).nctas × Fin (line G B D args allocs).nthreads :=
  (⟨0, by simpa [KLaunch.nctas, line] using hG⟩, ⟨0, by simpa [KLaunch.nthreads, line] using hB⟩)

end Front

/-! ## A thread -/

section Thread

variable {R L : Type} [DecidableEq R] {env : Env R L} {s : TState R}

/-- A record of one event: the event at its position. -/
theorem mem_positions {L : Type} {rs : List (StepOut L)} {i : Nat} {x : Ev L} (h : rs[i]? = some ⟨[[x]], []⟩) :
    (i, 0, 0, x) ∈ positions rs := by
  simp only [positions, posFrom, List.mem_flatMap, List.mem_map, Prod.exists, Prod.mk.injEq]
  exact ⟨_, i, mem_zipIdx_of_getElem? h, [x], 0, mem_zipIdx_of_getElem? rfl, x, 0, mem_zipIdx_of_getElem? rfl,
    rfl, rfl, rfl, rfl⟩

/-- A load's value, as `f` picks it for its bytes. -/
def ReadsBy (f : List L → Val) (r : StepOut L) : Prop := ∀ fp u, r = ⟨[[.acc ⟨fp, .read .weak .ret u⟩]], []⟩ → u = f fp

/-- A guarded line's step, its predicate register's value split out (for `kprog`'s `split`). -/
theorem step_guarded {told : Told} {pick : Pick} {g : R × Bool} {i : Instr R} :
    step env s told pick (some g) i = (do
      match s.regs g.1 with
      | some v => if ((v != 0) == g.2) = true then Instr.step env s told pick i else pure (⟨[], []⟩, s.adv)
      | none => none) := by
  simp only [step, Guard.eval, TState.val]
  cases s.regs g.1 <;> rfl

/-- **Progress at line `k` of a code `c`**: a step the model gives the line (`step`), its record meeting `Q`, is a
valid step. -/
theorem progress_at {c : List (Guard R × Instr R)} {k : Nat} (hcode : env.code = c) (hpc : s.pc = k)
    (Q : StepOut L → Prop)
    (h : match c[k]? with
      | some (g, i) => ∃ told pick r s', step env s told pick g i = some (r, s') ∧ Q r
      | none => False) :
    ∃ r s', Valid env s r s' ∧ Q r := by
  cases hck : c[k]? with
  | none => rw [hck] at h; exact h.elim
  | some gi =>
    obtain ⟨g, i⟩ := gi
    rw [hck] at h
    obtain ⟨told, pick, r, s', hs, hq⟩ := h
    exact ⟨r, s', by unfold Valid; rw [hcode, hpc, hck]; exact ⟨told, pick, hs⟩, hq⟩

/-- **A run, one step at a time**: a step the model gives the state's line, then a run from the state it leaves to a
state meeting `P`. -/
theorem Run.fwd {P : TState R → Prop} {c : List (Guard R × Instr R)} (hcode : env.code = c) {r : StepOut L}
    {rs : List (StepOut L)}
    (h : match c[s.pc]? with
      | some (g, i) => ∃ (told : Told) (pick : Pick) (s' : TState R), step env s told pick g i = some (r, s') ∧
          ∃ sf, Run env s' rs sf ∧ P sf
      | none => False) :
    ∃ sf, Run env s (r :: rs) sf ∧ P sf := by
  cases hc : c[s.pc]? with
  | none => rw [hc] at h; exact h.elim
  | some gi =>
    obtain ⟨g, i⟩ := gi
    rw [hc] at h
    obtain ⟨told, pick, s', hs, sf, g', hx⟩ := h
    exact ⟨sf, ⟨s', by unfold Valid; rw [hcode, hc]; exact ⟨told, pick, hs⟩, g'⟩, hx⟩

end Thread

/-- **The progress tactic.** `kprog hcode hpc Q [lemmas]` proves `∃ r s', Valid env s r s' ∧ Q r` at the line
`hpc : s.pc = k` of a code `hcode`: it reads the line off the code and proves that the model's `step` gives it a
step whose record meets `Q` (`ReadsBy f` for loads reading what `f` picks), unfolding `step` and `Instr.step` on the
line by `simp_all` with `lemmas` (the annotation's definitions, `Q`'s, and the facts naming an address's bytes). -/
syntax "kprog " term:max term:max term:max (" [" Lean.Parser.Tactic.simpLemma,* "]")? : tactic

macro_rules
  | `(tactic| kprog $hcode $hpc $Q $[[$ls,*]]?) => do
    let ls := ls.getD ⟨#[]⟩
    `(tactic| (
      refine progress_at $hcode $hpc $Q ?_
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append, List.getElem?_cons_succ,
        List.getElem?_cons_zero, $ls,*]
      try simp only [$ls,*] at *
      try casesm* _ ∨ _, _ ∧ _, ∃ _, _
      all_goals try simp only [step_guarded]
      all_goals try simp only [step]
      all_goals try split
      all_goals try split
      all_goals try simp (config := { decide := true }) only []
      all_goals simp_all [Guard.eval, Instr.step, loadStep, Env.elems_one, List.length_eq_one_iff,
        Option.bind_eq_some_iff, Option.map_eq_some_iff, ReadsBy, TState.num,
        TState.val, AluOp.arity, AluOp.gives, AluOp.unspec, Option.isSome_iff_exists, $ls,*]))

/-! ## Runs and an execution of a launch -/

namespace Front

variable {ℓ : KLaunch} {d : KDecoded}

/-- A launch's threads' code holds no `try_cancel` where its decode's body holds none. -/
theorem KDecoded.Is.noCancel {c sr ps} (hD : d.Is c sr ps) (hn : ∀ g a mb cm, (g, Instr.tryCancel a mb cm) ∉ c)
    (th : Fin ℓ.nctas × Fin ℓ.nthreads) : ((ℓ.prog d).env th).NoCancel := by
  intro g a mb cm h
  change (g, Instr.tryCancel a mb cm) ∈ d.body at h
  exact hn g a mb cm (hD.body ▸ h)

/-- **Complete runs whose records keep `Q` exist** where every thread has one. -/
theorem KLaunch.choose_runs {Q : StepOut Loc → Prop}
    (h : ∀ th : Fin ℓ.nctas × Fin ℓ.nthreads, ∃ rs s, Run (ℓ.env d th.1 th.2) (ℓ.env d th.1 th.2).start rs s ∧
      Exited (ℓ.env d th.1 th.2) s ∧ ∀ r ∈ rs, Q r) :
    ∃ runs, (ℓ.prog d).Complete runs ∧ ∀ th, ∀ r ∈ runs th, Q r :=
  by
    choose rs s hrun hex hq using h
    exact ⟨rs, Prog.complete_of fun th => ⟨s th, hrun th, hex th⟩, hq⟩

/-- **The pick of a realizable run's loads**: the number a load's bytes start as, least significant first, leftover
contents counting as 0 (`bytesNum`). `Real.solo_admitted` asks that none is leftover; where some may be,
`KLaunch.inits_byte` gives each byte's start and `returns_init_bytes` the read (a leftover byte reads as any byte,
`Exec.Returns`). -/
def KLaunch.inits (ℓ : KLaunch) (d : KDecoded) (fp : List Loc) : Val := .num (bytesNum (fp.map (ℓ.init d)))

/-- Bytes that start as the `k` bytes of a number below `256^k` hold it. -/
theorem KLaunch.inits_eq {fp : List Loc} {y : Nat} (hy : ∀ j l, fp[j]? = some l → ℓ.init d l = .num (y / 256 ^ j % 256))
    (hlt : y < 256 ^ fp.length) : ℓ.inits d fp = .num y :=
  congrArg Val.num (bytesNum_eq (fun j v hv => by
    simp only [List.getElem?_map, Option.map_eq_some_iff] at hv
    obtain ⟨l, hl, rfl⟩ := hv; exact hy j l hl) (by simpa using hlt))

/-- Bytes that start as a number's bytes are none leftover. -/
theorem KLaunch.init_num {fp : List Loc} {y : Nat} (hy : ∀ j l, fp[j]? = some l → ℓ.init d l = .num (y / 256 ^ j % 256)) :
    ∀ l ∈ fp, ℓ.init d l ≠ .leftover := fun l hl => by
  obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hl; rw [hy j l hj]; simp

/-- A launch's initial byte is a byte's number, or leftover contents. -/
theorem KLaunch.init_byte {l : Loc} (hb : l.ByteAt none) (h : ℓ.init d l ≠ .leftover) :
    ∃ x < 256, ℓ.init d l = .num x := by
  cases l <;> simp only [Loc.ByteAt] at hb
  case' byte v p b => subst p
  all_goals revert h; simp only [KLaunch.init, Loc.init]; repeat' split
  all_goals first
    | exact fun h => absurd rfl h
    | exact fun _ => ⟨_, Nat.mod_lt _ (by norm_num), rfl⟩
    | exact fun _ => ⟨_, Fin.isLt _, rfl⟩

/-- **What `KLaunch.inits` picks of named bytes** (a parameter's, a variable's, an allocation's): each starts as the
picked number's byte of its significance, or as leftover contents, and the number is below `256^k`. -/
theorem KLaunch.inits_byte {fp : List Loc} (hb : ∀ l ∈ fp, l.ByteAt none) :
    ∃ y, ℓ.inits d fp = .num y ∧ y < 256 ^ fp.length ∧
      ∀ j l, fp[j]? = some l → ℓ.init d l = .num (y / 256 ^ j % 256) ∨ ℓ.init d l = .leftover := by
  have hv : ∀ v ∈ fp.map (ℓ.init d), (∃ x < 256, v = .num x) ∨ v = .leftover := by
    simp only [List.mem_map]; rintro _ ⟨l, hl, rfl⟩
    by_cases h : ℓ.init d l = .leftover
    · exact .inr h
    · exact .inl (KLaunch.init_byte (hb l hl) h)
  obtain ⟨hlt, hby⟩ := bytesNum_byte_or hv
  exact ⟨_, rfl, by simpa using hlt, fun j l hj => hby j _ (by simp [hj])⟩

/-- Runs of plain records meet no warp instance. -/
theorem KLaunch.met_plain {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)} (h : ∀ t, ∀ r ∈ runs t, r.Plain) :
    (ℓ.prog d).Met runs := by
  intro t i k j l x ins hx
  obtain ⟨-, -, hp, -⟩ := pos_plain (h t) (ownAt_mem hx)
  rcases hp with h' | ⟨fp, -, ⟨v, h'⟩ | ⟨n, h'⟩⟩ <;> cases h'

end Front

/-- **A kernel's threads**, over every thread environment of the decode at its `%ctaid.x` and `%tid.x` (both below
`2^32`): its code has `n` lines, the annotation `KAnn n (ann env c t)` is an invariant, and at an annotated state not
exited where `P` holds a step is valid, its loads reading what any `f` picks. -/
structure KThreads (d : KDecoded) (n : Nat) (ann : Env Reg Loc → Nat → Nat → Nat → TState Reg → List (StepOut Loc) → Prop)
    (P : Env Reg Loc → TState Reg → Prop) : Prop where
  len : ∀ env vals, KEnv env d vals → env.code.length = n
  inv : ∀ env vals, KEnv env d vals → vals (.ctaid .x) < 2 ^ 32 → vals (.tid .x) < 2 ^ 32 → Inv env (KAnn n (ann env (vals (.ctaid .x)) (vals (.tid .x))))
  progress : ∀ env vals, KEnv env d vals → ∀ f s rs, KAnn n (ann env (vals (.ctaid .x)) (vals (.tid .x))) s rs → ¬Exited env s →
    P env s → ∃ r s', Valid env s r s' ∧ ReadsBy f r

namespace KThreads

variable {d : KDecoded} {n : Nat} {ann : Env Reg Loc → Nat → Nat → Nat → TState Reg → List (StepOut Loc) → Prop}
  {P : Env Reg Loc → TState Reg → Prop} (h : KThreads d n ann P) {G B D : Nat} {args : List Nat} {allocs : List Alloc}
  (hG : G < 2 ^ 31) (hB : B ≤ 1024)
include h hG hB

/-- Every thread of a 1-D launch keeps the annotation. -/
theorem th_inv (th : Fin (KLaunch.line G B D args allocs).nctas × Fin (KLaunch.line G B D args allocs).nthreads) :
    Inv ((KLaunch.line G B D args allocs).env d th.1 th.2)
      (KAnn n (ann ((KLaunch.line G B D args allocs).env d th.1 th.2) th.1 th.2)) :=
  KLaunch.line_th (Q := fun env c t => Inv env (KAnn n (ann env c t))) h.inv hG hB th

/-- A complete run of a 1-D launch's thread ends at the exited line's invariant. -/
theorem th_exited (th : Fin (KLaunch.line G B D args allocs).nctas × Fin (KLaunch.line G B D args allocs).nthreads)
    {rs : List (StepOut Loc)} {s : TState Reg}
    (g : Run ((KLaunch.line G B D args allocs).env d th.1 th.2) ((KLaunch.line G B D args allocs).env d th.1 th.2).start
      rs s)
    (hx : Exited ((KLaunch.line G B D args allocs).env d th.1 th.2) s) :
    ann ((KLaunch.line G B D args allocs).env d th.1 th.2) th.1 th.2 n s rs :=
  KAnn.exited (h.len _ _ (KLaunch.kenv (KLaunch.line G B D args allocs) d th.1 th.2)) (h.th_inv hG hB th) g hx

/-- Progress at a 1-D launch's thread. -/
theorem th_progress (th : Fin (KLaunch.line G B D args allocs).nctas × Fin (KLaunch.line G B D args allocs).nthreads)
    (f : List Loc → Val) {s : TState Reg} {rs : List (StepOut Loc)}
    (hA : KAnn n (ann ((KLaunch.line G B D args allocs).env d th.1 th.2) th.1 th.2) s rs)
    (hx : ¬Exited ((KLaunch.line G B D args allocs).env d th.1 th.2) s)
    (hP : P ((KLaunch.line G B D args allocs).env d th.1 th.2) s) :
    ∃ r s', Valid ((KLaunch.line G B D args allocs).env d th.1 th.2) s r s' ∧ ReadsBy f r :=
  KLaunch.line_th (Q := fun env c t => ∀ s rs, KAnn n (ann env c t) s rs → ¬Exited env s → P env s →
      ∃ r s', Valid env s r s' ∧ ReadsBy f r)
    (fun env vals hk _ _ s rs hA hx hP => h.progress env vals hk f s rs hA hx hP) hG hB th s rs hA hx hP

/-- **Thread `(0, 0)` alone accesses memory**, in runs of a 1-D launch's threads stopped anywhere, where annotated
records are plain and no other thread's accesses memory. -/
theorem solo (hpl : ∀ {c t : Nat} {s : TState Reg} {rs : List (StepOut Loc)},
      KAnn n (ann ((KLaunch.line G B D args allocs).env d c t) c t) s rs →
      (∀ r ∈ rs, r.Plain) ∧ (¬(c = 0 ∧ t = 0) → ∀ r ∈ rs, r.own = [] ∨ r.own = [[.exit]]))
    (hG0 : 0 < G) (hB0 : 0 < B)
    {runs : Fin (KLaunch.line G B D args allocs).nctas × Fin (KLaunch.line G B D args allocs).nthreads → List (StepOut Loc)}
    (hrun : ∀ th, ∃ s, Run ((KLaunch.line G B D args allocs).env d th.1 th.2)
      ((KLaunch.line G B D args allocs).env d th.1 th.2).start (runs th) s) :
    Solo runs (KLaunch.th0 hG0 hB0) :=
  ⟨fun th => let ⟨_, g⟩ := hrun th; (hpl ((h.th_inv hG hB th).run g)).1,
    fun th hne => let ⟨_, g⟩ := hrun th; (hpl ((h.th_inv hG hB th).run g)).2
      fun ⟨h1, h2⟩ => hne (Prod.ext (Fin.ext h1) (Fin.ext h2))⟩

end KThreads

namespace Real

open Lachesis.Front

variable {ℓ : KLaunch} {d : KDecoded} {runs : Fin ℓ.nctas × Fin ℓ.nthreads → List (StepOut Loc)}
  {t0 : Fin ℓ.nctas × Fin ℓ.nthreads}

/-- **An execution of solo runs** (`Real.X`) is admitted where each load of `t0` reads distinct bytes, none leftover and
none an earlier store of `t0` overlaps, and returns the number they start as (`KLaunch.inits`). -/
theorem solo_admitted (hs : Solo runs t0)
    (hread : ∀ i fp u, (i, 0, 0, .acc ⟨fp, .read .weak .ret u⟩) ∈ positions (runs t0) →
      (∀ i' fp' n, (i', 0, 0, .acc ⟨fp', .write .weak n⟩) ∈ positions (runs t0) → i' < i → ∀ l ∈ fp', l ∉ fp) ∧
      fp ≠ [] ∧ fp.Nodup ∧ (∀ l ∈ fp, ℓ.init d l ≠ .leftover) ∧ u = ℓ.inits d fp) :
    (X (ℓ.prog d) runs).Admitted := by
  have hu : ∀ t, ∀ r ∈ runs t, r.unit = [] := fun t r hr => (hs.plain t r hr).1
  have hshape := Solo.cases (X := X (ℓ.prog d) runs) hs (name := Subtype.val)
    (evAt fun t r hr => StepOut.Closed.of_nil (hu t r hr))
  refine admitted (fun _ => rfl) keyRank_pos (keyRank_ne (Fintype.equivFin _).injective)
    (keyRank_po fun _ _ _ _ _ _ _ _ _ _ _ _ => Nat.le_refl 0) (units_none hu) (fun e ⟨t, r, k, sc, hf⟩ => ?_)
    (fun e x hx hb => ?_) (fun r hr hi => ?_)
  · rcases hshape e with ⟨l, h⟩ | ⟨t, r, k, h⟩ | ⟨i, fp, a, -, -, h, -⟩ <;> rw [h] at hf <;> cases hf
  · rcases hshape e with ⟨l, h⟩ | ⟨t, r, k, h⟩ | ⟨i, fp, a, -, -, h, -, ⟨v, rfl⟩ | ⟨n, rfl⟩⟩ <;>
      simp [h, Exec.acc?] at hx <;> subst hx <;> simp [Op.blocks] at hb
  · rcases hshape r with ⟨l, h⟩ | ⟨t, r', k, h⟩ | ⟨i, fp, a, hm, hnr, h, hb, ⟨u, rfl⟩ | ⟨n, rfl⟩⟩
    · exact absurd ⟨_, _, h⟩ hi
    · simp [Exec.Reads, Exec.acc?, h] at hr
    · obtain ⟨hno, -, hnd, hlo, rfl⟩ := hread i fp _ hm
      -- the bytes start as numbers, so the load returns their number
      have hnum : ∀ v ∈ fp.map (ℓ.init d), ∃ x < 256, v = .num x := by
        simp only [List.mem_map]; rintro _ ⟨l, hl, rfl⟩
        exact KLaunch.init_byte (hb l hl) (hlo _ hl)
      have hy : ∀ j l, fp[j]? = some l → ℓ.init d l = .num (bytesNum (fp.map (ℓ.init d)) / 256 ^ j % 256) :=
        fun j l hj => bytesNum_byte hnum j _ (by simp [hj])
      have hfp : (X (ℓ.prog d) runs).fp r = fp := by simp [Exec.fp, h, Ev.fp]
      rw [show (X (ℓ.prog d) runs).rv r = ℓ.inits d fp by simp [Exec.rv, h, Op.rv?, Exec.acc?], hfp, KLaunch.inits]
      refine returns_inits (fun w l hrf => ?_) (fun j j' l h1 h2 => ?_)
        (by rw [pow_mul]; simpa using bytesNum_lt hnum)
        (fun l hl => by obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hl; exact init_num_bits ℓ d (hy j l hj))
      · -- the source is the byte's initial value: every write ranked before the load overlapping it is initial
        have h3 : (X (ℓ.prog d) runs).In r l := hrf.2.2.1
        have hl : l ∈ fp := by simpa [Exec.In, hfp] using h3
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hl
        refine ⟨j, hj, ?_⟩
        obtain rfl := rf_init hrf fun w' hw' hl' hlt => by
          rcases hshape w' with ⟨l', h'⟩ | ⟨t, r', k, h'⟩ | ⟨i', fp', a', hm', hnw, h', -, ⟨_, rfl⟩ | ⟨n', rfl⟩⟩
          · exact ⟨_, _, h'⟩
          · simp [Exec.Writes, Exec.acc?, h'] at hw'
          · simp [Exec.Writes, Exec.acc?, h', Op.writes] at hw'
          · exfalso
            have hl'' : l ∈ fp' := by simpa [Exec.In, Exec.fp, h', Ev.fp] using hl'
            rcases lt_trichotomy i' i with hlt' | rfl | hlt'
            · exact hno i' fp' n' hm' hlt' l hl'' hl
            · obtain ⟨-, -, -, h1⟩ := pos_plain (hs.plain t0) hm
              obtain ⟨-, -, -, h2⟩ := pos_plain (hs.plain t0) hm'
              rw [h1] at h2; simp at h2
            · obtain ⟨hk, hj⟩ := bound hm
              have : posN runs i 0 0 0 < posN runs i' 0 0 0 := mix_lt (by simp only [S]; omega) (.inl (enc_lt hk hj (.inl hlt')))
              simp only [rk, hnr, hnw, keyRank_own] at hlt; omega
        simp [X, On, G0, ev, hy j l hj, KLaunch.prog]
      · obtain ⟨h1, rfl⟩ := List.getElem?_eq_some_iff.1 h1
        obtain ⟨h2', h2⟩ := List.getElem?_eq_some_iff.1 h2
        exact (List.Nodup.getElem_inj_iff hnd).1 h2.symm
    · simp [Exec.Reads, Exec.acc?, h, Op.reads] at hr

end Real

end Lachesis
