import Proofs.Exist.Decoded
import Proofs.Kit.Realizable.Units
import Proofs.Kit.Warp.LaneStep

/-!
# Fixed operands of tensor copies and CTA barriers

A tensor copy reads its map in memory unless the launch places one at its operand's address (`Env.tmap`). The operand
is a register the code fixes when every line writing it gives it one value (`mapsAt`), so a check of the decoded body
and the launch's maps discharge `Exist.PlacedMaps` (`PlacedMaps.of_mapsAt`).

For a one-dimensional launch, the decoded body supplies the cluster shape and the barrier counts. The launch has no
tensor maps.
-/

namespace Lachesis.Exist.PlacedMaps

open Front Warp Realizable

/-- An operand's value where it is a literal or reads a register `K` names, at `K`'s value (as `TState.val` reads
it). -/
def lit (K : Nat → Option Nat) : Src Nat → Option Nat
  | .imm n => some n
  | .reg r => K r
  | .disp r w k => (K r).map fun v => ofInt w (v + k)
  | .shared _ => none

/-- The value a register computation (`.alu`) gives on operands `lit` reads, where the model leaves none open
(`AluOp.unspec`). -/
def fixedValue (K : Nat → Option Nat) : Instr Nat → Option Nat
  | .alu o _ xs => do
    let vs ← xs.mapM (lit K)
    guard (o.unspec vs = none)
    pure (o.apply vs)
  | _ => none

/-- Every line writing a register `C` lists gives it `C`'s value (`fixedValue`), so the register holds that value
wherever it holds one (none is a special register, which the launch sets: `KDecoded.sregs`); each tensor copy takes
its map at an address in `as` from such registers; and no line copies a map (`tensormap.cp_fenceproxy`). -/
def mapsAt (C : List (Nat × Nat)) (as : List Nat) (d : KDecoded) : Bool :=
  (List.range d.sregs.length).all (C.lookup · == none) && d.body.all fun (_, i) =>
    (Instr.dsts i).all (fun r => (C.lookup r).all (fixedValue (C.lookup ·) i == some ·)) && match i with
      | .cpBulk _ sw dst src sz .. =>
        sz matches .bytes _ || (lit (C.lookup ·) (if sw = .sp .global then src else dst)).any as.contains
      | .cpFenceProxy .. => false
      | _ => true

/-- Registers with values for `mapsAt` to check: a pass in line order takes each register's first value
(`fixedValue`); then each register some line writing gives another value, or none, is dropped, until none is. -/
def constants (code : List (Guard Nat × Instr Nat)) : List (Nat × Nat) :=
  prune code.length (code.foldl (fun K (_, i) => match i, fixedValue (List.lookup · K) i with
    | .alu _ r _, some n => if (K.lookup r).isSome then K else (r, n) :: K
    | _, _ => K) [])
where
  prune : Nat → List (Nat × Nat) → List (Nat × Nat)
    | 0, K => K
    | f + 1, K =>
      let K' := K.filter fun (r, n) => code.all fun (_, i) =>
        !(Instr.dsts i).contains r || fixedValue (List.lookup · K) i == some n
      if K'.length = K.length then K else prune f K'

section Fixed

variable {L : Type} {env : Env Nat L} {K : Nat → Option Nat} {C : List (Nat × Nat)} {s s' : TState Nat} {d : KDecoded}
  {ℓ : KLaunch} {t : Fin ℓ.nctas × Fin ℓ.nthreads}

private theorem lit_val (hf : ∀ r n, K r = some n → ∀ v, s.regs r = some v → v = n) {x : Src Nat} {n v : Nat}
    (hl : lit K x = some n) (hv : s.val env x = some v) : v = n := by
  cases x with
  | imm => simp_all [lit, TState.val]
  | reg r => exact hf r n hl v hv
  | disp r w k =>
    cases ha : K r with
    | none => simp [lit, ha] at hl
    | some a =>
      cases hb : s.regs r with
      | none => simp [TState.val, hb] at hv
      | some b =>
        simp [lit, ha, TState.val, hb] at hl hv
        rw [← hl, ← hv, hf r a ha b hb]
  | shared => simp [lit] at hl

private theorem lits_val (hf : ∀ r n, K r = some n → ∀ v, s.regs r = some v → v = n) :
    ∀ {xs : List (Src Nat)} {ns vs : List Nat}, xs.mapM (lit K) = some ns → xs.mapM (s.val env) = some vs → vs = ns
  | [], _, _, hl, hv => by simp_all
  | x :: xs, ns, vs, hl, hv => by
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at hl hv
    obtain ⟨n, hn, ns', hns, rfl⟩ := hl
    obtain ⟨v, hv, vs', hvs, rfl⟩ := hv
    rw [lit_val hf hn hv, lits_val hf hns hvs]

/-- A step keeps each register `mapsAt` fixes at its value wherever it holds one. -/
private theorem fix_step {as : List Nat} (h : mapsAt C as d)
    (hf : ∀ r n, C.lookup r = some n → ∀ v, s.regs r = some v → v = n) {x : StepOut Loc}
    (hv : Valid ((ℓ.prog d).env t) s x s') :
    ∀ r n, C.lookup r = some n → ∀ v, s'.regs r = some v → v = n := by
  by_cases hs : s'.fault = false
  swap
  · rw [fault_state hv (by simpa using hs)]; exact hf
  obtain ⟨-, g, i, hc, facts⟩ := stepFacts hv
  intro r n hk v hr
  by_cases hw : r ∈ Instr.dsts i
  swap
  · rw [facts.regs hs r hw] at hr
    exact hf r n hk v hr
  have hl := List.all_eq_true.mp (Bool.and_eq_true _ _ ▸ h).2 _ (List.mem_of_getElem? hc)
  simp only [Bool.and_eq_true, List.all_eq_true] at hl
  have hfv := hl.1 r hw
  rw [hk] at hfv
  simp only [Option.all_some, beq_iff_eq] at hfv
  cases i <;> simp only [fixedValue, reduceCtorEq] at hfv
  rename_i o d xs
  simp only [Instr.dsts, List.mem_singleton] at hw
  subst hw
  simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hfv
  obtain ⟨ns, hns, _, hg, rfl⟩ := hfv
  unfold Valid at hv
  rw [hc] at hv
  rcases post_of_step hv with ⟨-, c, hstep⟩ | ⟨-, -, rfl⟩
  · simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hstep
    obtain ⟨vs, hvs, _, hgv, -, rfl⟩ := hstep
    have hu : o.unspec ns = none := by
      by_contra hn
      simp [hn] at hg
    rw [lits_val hf hns hvs] at hgv
    simp only [TState.adv, TState.set, ite_true, Option.some.injEq] at hr
    subst hr
    simp only [Option.guard_eq_some', AluOp.gives, hu, beq_iff_eq] at hgv
    exact hgv.2
  · exact hf r _ hk v hr

/-- On a run, each register `mapsAt` fixes holds its value wherever it holds one. -/
private theorem fix_run {as : List Nat} (h : mapsAt C as d) :
    ∀ {rs : List (StepOut Loc)} {s₀ s : TState Nat},
      (∀ r n, C.lookup r = some n → ∀ v, s₀.regs r = some v → v = n) →
      Run ((ℓ.prog d).env t) s₀ rs s →
        ∀ r n, C.lookup r = some n → ∀ v, s.regs r = some v → v = n
  | [], _, _, hf, hr => by cases hr; exact hf
  | _ :: _, _, _, hf, ⟨_, hv, hr⟩ => fix_run h (fix_step h hf hv) hr

/-- A fixed operand on a run from launch. This is a statement about
the value when present. It does not assert that the register was set. -/
theorem literal {as : List Nat} {rs : List (StepOut Loc)} (h : mapsAt C as d)
    (hr : Run ((ℓ.prog d).env t) ((ℓ.prog d).env t).start rs s)
    {x : Src Nat} {n v} (fixed : lit (C.lookup ·) x = some n)
    (present : s.val ((ℓ.prog d).env t) x = some v) : v = n := by
  refine lit_val (fix_run h ?_ hr) fixed present
  intro r n hk v hv
  have hs := List.all_eq_true.mp (Bool.and_eq_true _ _ ▸ h).1 r
  simp only [List.mem_range, beq_iff_eq] at hs
  have : ¬ r < d.sregs.length := fun lt => by simp [hs lt] at hk
  simp [Env.start, KLaunch.prog, KLaunch.env, threadEnv, List.getElem?_eq_none (Nat.le_of_not_lt this)] at hv

/-- Two lanes at the same named barrier take the same count. The
same constant table as for map operands suffices. -/
theorem barriers {as : List Nat} (h : mapsAt C as d)
    (forms : d.body.all fun p => match p.2 with
      | .bar _ x f => (lit (C.lookup ·) x).isSome && (f matches .sync | .arrive)
      | _ => true) :
    Counts (ℓ.prog d) ∧ Syncs (ℓ.prog d) := by
  constructor
  · intro t u j g b x f _ line s z rs us _ _ _ r r' _ _ a a' hv hv'
    have test := List.all_eq_true.mp forms _ (List.mem_of_getElem? line)
    obtain ⟨n,eq⟩ := Option.isSome_iff_exists.mp ((Bool.and_eq_true _ _).mp test).1
    rw [literal h r eq hv,literal h r' eq hv']
  intro t g b x f mem
  have test := List.all_eq_true.mp forms _ mem
  cases f <;> first | exact .inl rfl | exact .inr rfl | simp at test

/-- **A launch reads no map in memory** (`Exist.PlacedMaps`) where its decoded body passes `mapsAt` at addresses where
the launch places maps. -/
theorem of_mapsAt {as : List Nat} (h : mapsAt C as d) (hl : ∀ n ∈ as, (ℓ.maps.lookup n).isSome) :
    PlacedMaps (ℓ.prog d) := by
  have hb := (Bool.and_eq_true _ _ ▸ h).2
  refine ⟨fun t g a b hm => by simpa using List.all_eq_true.mp hb _ hm, fun t rs s r z hr hv => ?_⟩
  refine fun u hu => unit_no_map hv (fun g dw sw dst src sz mb cm gg he => ?_) hu
  have hc := List.all_eq_true.mp hb _ (List.mem_of_getElem? he)
  simp only [Bool.and_eq_true, Bool.or_eq_true] at hc
  rcases hc.2 with hc | hc
  · exact .inl (by cases sz <;> simp_all)
  cases hn : lit (C.lookup ·) (if sw = .sp .global then src else dst) with
  | none => simp [hn] at hc
  | some n =>
    simp only [hn, Option.any_some, List.contains_iff_mem] at hc
    exact .inr fun v hv' => literal h hr hn hv' ▸ hl n hc

end Fixed

#print axioms of_mapsAt

end Lachesis.Exist.PlacedMaps

namespace Lachesis.Realizable

open Front

variable {d : KDecoded}

/-- A safe one-dimensional launch (`KLaunch.line`) of a checked kernel
whose CTA barriers name literal counts and reduce nothing, and which makes no tensor copy and copies no map, has a complete
execution. -/
theorem of_safe {text : String} (hd : decodeKernelText text = .ok d) {G B D : Nat} {args : List Nat}
    {allocs : List Alloc} (hs : ((KLaunch.line G B D args allocs).prog d).Safe)
    {code sr ps} (hb : checkText text code sr ps = true)
    (hi : code.all fun p => match p.2 with | .bar _ x f => (x matches .imm _) && (f matches .sync | .arrive) | _ => true)
    (hm : code.all (fun p => match p.2 with | .cpBulk _ _ _ _ (.bytes _) .. => true | .cpBulk .. | .cpFenceProxy .. => false | _ => true) :=
      by rfl) :
    Realizable ((KLaunch.line G B D args allocs).prog d) := by
  have hI := KDecoded.is_of hb hd
  have hm : d.body.all (fun p => match p.2 with | .cpBulk _ _ _ _ (.bytes _) .. => true | .cpBulk .. | .cpFenceProxy .. => false | _ => true) :=
    by rwa [hI.body]
  refine Exist.realizable_of_safe (Exist.fit_of_decoded hd rfl hI.peers
    (Exist.counts_of_immediate ?_) (Exist.syncs_of_immediate ?_) (by simp [Elements,KLaunch.line])
    (Exist.PlacedMaps.of_mapsAt (C := []) (as := []) ?_ (by simp))) hs
  · rwa [hI.body]
  · rwa [hI.body]
  · simp only [Exist.PlacedMaps.mapsAt, List.all_eq_true, Bool.and_eq_true]
    refine ⟨by simp, fun p hp => ⟨by simp, ?_⟩⟩
    have := List.all_eq_true.mp hm p hp
    split at this <;> simp_all

#print axioms of_safe

end Lachesis.Realizable
