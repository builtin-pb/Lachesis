import Proofs.Exist.Launches
import Proofs.Exist.Decoded
import Proofs.Kit.Realizable
import Proofs.Kit.ReduceTotal
import Proofs.Kit.Sym

/-!
# A safe program of several launches of decoded kernels has a complete run

What `Launches.realizable_of_safe` asks of each launch is read off its kernel's decoded body (`checks`) and the host's
contract, but for one thing (`Launches.realizable`): which tensor map a copy names. A kernel may pick its map by a number
that its threads were told, so that is asked of a thread's next line after an admitted execution only.
-/

namespace Lachesis.Front

open Exist (NamesPlaced PlacedAt)

/-- Each line but an unguarded `exit` or `trap` is followed by a line of the code, each branch goes to one, no line copies
a tensor map, and each reduction has a result (`Reduction.fits`). -/
def stops (body : List (Guard Reg × Instr Reg)) : Bool :=
  body.zipIdx.all fun ((g, i), pc) =>
    (g.isNone && (i matches .exit | .trap) || pc + 1 < body.length) && match i with
      | .bra t => t < body.length
      | .brx _ ts => ts.all (· < body.length)
      | .cpFenceProxy .. => false
      | .multimem k _ _ (.ldReduce _ o _) => o.fits k
      | _ => true

theorem _root_.Lachesis.Env.ends {L : Type} [DecidableEq L] {e : Env Reg L} (h : stops e.code) (start : e.entry < e.code.length) :
    e.Ends := by
  refine ⟨start, fun s r z hv => ?_⟩
  obtain ⟨g, i, line, facts⟩ := _root_.Lachesis.Warp.stepFacts hv
  have here := List.all_eq_true.mp h ((g, i), s.pc) (List.mk_mem_zipIdx_iff_getElem?.mpr line)
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at here
  obtain ⟨next, own⟩ := here
  have valid := hv
  unfold Valid at hv
  rw [line] at hv
  rcases post_of_step hv with ⟨on_, told, pick, hs⟩ | ⟨off, -, rfl⟩
  swap
  · refine .inl (next.resolve_left fun h => ?_)
    obtain rfl := Option.isNone_iff_eq_none.mp h.1
    cases off
  by_cases hf : r.fails = true
  · have loud : i.quiet = false := Bool.eq_false_iff.mpr fun q => by cases (valid.quiet line q).symm.trans hf
    cases hw : Sym.writes i with
    | some ds =>
      have next := next.resolve_left fun h => by cases i <;> simp_all [Sym.writes]
      rcases Sym.step_frame hw hs with fr | ⟨hh, -, -⟩
      · exact .inl (fr.1 ▸ next)
      · exact .inr (.inr ⟨hf, g, i, line, hh⟩)
    | none =>
      cases i <;> first | (cases loud; done) | (cases hw; done) | (cases own; done) | skip
      rename_i idx ts
      left
      have next := next.resolve_left (by simp)
      simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨v, -, -, rfl⟩ := hs
      dsimp only
      rw [List.getD_eq_getElem?_getD]
      cases hj : ts[if v % 2 ^ 32 < ts.length then v % 2 ^ 32 else pick.num 0]? with
      | none => simpa using next
      | some t => exact of_decide_eq_true (List.all_eq_true.mp own t (List.mem_of_getElem? hj))
  · have pc := facts.pc (Bool.eq_false_iff.mpr hf)
    unfold _root_.Lachesis.Warp.nextPc at pc
    rw [on_] at pc
    cases i <;> first
      | exact .inl (Option.some.inj pc ▸ next.resolve_left (by simp))
      | exact .inl (Option.some.inj pc ▸ of_decide_eq_true own)
      | (cases hs; exact .inr (.inl (by simp)))
      | (cases hs; done)
      | (obtain ⟨v, -, hv⟩ := Option.bind_eq_some_iff.mp pc
         exact .inl (of_decide_eq_true (List.all_eq_true.mp own _ (List.mem_of_getElem? hv))))

open Exist.PlacedMaps (lit fixedValue)

/-- The registers that a body's CTA barriers take their numbers of threads from. -/
def waits (body : List (Guard Reg × Instr Reg)) : List Reg :=
  body.filterMap fun p => match p.2 with | .bar _ (.reg r) _ => some r | _ => none

/-- What the literal computations of a body leave in these registers. -/
def numbers (rs : List Reg) (body : List (Guard Reg × Instr Reg)) : List (Reg × Nat) :=
  body.filterMap fun p => match p.2 with
    | .alu _ r _ => if rs.contains r then (fixedValue (fun _ => none) p.2).map (r, ·) else none
    | _ => none

/-- Each line that writes one of the registers writes there the number that `K` lists. -/
def fixes (rs : List Reg) (K : List (Reg × Nat)) (body : List (Guard Reg × Instr Reg)) : Bool :=
  body.all fun p => (Instr.dsts p.2).all fun r => !rs.contains r ||
    match fixedValue (fun _ => none) p.2 with | some n => K.lookup r == some n | none => false

/-- Each CTA barrier is a wait or an arrival, for a literal's number of threads or a register's that is not the launch's,
one of the first `n`. -/
def barred (n : Nat) (body : List (Guard Reg × Instr Reg)) : Bool :=
  body.all fun p => match p.2 with
    | .bar _ x f => (f matches .sync | .arrive) && match x with | .imm _ => true | .reg r => n ≤ r | _ => false
    | _ => true

/-- What is checked of a decoded body: its lines go on (`stops`), and each of its CTA barriers is a wait or an arrival
for a number that the text fixes. -/
def checks (d : KDecoded) : Bool :=
  stops d.body && !d.body.isEmpty && barred d.sregs.length d.body && fixes (waits d.body) (numbers (waits d.body) d.body) d.body

variable {ℓ : KLaunch} {d : KDecoded} {g : Launched}

open private lits_val from Proofs.Kit.Realizable in
private theorem literal_run {r : Reg} {n : Nat} (sreg : g.d.sregs.length ≤ r)
    (h : ∀ p ∈ g.d.body, r ∈ Instr.dsts p.2 → fixedValue (fun _ => none) p.2 = some n) {t rs s} :
    Run ((Launches.own g).env t) ((Launches.own g).env t).start rs s → ∀ v, s.regs r = some v → v = n := by
  induction rs using List.reverseRecOn generalizing s with
  | nil =>
    rintro rfl v hv
    simp [Env.start, Launches.own, KLaunch.env, threadEnv, List.getElem?_eq_none sreg] at hv
  | append_singleton rs x ih =>
    intro run v hv
    obtain ⟨u, hu, step⟩ := run.last
    obtain ⟨g, i, line, facts⟩ := _root_.Lachesis.Warp.stepFacts step
    by_cases hw : r ∈ Instr.dsts i
    swap
    · exact ih hu v (facts.regs r hw ▸ hv)
    have fixed := h _ (List.mem_of_getElem? line) hw
    cases i <;> simp only [fixedValue, reduceCtorEq] at fixed
    rename_i o c xs
    obtain rfl := List.mem_singleton.mp hw
    simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at fixed
    obtain ⟨ns, hns, _, hg, rfl⟩ := fixed
    unfold Valid at step
    rw [line] at step
    rcases post_of_step step with ⟨-, told, pick, hs⟩ | ⟨-, -, rfl⟩
    swap
    · exact ih hu v hv
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq,
      Prod.mk.injEq] at hs
    obtain ⟨vs, hvs, _, hgv, -, rfl⟩ := hs
    rw [lits_val (fun _ _ h => by cases h) hns hvs] at hgv
    have hu : o.unspec ns = none := by
      by_contra hn
      simp [hn] at hg
    simp only [TState.adv, TState.set, ite_true, Option.some.injEq] at hv
    subst hv
    simp only [Option.guard_eq_some', AluOp.gives, hu, beq_iff_eq] at hgv
    exact hgv.2

/-- The waits of a checked kernel's threads at one barrier are for one number. -/
theorem counts_of_checks (h : checks g.d) : Exist.Counts (Launches.own g) := by
  simp only [checks, Bool.and_eq_true] at h
  intro t u j gd b x f _ line s z rs us _ hj hz hs hu _ _ a a' ha ha'
  have mem := List.mem_of_getElem? line
  have here := List.all_eq_true.mp h.1.2 _ mem
  simp only [Bool.and_eq_true] at here
  cases x with
  | imm n => exact congrArg (· % 2 ^ 32) ((Option.some.inj ha).symm.trans (Option.some.inj ha'))
  | shared | disp => cases here.2
  | reg r =>
    have sreg := of_decide_eq_true here.2
    have wait : (waits g.d.body).contains r = true :=
      List.contains_iff_mem.mpr (List.mem_filterMap.mpr ⟨(gd, .bar b (.reg r) f), mem, rfl⟩)
    have all (p) (hp : p ∈ g.d.body) (hr : r ∈ Instr.dsts p.2) : fixedValue (fun _ => none) p.2 =
        some (((numbers (waits g.d.body) g.d.body).lookup r).getD 0) := by
      have h := List.all_eq_true.mp (List.all_eq_true.mp h.2 p hp) r hr
      rw [wait] at h
      cases hv : fixedValue (fun _ => none) p.2 with
      | none => simp [hv] at h
      | some n => simp [hv] at h; simp [h]
    rw [literal_run sreg all hs a ha, literal_run sreg all hu a' ha']

theorem syncs_of_checks (h : checks g.d) : Exist.Syncs (g.ℓ.prog g.d) := by
  simp only [checks, Bool.and_eq_true] at h
  intro t g b n f line
  have here := List.all_eq_true.mp h.1.2 _ line
  simp only [Bool.and_eq_true] at here
  cases f <;> first | exact .inl rfl | exact .inr rfl | cases here.1

/-! ## The theorem -/

/-- A launch with multimem addresses is as fit as without, if the reductions that its kernel asks for have results. -/
theorem basis_own (fit : Exist.Basis (g.ℓ.prog g.d)) (counts : Exist.Counts (Launches.own g))
    (sums : ∀ p ∈ g.d.body, ∀ k m a sem o d, p.2 = .multimem k m a (.ldReduce sem o d) → o.fits k = true) :
    Exist.Basis (Launches.own g) := by
  have row {t s r z} (h : Valid ((Launches.own g).env t) s r z) : Valid ((g.ℓ.prog g.d).env t) s r z ∨
      r.unit = [] ∧ ∀ a, Ev.acc a ∈ r.own.flatten → Exist.Uniform (g.ℓ.prog g.d) a.fp ∧ a.fp.Nodup := by
    refine (Valid.lone h).imp_right ?_
    rintro ⟨_, _, _, _, _, _, _, -, h⟩
    obtain ⟨nil, rows⟩ := multimem_rows h
    refine ⟨nil, fun a ha => ?_⟩
    obtain ⟨f, hf, n, row⟩ := rows a ha
    obtain ⟨j, b, -, names⟩ := Launches.own_multi hf
    refine ⟨⟨8, fun l hl => ?_⟩, ?_⟩
    · obtain ⟨_, _, he⟩ := mapM_mem row l hl
      obtain ⟨rfl, -⟩ := names _ _ _ he
      rfl
    · have at_ (i) (hi : i < a.fp.length) : a.fp[i]? = some (.heap j (n + i - b)) ∧ b ≤ n + i := by
        have he := (mapM_getElem? row).2 i
        rw [List.getElem?_range (by simpa [(mapM_getElem? row).1] using hi), List.getElem?_eq_getElem hi] at he
        obtain ⟨eq, le⟩ := names _ _ _ he
        exact ⟨by rw [List.getElem?_eq_getElem hi, eq], le⟩
      refine List.nodup_iff_getElem?_ne_getElem?.mpr fun i i' lt len eq => ?_
      rw [(at_ i (lt.trans len)).1, (at_ i' len).1] at eq
      have := (at_ i (lt.trans len)).2
      have := (at_ i' len).2
      have := (Loc.heap.inj (Option.some.inj eq)).2
      omega
  exact { fit with
    counts := counts
    widths := fun t s r z h => (row h).elim (fit.widths t s r z) fun ⟨nil, h⟩ => ⟨fun a ha _ => (h a ha).1, fun _ a ha => by simp [nil] at ha⟩
    nodup := fun t s r z h => (row h).elim (fit.nodup t s r z) fun ⟨nil, h⟩ => ⟨fun a ha _ => (h a ha).2, fun _ a ha => by simp [nil] at ha⟩
    multi := fun t f hf al n l h => by
      obtain ⟨j, b, -, names⟩ := Launches.own_multi hf
      obtain ⟨rfl, -⟩ := names _ _ _ h
      rfl
    reduces := fun t _ g k m a sem o d line xs ne small => Reduction.exists_gives (sums _ line k m a sem o d rfl) ne small }

/-- **A launch of a checked kernel that its host admits is alone.** -/
theorem Launches.Alone.of_decoded {text : String} (hd : decodeKernelText text (dependent := true) = .ok g.d)
    (admits : g.ℓ.Admits g.d) (check : checks g.d) (elements : Realizable.Elements g.ℓ)
    (memory : ∀ i j, i < g.ℓ.allocs.length → j < g.ℓ.allocs.length → g.memory i = g.memory j → i = j) : Launches.Alone g := by
  have plain : Exist.Counts (g.ℓ.prog g.d) := Launches.own_plain (g := { g with multi := [] }) rfl ▸ counts_of_checks (g := { g with multi := [] }) check
  have fit := Exist.basis_of_tiled (.of_text hd) admits.tiles admits.even plain (syncs_of_checks check) elements
  have counts := counts_of_checks check
  simp only [checks, Bool.and_eq_true] at check
  have ne : g.d.body ≠ [] := by simpa using check.1.1.2
  refine ⟨basis_own fit counts fun p hp k m a sem o d e => ?_, fun t => Env.ends (e := (Launches.own g).env t) check.1.1.1 (List.length_pos_iff.mpr ne), memory⟩
  obtain ⟨pc, line⟩ := List.getElem?_of_mem hp
  have h := List.all_eq_true.mp check.1.1.1 (p, pc) (List.mk_mem_zipIdx_iff_getElem?.mpr line)
  obtain ⟨_, _⟩ := p
  cases e
  exact (Bool.and_eq_true_iff.mp h).2

namespace Launches

variable {S : Launches}

/-- **A safe program of several launches has a complete run**, for launches that a host can make (`admits`) of kernels
whose decoded bodies pass a check (`check`). Of each launch it asks:
* `elements`: its tensor maps' elements are of at most 16 bytes;
* `memory`: it names each memory through one allocation.

And of the program's executions one thing (`named`), which a kernel that picks its map by a number told needs: after any
admitted execution of runs that the threads have, a thread's step at a tensor copy names a map its launch places. -/
theorem realizable {ds : List KDecoded} (admits : S.Admits ds)
    (decoded : ∀ d ∈ ds, ∃ text, decodeKernelText text (dependent := true) = .ok d) (check : ∀ d ∈ ds, checks d)
    (elements : ∀ g ∈ S.launches, Realizable.Elements g.ℓ)
    (memory : ∀ g ∈ S.launches, ∀ i j, i < g.ℓ.allocs.length → j < g.ℓ.allocs.length → g.memory i = g.memory j → i = j)
    (named : ∀ runs, S.prog.Runs runs → ∀ (E : Type) (G : Exec (ids (Thread S) (Nat × Nat) (Nat × Nat) (Option Nat × Loc) S.host) E),
      S.prog.Executes runs G → G.Admitted → ∀ (t : Thread S) (s : TState Reg) (r : StepOut (Option Nat × Loc)) (z : TState Reg),
        Run (S.prog.env t) (S.prog.env t).start (runs t) s → Valid (S.prog.env t) s r z → ∀ g dw sw dst src sz mb cm two n,
          S.launches[t.1].d.body[s.pc]? = some (g, .cpBulk dw sw dst src sz mb cm two) → (∀ k, sz ≠ .bytes k) →
          g.eval (S.prog.env t) s = some true →
          s.val (S.prog.env t) (if sw = .sp .global then src else dst) = some n → (S.launches[t.1].ℓ.maps.lookup n).isSome)
    (safe : S.prog.Safe) : Realizable S.prog := by
  have at_ (k : Fin S.launches.length) : S.launches[k] ∈ S.launches := List.getElem_mem _
  refine realizable_of_safe admits (fun k => ?_) (fun runs hr E G hx ha t s run => ?_) safe
  · obtain ⟨hd, ha, -⟩ := admits.2.1 _ (at_ k)
    obtain ⟨text, hd'⟩ := decoded _ hd
    exact .of_decoded hd' ha (check _ hd) (elements _ (at_ k)) (memory _ (at_ k))
  -- a line of the thread's that is neither its start nor what follows it is the body's
  have code : (S.prog.env t).code = (late S.launches[t.1] ((own S.launches[t.1]).env t.2)).code := by
    rw [env_own t]; rfl
  have tmap : (S.prog.env t).tmap = (S.launches[t.1].ℓ.maps.lookup ·) := by
    rw [env_own t]; unfold late; split <;> rfl
  have body {x} (line : (S.prog.env t).code[s.pc]? = some x) (h1 : x ≠ (none, .asyncWait .start))
      (h2 : ∀ n, x ≠ (none, .bra n)) : S.launches[t.1].d.body[s.pc]? = some x := by
    rw [code] at line
    unfold late at line
    split at line
    · exact line
    by_cases lt : s.pc < S.launches[t.1].d.body.length
    · exact (List.getElem?_append_left lt).symm.trans line
    · have line := (List.getElem?_append_right (not_lt.mp lt)).symm.trans line
      rcases List.mem_cons.mp (List.mem_of_getElem? line) with rfl | m
      · exact (h1 rfl).elim
      · exact (h2 _ (List.mem_singleton.mp m)).elim
  refine ⟨fun g a b line => ?_, fun r z hv u hu => Realizable.unit_no_map hv (fun g dw sw dst src sz mb cm two line => ?_) hu⟩
  · have goes := check _ (admits.2.1 _ (at_ t.1)).1
    simp only [checks, Bool.and_eq_true] at goes
    have := List.all_eq_true.mp goes.1.1.1 _ (List.mk_mem_zipIdx_iff_getElem?.mpr (body line (by simp) (by simp)))
    simp at this
  · have hv' := hv
    unfold Valid at hv'
    rw [line] at hv'
    rcases post_of_step hv' with ⟨on_, -⟩ | ⟨-, rfl, -⟩
    swap
    · cases hu
    have go (h : ∀ k, sz ≠ .bytes k) (n) (hn : s.val (S.prog.env t) (if sw = .sp .global then src else dst) = some n) :
        ((S.prog.env t).tmap n).isSome := by
      rw [tmap]
      exact named runs hr E G hx ha t s r z run hv g dw sw dst src sz mb cm two n (body line (by simp) (by simp)) h on_ hn
    cases sz with
    | bytes k => exact .inl rfl
    | tile | im2col => exact .inr (go fun k => by simp)

#print axioms realizable

end Launches

end Lachesis.Front
