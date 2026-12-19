import Tests.LoadBuffering
import Proofs.Kit.Walk
import Proofs.Kit.Events
import Proofs.Kit.FaultReach

/-!
# Production kernels' shapes and D-UB's trap clause

Extracts of production kernels studied and programs on which D-UB's rule (`Prog.Past`: effects issued past a failure
count, but none past a trap the thread executes) and its plausible wrong readings differ. D-UB's verdicts are decided in
Lean; each wrong reading's is argued below. A verdict of undefinedness rests on a run the search finds and the proved check
(`Cert.undefined_of_failure`, `Cert.not_safe`), as in `Tests/LoadBuffering.lean`.

* `assert_scatter`: `sgl-store-kvcache`'s shape (lines 58–135,
  `litmus/memory/lb-load-index-assert-trap-before-scatter`). A token's cache index is loaded, asserted in range
  (`__assertfail`, a `trap`) and used as the store address. Past their traps, the two threads' stores would supply each
  other's index; a trap aborts its thread (S:46393–46405), so the program is not undefined: no ordinary run fails
  (`Ordinary.assert_scatter_ordinary`) and nothing follows a trap a thread executes. Read without the trap clause, D-UB
  judges it undefined by a fault cycle through the two traps.
* `unchecked_scatter`: the same program without the assertion (`vllm-reshape-and-cache-flash`'s shape before its edit
  E-bound-store, the index bounded only below). The two self-justifying indices need no failure: an ordinary run
  races (D-NTA).
* `unset_guard`: a trap whose guard was never written is no trap the thread executes, so the store past it counts and
  the program is undefined (`litmus/memory/lb-relaxed-gpu-load-skips-trap-guard-before-store`). A reading stopping a
  thread at every `trap` line judges it clean.
* `constant_misaligned`: past a line no state steps, here a store at a constant misaligned address, a thread falls
  through to the next line, so the publication after the join counts and the program is undefined
  (`litmus/memory/lb-relaxed-gpu-branch-over-constant-misaligned-store-then-publish`). A reading taking only successors
  some step of the line takes judges it clean.
* `LoadBuffering.arm2`, the B300's witness, stays undefined: effects past every other failure still count.
-/

namespace Lachesis.ProductionCycles

open Runner

private def assertScatterText :=
  include_str "../../litmus/memory/lb-load-index-assert-trap-before-scatter.litmus"
private def uncheckedScatterText :=
  include_str "../../litmus/memory/lb-load-index-unchecked-scatter.litmus"
private def unsetGuardText :=
  include_str "../../litmus/memory/lb-relaxed-gpu-load-skips-trap-guard-before-store.litmus"
private def constantMisalignedText :=
  include_str "../../litmus/memory/lb-relaxed-gpu-branch-over-constant-misaligned-store-then-publish.litmus"

def assertScatter : Test := (testOf assertScatterText).toOption.get (by native_decide)
/-- The launch with every byte, no run needed (`Runner.Test.root`). -/
def assertScatterRoot := assertScatter.root
/-- The assert-guarded scatter's program. -/
def assertScatterProg := assertScatterRoot.prog assertScatter.R.d

def uncheckedScatter : Test := (testOf uncheckedScatterText).toOption.get (by native_decide)
def uncheckedScatterRun := ((uncheckedScatter.sample "race").get (by native_decide)).2
/-- The unchecked scatter's program, as the search launches it. -/
def uncheckedScatterProg := uncheckedScatterRun.prog uncheckedScatter.R.d

/-- **Without the assertion no failure is needed**: an ordinary run of the self-justifying indices races. -/
theorem unchecked_scatter : ¬uncheckedScatterProg.Safe :=
  Cert.not_safe uncheckedScatterRun.witness .wrong (by native_decide)

def unsetGuard : Test := (testOf unsetGuardText).toOption.get (by native_decide)
def unsetGuardRun := (unsetGuard.sample "undefined").get (by native_decide)
/-- The program whose trap guard is unwritten where the load reads 1, as the search launches it. -/
def unsetGuardProg := unsetGuardRun.2.prog unsetGuard.R.d

/-- **A trap whose guard was never written is not executed**: past the failure at its guard, the store of 1 to `y`
counts, and T1 copies it to the `x` that sent T0 there. -/
theorem unset_guard : unsetGuardProg.Undefined := unsetGuard.certified unsetGuardRun (by native_decide)

def constantMisaligned : Test := (testOf constantMisalignedText).toOption.get (by native_decide)
def constantMisalignedRun := (constantMisaligned.sample "undefined").get (by native_decide)
/-- The program branching to a store at a constant misaligned address, as the search launches it. -/
def constantMisalignedProg := constantMisalignedRun.2.prog constantMisaligned.R.d

/-- **Past a line no state steps, a thread falls through**: the publication after the join supplies the odd `x` that
reaches the misaligned store. -/
theorem constant_misaligned : constantMisalignedProg.Undefined :=
  constantMisaligned.certified constantMisalignedRun (by native_decide)

/-! ## No ordinary run of the assert-guarded scatter fails

All writes are numbers, so each loaded byte is a number. Replaying the deterministic suffix for each byte shows that
index 0 runs to exit and that a store's bytes are never an index byte. So both loads read the initial 0 and no thread
reaches its trap in an ordinary run; past its trap a thread issues nothing. -/

namespace Ordinary

set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000

open Replay

abbrev T := RTh assertScatterRoot
abbrev L := RLoc assertScatterRoot
abbrev S := TState Front.Reg
abbrev Rec := StepOut L

private def e (t : T) := assertScatterProg.env t
private def var (t : T) : String := if t.val = 0 then "L0" else "L1"
private def addr (t : T) := ((assertScatter.R.V.vars.find? (·.name == var t)).map (·.base)).getD 0
private def byte (t : T) :=
  assertScatterRoot.loc ((Runner.locsOf assertScatter.R.d 400 (Runner.domOf assertScatter)).idxOf (.byte (var t) none 0))
private def ld (t : T) (v : Val) : Ev L := .acc ⟨[byte t],.read .weak .ret v⟩

private def dst (t : T) := match (e t).code[(e t).start.pc]? with
  | some (_,.ld _ _ _ [d] _) => d
  | _ => 0

private theorem code : ∀ t, (e t).code[(e t).start.pc]? =
    some (none,.ld .weak (.sp .global) 1 [dst t] (.imm (addr t))) := by native_decide

private theorem bytes : ∀ t, (e t).bytes (.sp .global) 1 1 (addr t) = some [byte t] := by native_decide

private def plain : Ev L → Bool
  | .acc ⟨_,.write ..⟩ | .exit => true
  | .acc ⟨fp,.read _ .ret _⟩ => fp.all fun l => assertScatterProg.space l == .global
  | _ => false

private def simple (t : T) (g : Guard Front.Reg) (i : Instr Front.Reg) : Bool :=
  match i with
  | .ld .. => decide (∃ u : T, (g,i) = (none,.ld .weak (.sp .global) 1 [dst u] (.imm (addr u))) ∧
      (e t).bytes (.sp .global) 1 1 (addr u) = some [byte u])
  | .st .. | .alu .. | .bra .. | .trap | .exit => true
  | _ => false

private theorem plain_step {t : T} {s z : S} {r : Rec} (h : Valid (e t) s r z) :
    r.unit = [] ∧ ∀ x ∈ r.own.flatten, plain x := by
  have body : ∀ t, ((e t).code.all fun x => simple t x.1 x.2) = true := by native_decide
  have hv₀ := h
  unfold Valid at h
  split at h
  next g i hc =>
    have hi := List.all_eq_true.mp (body t) _ (List.mem_of_getElem? hc)
    change simple t g i = true at hi
    rcases post_of_step h with ⟨_,c,hv⟩ | ⟨_,rfl,_⟩
    · cases i <;> try contradiction
      case ld =>
        simp only [simple,decide_eq_true_eq] at hi
        obtain ⟨u,hi,hu⟩ := hi
        rw [hi] at hc
        obtain ⟨fp,v,n,rfl,hfp,_⟩ := valid_ld hc hv₀
        have : fp = [byte u] := Option.some.inj (hfp.symm.trans hu)
        simp [plain,this,show ∀ u, assertScatterProg.space (byte u) = .global by native_decide]
      case st =>
        simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
        obtain ⟨_,_,_,_,_,_,h⟩ := hv
        cases h
        simp [plain]; rintro _ _ _ _ rfl; rfl
      case alu =>
        simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv
        obtain ⟨_,_,_,_,h⟩ := hv
        cases h
        simp
      case bra => cases hv; simp
      case exit => cases hv; simp [plain]
    · simp
  next => contradiction

private theorem plain_run {t : T} {s z : S} {rs : List Rec} (h : Run (e t) s rs z) :
    ∀ r ∈ rs, r.unit = [] ∧ ∀ x ∈ r.own.flatten, plain x := by
  induction rs generalizing s with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨u,hv,hr⟩ := h
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact plain_step hv
    · exact ih hr q hq

/-- Every record of `rs` has no unit work and only plain events. -/
private def Plain (rs : T → List Rec) : Prop := ∀ t, ∀ r ∈ rs t, r.unit = [] ∧ ∀ x ∈ r.own.flatten, plain x

variable {E : Type} {rs : T → List Rec} {G : Exec (ids T Nat Nat L) E}

private theorem plain_runs (hr : assertScatterProg.Runs rs) : Plain rs :=
  fun t => plain_run (t := t) (hr.1 t).choose_spec

private theorem all_plain (ok : Plain rs) (hx : assertScatterProg.Executes rs G) (w : E) :
    (∃ l, G.ev w = .init l (assertScatterProg.init l)) ∨
    ∃ t i k x, G.ev w = .own t (t,i) k x ∧ plain x := by
  obtain ⟨name,_,_,hn,_⟩ := hx
  rcases Prog.name_cases hn (fun t _ r h => (ok t r (List.mem_of_getElem? h)).1) w with
    ⟨l,_,hv⟩ | ⟨t,i,k,j,x,_,h,hv⟩
  · exact .inl ⟨_,hv⟩
  simp only [ownAt,Option.bind_eq_some_iff] at h
  obtain ⟨r,hr,es,hs,hj⟩ := h
  exact .inr ⟨t,i,k,x,hv,(ok t r (List.mem_of_getElem? hr)).2 x
    (List.mem_flatten.mpr ⟨es,List.mem_of_getElem? hs,List.mem_of_getElem? hj⟩)⟩

private theorem numbers (ok : Plain rs) (hx : assertScatterProg.Executes rs G) (w : E) :
    (∀ l, G.In w l → assertScatterProg.space l = .global ∨ assertScatterProg.space l = .shared →
      (G.wv w).obj = false) ∧ (G.wv w).owed = false := by
  rcases all_plain ok hx w with ⟨l,he⟩ | ⟨t,i,k,x,he,hp⟩
  · have hi : ∀ l, ((assertScatterProg.space l = .global ∨ assertScatterProg.space l = .shared) →
        (assertScatterProg.init l).obj = false) ∧ (assertScatterProg.init l).owed = false := by native_decide
    rw [Exec.wv,he]
    refine ⟨fun q hq => ?_,(hi l).2⟩
    simp only [Exec.In,Exec.fp,he,List.mem_singleton] at hq
    exact hq ▸ (hi l).1
  unfold plain at hp
  split at hp <;> try contradiction
  all_goals rw [Exec.wv,Exec.acc?,he]; exact ⟨fun _ _ _ => rfl,rfl⟩

private theorem data (ok : Plain rs) (hx : assertScatterProg.Executes rs G) (ha : G.Admitted)
    {t : T} {v : Val} (h : ownAt rs t 0 0 0 = some (ld t v)) : ∃ x, v = .num x := by
  have hw := numbers ok hx
  obtain ⟨name,_,cov,ev,_⟩ := hx
  obtain ⟨r,pos⟩ := cov (.own t 0 0 0) (by simp [Prog.evAt,h])
  have read := Prog.ev_own ev pos h
  have hr' : G.Reads r := by rw [Exec.Reads,Exec.acc?,read]; rfl
  have hi : ¬G.IsInit r := by simp [Exec.IsInit,read]
  obtain ⟨n,hn⟩ := (ha.wf.rv_wf r hr').number (by
    intro w l rf
    obtain ⟨_,_,hl,hl'⟩ := ha.wf.rf_wf w l r rf
    apply (hw w).1 l hl
    have hq : l = byte t := by simpa [Exec.In,Exec.fp,read,ld,Ev.fp] using hl'
    exact .inl (hq.symm ▸ (show ∀ t, assertScatterProg.space (byte t) = .global by native_decide) t))
  have eq : G.rv r = v := by rw [Exec.rv,Exec.acc?,read]; rfl
  exact ⟨n,eq.symm.trans hn⟩

private def suffix (t : T) (n : Nat) := walk (e t) (((e t).start.set (dst t) n).adv) 9

/-- A suffix record: none, an exit, or the store (the seventh) on no index byte. -/
private def apart (i : Nat) (r : Rec) : Bool :=
  match r.own with
  | [] | [[.exit]] => true
  | [[.acc ⟨fp,.write .weak _⟩]] => i == 6 && fp.all fun l => decide (∀ u : T, l ≠ byte u)
  | _ => false

/-- Executable only after bounding the loaded byte; nothing assumed of its source. -/
private theorem suffixes : ∀ t (n : Fin 256),
    ((suffix t n).any fun (qs,ok) => qs.length ≤ 9 && (n.val != 0 || ok.isNone) &&
      qs.zipIdx.all fun (r,i) => apart i r) = true := by native_decide

private theorem suffix_of {t : T} {n : Nat} {xs : List Rec} {z : S}
    (hn : n < 256) (hr : Run (e t) (((e t).start.set (dst t) n).adv) xs z) :
    xs.length ≤ 9 ∧ (n = 0 → ¬Prog.NoStep (e t) z) ∧ ∀ i r, xs[i]? = some r → apart i r := by
  obtain ⟨⟨qs,ok⟩,hw,hp⟩ := (Option.any_eq_true _ _).mp (suffixes t ⟨n,hn⟩)
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, bne_iff_ne] at hp
  obtain ⟨pre,prog⟩ := walk_of hw hr
  refine ⟨pre.length_le.trans hp.1.1,?_,fun i r hi => ?_⟩
  · intro h no
    have empty := Option.isNone_iff_eq_none.mp (hp.1.2.resolve_left (not_not.mpr h))
    cases (empty.symm.trans (prog no).2)
  obtain ⟨l,rfl⟩ := pre
  have qi : (xs ++ l)[i]? = some r := by
    rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hi).choose,hi]
  exact List.all_eq_true.mp hp.2 (r,i) (mem_zipIdx_of_getElem? qi)

private theorem ready (t : T) : ¬Prog.NoStep (e t) (e t).start := by
  intro h
  apply h.2 ⟨[[ld t (.num 0)]],[]⟩ ((e t).start.set (dst t) 0).adv
  refine valid_of (c := [(.num 0, 0)]) (code t) rfl ?_
  simp [Instr.step,loadStep,Env.elems_one,TState.val,bytes,Loaded,ld]

private theorem trace (hr : assertScatterProg.Runs rs) (hx : assertScatterProg.Executes rs G) (ha : G.Admitted)
    {t : T} {z : S} (h : Run (e t) (e t).start (rs t) z) :
    (rs t).length ≤ 10 ∧
      ((rs t = [] ∧ ¬Prog.NoStep (e t) z) ∨
        ∃ n xs, rs t = ⟨[[ld t (.num n)]],[]⟩ :: xs ∧ (n = 0 → ¬Prog.NoStep (e t) z) ∧
          ∀ i r, xs[i]? = some r → apart i r) := by
  cases hs : rs t with
  | nil =>
    rw [hs] at h
    have hz : z = (e t).start := h
    exact ⟨by decide, .inl ⟨rfl,hz.symm ▸ ready t⟩⟩
  | cons r xs =>
    rw [hs] at h
    obtain ⟨u,hv,hg⟩ := h
    obtain ⟨fp,v,m,rfl,hfp,hl,rfl⟩ := valid_ld (code t) hv
    have eq := Option.some.inj (hfp.symm.trans (bytes t))
    subst fp
    obtain ⟨n,rfl⟩ := data (plain_runs hr) hx ha (t := t) (v := v) (by simp [ownAt,hs,ld])
    simp only [Loaded] at hl
    subst m
    obtain ⟨le,nz,steps⟩ := suffix_of (t := t) (Nat.mod_lt n (by decide : 0 < 256)) hg
    refine ⟨Nat.succ_le_succ le,.inr ⟨n,xs,rfl,fun hn => nz ?_,steps⟩⟩
    simp [hn]

private inductive Site (t : T) : Nat → Nat → Nat → Ev L → Prop
  | load (v : Nat) : Site t 0 0 0 (ld t (.num v))
  | store (fp : List L) (v : Nat) (apart : ∀ l ∈ fp, ∀ u : T, l ≠ byte u) :
      Site t 7 0 0 (.acc ⟨fp,.write .weak v⟩)
  | exit {i k j} : Site t i k j .exit

private theorem only {k j : Nat} {a x : Ev L}
    (h : (([[a]][k]?).bind (·[j]?)) = some x) : k = 0 ∧ j = 0 ∧ a = x := by
  cases k <;> cases j <;> simp_all

private theorem sites (hr : assertScatterProg.Runs rs) (hx : assertScatterProg.Executes rs G) (ha : G.Admitted)
    {t : T} {i k j : Nat} {x : Ev L} (h : ownAt rs t i k j = some x) : Site t i k j x := by
  rcases (trace hr hx ha (t := t) (hr.1 t).choose_spec).2 with ⟨he,-⟩ | ⟨n,xs,he,_,loc⟩
  · simp [ownAt,he] at h
  cases i with
  | zero =>
    simp only [ownAt,he,List.getElem?_cons_zero,Option.bind_some] at h
    obtain ⟨rfl,rfl,rfl⟩ := only h
    exact .load n
  | succ i =>
    unfold ownAt at h
    rw [he,List.getElem?_cons_succ] at h
    obtain ⟨r,hq,h⟩ := Option.bind_eq_some_iff.mp h
    have hm := loc i r hq
    unfold apart at hm
    split at hm
    next hz => simp [hz] at h
    next hz =>
      rw [hz] at h
      obtain ⟨_,_,rfl⟩ := only h
      exact .exit
    next fp v hw =>
      rw [hw] at h
      obtain ⟨rfl,rfl,rfl⟩ := only h
      simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true,decide_eq_true_eq] at hm
      obtain ⟨rfl,hm⟩ := hm
      exact .store fp v hm
    next => contradiction

private theorem events (hr : assertScatterProg.Runs rs) (hx : assertScatterProg.Executes rs G) (ha : G.Admitted)
    (u : E) : (∃ l, G.ev u = .init l (assertScatterProg.init l)) ∨
    ∃ t i k j x, G.ev u = .own t (t,i) k x ∧ Site t i k j x := by
  have hx₀ := hx
  obtain ⟨name,_,_,hn,_⟩ := hx
  rcases Prog.name_cases hn (fun t _ _ h => (plain_run (t := t) (hr.1 t).choose_spec _ (List.mem_of_getElem? h)).1)
      u with ⟨l,_,he⟩ | ⟨t,i,k,j,x,_,h,hv⟩
  · exact .inl ⟨_,he⟩
  exact .inr ⟨_,_,_,_,_,hv,sites hr hx₀ ha h⟩

private theorem initByte : ∀ t, assertScatterProg.space (byte t) = .global ∧
    assertScatterProg.init (byte t) = .num 0 := by native_decide

private theorem source (hr : assertScatterProg.Runs rs) (hx : assertScatterProg.Executes rs G) (ha : G.Admitted)
    {w : E} {t : T} (hw : G.Writes w) (hm : G.In w (byte t)) :
    G.ev w = .init (byte t) (.num 0) := by
  rcases events hr hx ha w with ⟨l,he⟩ | ⟨u,i,k,j,x,he,hs⟩
  · simp only [Exec.In,Exec.fp,he,List.mem_singleton] at hm
    rwa [← hm,(initByte _).2] at he
  cases hs with
  | load n => simp [Exec.Writes,Exec.acc?,he,ld,Op.mapR,Op.writes] at hw
  | exit => simp [Exec.Writes,Exec.acc?,he] at hw
  | store fp n loc => exact (loc (byte t) (by simpa [Exec.In,Exec.fp,he,Ev.fp] using hm) t rfl).elim

private theorem value (hr : assertScatterProg.Runs rs) (hx : assertScatterProg.Executes rs G) (ha : G.Admitted)
    {r : E} {t : T} {n : Nat} (read : G.ev r = .own t (t,0) 0 (ld t (.num n))) : n = 0 := by
  have hr' : G.Reads r := by rw [Exec.Reads,Exec.acc?,read]; rfl
  have hi : ¬G.IsInit r := by simp [Exec.IsInit,read]
  have fp : G.fp r = [byte t] := by rw [Exec.fp,read]; rfl
  obtain ⟨w,rf⟩ := ha.wf.rf_total r (byte t) hr' (by simp [Exec.In,fp])
  obtain ⟨hw,_,hm,_⟩ := ha.wf.rf_wf w _ _ rf
  have he := source hr hx ha hw hm
  have eq := ha.rv_eq hr' (w := w) (by simpa [Exec.In,fp] using rf)
    (by rw [Exec.fp,he,fp]) (.inr ⟨0,8,by rw [Exec.wv,he],by simp [fp,hx.space,(initByte t).1,Space.bits],by simp⟩)
  have hv : G.rv r = .num n := by rw [Exec.rv,Exec.acc?,read]; rfl
  rw [hv,Exec.wv,he] at eq
  exact Val.num.inj eq

/-- **No ordinary run of the assert-guarded scatter fails**: both loads read the initial index 0. -/
theorem assert_scatter_ordinary : ¬assertScatterProg.OrdinaryFailure := by
  rintro ⟨rs,hr,⟨t,z,h,hz⟩,E,G,hx,ha⟩
  rcases (trace hr hx ha (t := t) h).2 with ⟨_,nh⟩ | ⟨n,xs,he,nh,_⟩
  · exact nh hz
  obtain ⟨r,hv⟩ := hx.own_event (t := t) (i := 0) (k := 0) (j := 0) (x := ld t (.num n)) (by simp [ownAt,he])
  exact nh (value hr hx ha hv) hz

/-- Each suffix that stops short of exit stops at an unguarded `trap` line. -/
private theorem trapped : ∀ t (n : Fin 256), ((suffix t n).any fun (_,ok) => ok.all fun pc =>
    match (e t).code[pc]? with | some (none, .trap) => true | _ => false) = true := by native_decide

private theorem at_trap (ok : Plain rs) (hx : assertScatterProg.Executes rs G) (ha : G.Admitted) {t : T}
    {pre tail : List Rec} {s : S} (eq : rs t = pre ++ tail) (h : Run (e t) (e t).start pre s)
    (hz : Prog.NoStep (e t) s) : (e t).code[s.pc]? = some (none, .trap) := by
  cases pre with
  | nil =>
    have hs : s = (e t).start := h
    exact (ready t (hs ▸ hz)).elim
  | cons r xs =>
    obtain ⟨u,hv,hg⟩ := h
    obtain ⟨fp,v,m,rfl,hfp,hl,rfl⟩ := valid_ld (code t) hv
    have := Option.some.inj (hfp.symm.trans (bytes t))
    subst fp
    obtain ⟨n,rfl⟩ := data ok hx ha (t := t) (v := v) (by simp [ownAt,eq,ld])
    simp only [Loaded] at hl
    subst m
    obtain ⟨⟨qs,pc⟩,hw,hp⟩ := (Option.any_eq_true _ _).mp (trapped t ⟨n % 256, Nat.mod_lt n (by decide)⟩)
    obtain ⟨_,prog⟩ := walk_of hw hg
    obtain ⟨_,rfl⟩ := prog hz
    simp only [Option.all_some] at hp
    split at hp
    next hc => exact hc
    next => contradiction

private theorem plain_later {t : T} {s z : S} {rs : List Rec}
    (h : RunBy (fun a r b => Valid (e t) a r b ∨ Prog.NoStep (e t) a ∧ r = ⟨[], []⟩ ∧ Prog.Past (e t) a b) s rs z) :
    ∀ r ∈ rs, r.unit = [] ∧ ∀ x ∈ r.own.flatten, plain x := by
  induction rs generalizing s with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨u,hv,hr⟩ := h
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · rcases hv with hv | ⟨_,rfl,_⟩
      · exact plain_step hv
      · simp
    · exact ih hr q hq

end Ordinary

open Ordinary Replay in
/-- **The assert-guarded scatter is not undefined**: a thread that fails stops at its trap, which it executes, so it
issues nothing past it (`Prog.Past`), and no ordinary run fails. -/
theorem assert_scatter : ¬assertScatterProg.Undefined := by
  rintro ⟨runs,stuck,issued,each,met,sched,E,G,hx,ha⟩
  have ok : Plain issued := by
    intro t r hr
    obtain ⟨s,tail,run,eq,tl⟩ := each t
    rw [eq] at hr
    rcases List.mem_append.mp hr with hr | hr
    · exact plain_run run r hr
    · rcases tl with rfl | ⟨_,z,hl⟩
      · simp at hr
      · exact plain_later hl r hr
  have same : ∀ t, issued t = runs t := by
    intro t
    obtain ⟨s,tail,run,eq,tl⟩ := each t
    rcases tl with rfl | ⟨hz,hl⟩
    · simpa using eq
    · rw [later_executed_trap hz hl (at_trap ok hx ha eq run hz) rfl] at eq
      simpa using eq
  have hs : issued = runs := funext same
  subst hs
  apply assert_scatter_ordinary
  refine ⟨issued,⟨fun t => ?_,met,sched⟩,stuck,E,G,hx,ha⟩
  obtain ⟨s,_,run,_⟩ := each t
  exact ⟨s,run⟩

#print axioms assert_scatter
#print axioms unchecked_scatter
#print axioms unset_guard
#print axioms constant_misaligned

end Lachesis.ProductionCycles
