import Tests.StrongWords
import Proofs.Kit.Exit
import Proofs.Kit.FaultReach
import Proofs.Kit.Walk

/-!
# Load buffering into an undefined step (D-UB)

The two B300 arms of mlc-ai/tx-verify#9, decoded from their litmus files. Arm 2 has a checked
undefined execution but no ordinary failure. For arm 1 the search alone would only give "clean". We rule out a stuck
thread in *every* admitted execution, including those with effects issued past a no-step.
-/

namespace Lachesis.LoadBuffering

open Runner Replay

private def misaligned :=
  include_str "../../litmus/memory/lb-relaxed-gpu-load-feeds-misaligned-shared-store-two-ctas.litmus"
private def aligned :=
  include_str "../../litmus/memory/lb-relaxed-gpu-load-feeds-aligned-shared-store-two-ctas.litmus"

private def bad := (testOf misaligned).toOption.get (by native_decide)
private def good := (testOf aligned).toOption.get (by native_decide)

private def failure := (bad.sample "undefined").get (by native_decide)
private def success := (good.sample "outcome").get (by native_decide) |>.2

def arm2Prog := failure.2.prog bad.R.d
def arm1Prog := success.prog good.R.d

theorem arm2 : arm2Prog.Undefined := bad.certified failure (by native_decide)

/-- The remaining fault claims use the full launch, even for a byte the chosen execution misses. -/
private def check (text : String) : Bool := ((testOf text).toOption.bind fun f =>
  (f.sample "undefined").map fun pair => pair.1.any (f.accepts pair.2)).getD false

private theorem failure_of {text : String} (h : check text = true) :
    ∃ f x, testOf text = .ok f ∧ f.sample "undefined" = some x ∧ (x.2.prog f.R.d).Undefined := by
  unfold check at h
  cases ht : testOf text with
  | error e => simp [Except.toOption, ht] at h
  | ok f =>
    cases hr : f.sample "undefined" with
    | none => simp [Except.toOption, ht, hr] at h
    | some x => exact ⟨f, x, rfl, hr, f.certified x (by simpa [Except.toOption, ht, hr] using h)⟩

private def others := [
  include_str "../../litmus/memory/lb-relaxed-gpu-copy-dep-misaligned-shared-store-two-ctas.litmus",
  include_str "../../litmus/memory/lb-relaxed-gpu-load-feeds-misaligned-ldmatrix-two-ctas.litmus",
  include_str "../../litmus/memory/lb-relaxed-gpu-load-feeds-misaligned-load-then-store-two-ctas.litmus",
  include_str "../../litmus/memory/lb-relaxed-gpu-or-one-dep-misaligned-shared-store-two-ctas.litmus"]

/-- Misaligned matrix row and the dependent cases admitted by D-NTA and D-UB. -/
theorem more_faults (text : String) (mem : text ∈ others) :
    ∃ f x, testOf text = .ok f ∧ f.sample "undefined" = some x ∧ (x.2.prog f.R.d).Undefined :=
  failure_of (List.all_eq_true.mp (show others.all check = true by native_decide) _ mem)

def guardedFile := (testOf (include_str "../../litmus/memory/lb-relaxed-gpu-guarded-stores-past-two-faults.litmus")).toOption.get (by native_decide)
def guardedSample := (guardedFile.sample "undefined").get (by native_decide)
def guardedProg := guardedSample.2.prog guardedFile.R.d

/-- Neither guarded store executes on zero. With both suffixes present each load can take 1. -/
theorem guarded : guardedProg.Undefined := guardedFile.certified guardedSample (by native_decide)

#print axioms guarded
#print axioms more_faults

private abbrev L := RLoc success
private abbrev T := RTh success
private abbrev S := TState Front.Reg
private abbrev Rec := StepOut L
private def t0 : T := ⟨0, by native_decide⟩
private def t1 : T := ⟨1, by native_decide⟩
private def a := arm1Prog.env t0
private def b := arm1Prog.env t1
private def addr (name : String) := ((good.R.V.vars.find? (·.name == name)).map (·.base)).getD 0
private def byte (name : String) := success.loc ((locsOf good.R.d 400 (domOf good)).idxOf (.byte name none 0))
private def x := byte "x"
private def y := byte "y"
private def ld {α : Type} (l : α) (v : Val) : Ev α := .acc ⟨[l], .read (.strong .relaxed .gpu) .ret v⟩
private def st {α : Type} (l : α) (n : Nat) : Ev α := .acc ⟨[l], .write (.strong .relaxed .gpu) n⟩
private def one {α : Type} (e : Ev α) : StepOut α := ⟨[[e]], []⟩
private def skip {α : Type} : StepOut α := ⟨[], []⟩

/-- The aligned store permits both loads to read 1. -/
theorem arm1_admits :
    ∃ rs, arm1Prog.Runs rs ∧ arm1Prog.Complete rs ∧
      ∃ (E : Type) (G : Exec (ids T Nat Nat L) E), arm1Prog.Executes rs G ∧ G.Admitted ∧
        ownAt rs t0 0 0 0 = some (ld x (.num 1)) ∧ ownAt rs t1 0 0 0 = some (ld y (.num 1)) := by
  obtain ⟨rs, hr, hc, E, G, he, ha, hx, _⟩ :=
    Cert.admits (P := arm1Prog) success.witness [((t0, 0, 0, 0), ld x (.num 1)),
      ((t1, 0, 0, 0), ld y (.num 1))] [] (by native_decide)
  exact ⟨rs, hr, hc, E, G, he, ha, hx _ (.head _), hx _ (.tail _ (.head _))⟩

section Steps

variable {α : Type} {e : Env Front.Reg α} {s z : S} {rs : List (StepOut α)}

private theorem progress_ld {p : Nat} {l : α}
    (hc : e.code[e.start.pc]? = some (none, .ld (.strong .relaxed .gpu) (.sp .global) 1 [0] (.imm p)))
    (hl : e.bytes (.sp .global) 1 1 p = some [l]) :
    Valid e e.start (one (ld l (.num 0))) (e.start.set 0 0).adv := by
  refine valid_of (c := [(.num 0, 0)]) hc rfl ?_
  simp [Instr.step, loadStep, Env.elems_one, TState.val, hl, Loaded, one, ld]

private theorem progress_st {p d n : Nat} {l : α}
    (hc : e.code[s.pc]? = some (none, .st (.strong .relaxed .gpu) (.sp .global) 1 (.imm p) [.reg d]))
    (hl : e.bytes (.sp .global) 1 1 p = some [l]) (hr : s.regs d = some n) (hf : s.fault = false) :
    Valid e s (one (st l (n % 256))) s.adv := by
  refine valid_of (c := ()) hc hf ?_
  simp [Instr.step, Env.elems_one, TState.val, hl, hr, one, st]

variable {next : S → StepOut α → S → Prop}

/-- Either thread's last store and exit have steps. Thus the same argument handles both ordinary
steps and the effects issued after a no-step. -/
private theorem ending {d p n : Nat} {l : α} (g : RunBy next s rs z)
    (ok : ∀ {s r u}, next s r u → Valid e s r u ∨ Prog.NoStep e s)
    (hc : e.code[s.pc]? = some (none, .st (.strong .relaxed .gpu) (.sp .global) 1 (.imm p) [.reg d]))
    (he : e.code[s.adv.pc]? = some (none, .exit)) (hl : e.bytes (.sp .global) 1 1 p = some [l])
    (hr : s.regs d = some n) (hf : s.fault = false) :
    ¬Prog.NoStep e z ∧ ∀ r ∈ rs, r = one (st l (n % 256)) ∨ r = one .exit := by
  have step₁ := progress_st hc hl hr hf
  rcases rs with _ | ⟨r, rs⟩
  · have h : z = s := g; subst z; exact ⟨fun h => h.2 _ _ step₁, by simp⟩
  obtain ⟨u, h, g⟩ := g
  obtain ⟨fp, rfl, hfp, rfl⟩ := valid_st hc ((ok h).resolve_right fun no => no.2 _ _ step₁)
  have hfp' : fp = [l] := Option.some.inj (hfp.symm.trans hl)
  subst fp
  rw [num_reg hr]
  have step₂ : Valid e s.adv (one .exit) { s.adv with pc := e.code.length } := valid_of (c := ()) he hf rfl
  rcases rs with _ | ⟨r, rs⟩
  · have h : z = s.adv := g; subst z; exact ⟨fun h => h.2 _ _ step₂, by simp [one, st]⟩
  obtain ⟨u, h, g⟩ := g
  obtain ⟨rfl, rfl⟩ := valid_exit he ((ok h).resolve_right fun no => no.2 _ _ step₂)
  have done : Exited e { s.adv with pc := e.code.length } := by simp [Exited]
  rcases rs with _ | ⟨r, rs⟩
  · have h : z = _ := g; subst z; exact ⟨fun h => h.1 done, by simp [one, st]⟩
  obtain ⟨u, h, _⟩ := g
  rcases ok h with hv | hn
  · unfold Valid at hv; rw [done] at hv; exact hv.elim
  · exact (hn.1 done).elim

private theorem move_store {p d : Nat} {l : α} (g : RunBy next s rs z)
    (ok : ∀ {s r u}, next s r u → Valid e s r u ∨ Prog.NoStep e s)
    (hc : e.code[s.pc]? = some (none, .alu .mov d [.imm 1]))
    (stpc : e.code[s.pc+1]? = some (none, .st (.strong .relaxed .gpu) (.sp .global) 1 (.imm p) [.reg d]))
    (exitpc : e.code[s.pc+2]? = some (none, .exit))
    (hl : e.bytes (.sp .global) 1 1 p = some [l]) (hf : s.fault = false) :
    ¬Prog.NoStep e z ∧ ∀ r ∈ rs, r = skip ∨ r = one (st l 1) ∨ r = one .exit := by
  have hv : Valid e s skip (s.set d 1).adv := valid_of (c := 1) hc hf (by simp [Instr.step,
    TState.val, AluOp.arity, AluOp.gives, AluOp.unspec, skip])
  rcases rs with _ | ⟨r, rs⟩
  · have h : z = s := g; subst z; exact ⟨fun h => h.2 _ _ hv, by simp⟩
  obtain ⟨u, h, g⟩ := g
  obtain ⟨rfl, -, rfl⟩ := valid_alu hc ((ok h).resolve_right fun no => no.2 _ _ hv)
  obtain ⟨nz, rest⟩ := ending (l := l) (n := 1) g ok stpc exitpc hl (by simp [TState.adv, TState.set]; rfl) hf
  exact ⟨nz, fun r hr => (List.mem_cons.mp hr).imp_right (rest r)⟩

/-- Only the copy thread writes x, and it just forwards the byte read from y. -/
private theorem forwards {x y : α} {p q : Nat} (g : Run e e.start rs z)
    (hc : e.code[e.start.pc]? = some (none, .ld (.strong .relaxed .gpu) (.sp .global) 1 [0] (.imm p)))
    (stpc : e.code[e.entry+1]? = some (none, .st (.strong .relaxed .gpu) (.sp .global) 1 (.imm q) [.reg 0]))
    (exitpc : e.code[e.entry+2]? = some (none, .exit))
    (hl : e.bytes (.sp .global) 1 1 p = some [y]) (hw : e.bytes (.sp .global) 1 1 q = some [x]) :
    ¬Prog.NoStep e z ∧ ∃ v n, Loaded 1 v n ∧ (n ≠ 0 → rs[0]? = some (one (ld y v))) ∧
      ∀ r ∈ rs, r = one (ld y v) ∨ r = one (st x (n % 256)) ∨ r = one .exit := by
  obtain ⟨ok,v,n,hv,first,pref⟩ := StrongWords.forward g hc stpc exitpc hl hw
  refine ⟨ok,v,n,hv,first,fun r hr => ?_⟩
  have hm := pref.subset hr
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
  exact hm

end Steps

variable {s z : S} {rs : List Rec} {next : S → Rec → S → Prop}

private theorem suffix (g : RunBy next s rs z)
    (ok : ∀ {s r u}, next s r u → Valid a s r u ∨ Prog.NoStep a s)
    (hp : s.pc = 6) (hf : s.fault = false) :
    ¬Prog.NoStep a z ∧ ∀ r ∈ rs, r = skip ∨ r = one (st y 1) ∨ r = one .exit := by
  exact move_store (d := 5) (p := addr "y") g ok (by rw [hp]; native_decide)
    (by rw [hp]; native_decide) (by rw [hp]; native_decide) (by native_decide) hf

private theorem copy (g : Run b b.start rs z) :
    ¬Prog.NoStep b z ∧ ∃ v n, Loaded 1 v n ∧ (n ≠ 0 → rs[0]? = some (one (ld y v))) ∧
      ∀ r ∈ rs, r = one (ld y v) ∨ r = one (st x (n % 256)) ∨ r = one .exit := by
  exact forwards (p := addr "y") (q := addr "x") g (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

private def shared : Instr Front.Reg := .st .weak (.sp .shared) 4 (.disp 3 32 0) [.reg 4]

private theorem shared_can_step (hz : Prog.NoStep a z) (h : (Cert.stepAt a z ⟨shared, ()⟩).isSome) : False := by
  obtain ⟨⟨_, _⟩, h⟩ := Option.isSome_iff_exists.mp h
  exact hz.2 _ _ (Cert.valid_of_stepAt h)

/-- A stopped run could fail only at the shared store, and neither valid index fails there. -/
private theorem index (g : Run a a.start rs z) (hz : Prog.NoStep a z) :
    z.pc = 5 ∧ z.fault = false ∧ ∃ v n, rs = [one (ld x v), skip, skip, skip, skip] ∧ Loaded 1 v n ∧ 1 < n := by
  have hc : a.code[a.start.pc]? = some (none, .ld (.strong .relaxed .gpu)
    (.sp .global) 1 [0] (.imm (addr "x"))) := by native_decide
  have hl : a.bytes (.sp .global) 1 1 (addr "x") = some [x] := by native_decide
  obtain ⟨r, u, qs, rfl, hv, g0⟩ := take_step g hz (progress_ld hc hl)
  obtain ⟨fp, v, n, rfl, hfp, load, rfl⟩ := valid_ld hc hv
  have hfp' : fp = [x] := Option.some.inj (hfp.symm.trans hl)
  subst fp
  obtain ⟨_, rfl, g1⟩ := calc_step g0 hz
    (show a.code[a.entry+1]? = some (none, .alu .mov 1 [.shared Front.sharedBase]) by native_decide)
  obtain ⟨_, rfl, g2⟩ := calc_step g1 hz
    (show a.code[a.entry+2]? = some (none, .alu (.shl 32) 2 [.reg 0, .imm 2]) by native_decide)
  obtain ⟨_, rfl, g3⟩ := calc_step g2 hz
    (show a.code[a.entry+3]? = some (none, .alu (.add 32) 3 [.reg 1, .reg 2]) by native_decide)
  obtain ⟨tail, rfl, g4⟩ := calc_step g3 hz
    (show a.code[a.entry+4]? = some (none, .alu .mov 4 [.imm 0]) by native_decide)
  rcases tail with _ | ⟨r, tail⟩
  · have h : z = _ := g4
    subst z
    refine ⟨show a.entry + 5 = 5 by native_decide, rfl, v, n, rfl, load, ?_⟩
    by_contra! ng
    have : n = 0 ∨ n = 1 := by omega
    rcases this with rfl | rfl <;> apply shared_can_step hz <;> native_decide
  obtain ⟨s, hv, g5⟩ := g4
  have hs : a.code[a.entry+5]? = some (none, shared) := by native_decide
  unfold shared at hs
  obtain ⟨_, _, _, rfl⟩ := valid_st hs hv
  exact ((suffix g5 (fun h => .inl h) (show a.entry+6 = 6 by native_decide) rfl).1 hz).elim

private theorem forward : Prog.Forward a ∧ Prog.Forward b := by native_decide

private def issueStep (s : S) (r : Rec) (u : S) :=
  Valid a s r u ∨ ¬arm1Prog.CanExit t0 s ∧ r = skip ∧ Prog.Past a s u

private def allowed (r : Rec) :=
  r = skip ∨ r = one (st y 1) ∨ r = one .exit ∨ ∃ l, r = one (.acc ⟨l,.write .weak 0⟩)

/-- Once at the independent store, every local prefix can finish. -/
private theorem may_finish (hp : s.pc = 6) (ok : s.fault = false) (h : Run a s rs z) :
    arm1Prog.CanExit t0 z := by
  by_contra no
  obtain ⟨_,_,more,stop⟩ := Prog.Forward.failure forward.1 no
  exact (suffix (h.append more) (fun hv => .inl hv) hp ok).1 stop

private theorem normal (g : RunBy issueStep s rs z)
    (all : ∀ xs u, Run a s xs u → arm1Prog.CanExit t0 u) : Run a s rs z := by
  induction rs generalizing s with
  | nil => exact g
  | cons r rs ih =>
    obtain ⟨u,hv,h⟩ := g
    have v := hv.resolve_right fun no => no.1 (all [] s rfl)
    exact ⟨u,v,ih h (fun xs y hr => all (r :: xs) y ⟨u,v,hr⟩)⟩

private theorem local_calc {u : S} {r : Rec} (lo : 1 ≤ s.pc) (hi : s.pc ≤ 4) (v : Valid a s r u) :
    r = skip ∧ u.pc = s.pc + 1 ∧ u.fault = s.fault ∧
      (s.pc = 4 → u.regs 3 = s.regs 3 ∧ u.regs 4 = some 0) := by
  interval_cases pc : s.pc
  · obtain ⟨rfl,_,rfl⟩ := valid_alu
      (show a.code[s.pc]? = some (none,.alu .mov 1 [.shared Front.sharedBase]) by rw [pc]; native_decide) v
    exact ⟨rfl,congrArg Nat.succ pc,rfl,fun h => by omega⟩
  · obtain ⟨rfl,_,rfl⟩ := valid_alu
      (show a.code[s.pc]? = some (none,.alu (.shl 32) 2 [.reg 0,.imm 2]) by rw [pc]; native_decide) v
    exact ⟨rfl,congrArg Nat.succ pc,rfl,fun h => by omega⟩
  · obtain ⟨rfl,_,rfl⟩ := valid_alu
      (show a.code[s.pc]? = some (none,.alu (.add 32) 3 [.reg 1,.reg 2]) by rw [pc]; native_decide) v
    exact ⟨rfl,congrArg Nat.succ pc,rfl,fun h => by omega⟩
  · obtain ⟨rfl,_,rfl⟩ := valid_alu
      (show a.code[s.pc]? = some (none,.alu .mov 4 [.imm 0]) by rw [pc]; native_decide) v
    exact ⟨rfl,congrArg Nat.succ pc,rfl,fun _ => ⟨rfl,rfl⟩⟩

/-- Passing the move of zero at a state with no exit cannot enable the store.
It changes only the data register. If the address worked we could already finish. -/
private theorem after_move {u : S} (hp : s.pc = 4) (ok : s.fault = false) (no : ¬arm1Prog.CanExit t0 s)
    (past : Prog.Past a s u) (hp' : u.pc = 5) : ∀ r v, ¬Valid a u r v := by
  have same : u.regs 3 = s.regs 3 := by
    obtain ⟨-,-,_,_,site,-,kept⟩ := past
    have move : a.code[s.pc]? = some (none,.alu .mov 4 [.imm 0]) := by rw [hp]; native_decide
    cases move.symm.trans site
    exact kept 3
  intro r v hv
  have hu : a.code[u.pc]? = some (none,shared) := by rw [hp']; native_decide
  unfold shared at hu
  obtain ⟨⟨⟩,hw⟩ := valid_line hu hv
  simp only [Instr.step,List.length_singleton,Env.elems_one,Option.bind_eq_bind,
    Option.bind_eq_some_iff,Option.map_eq_some_iff] at hw
  obtain ⟨n,hn,_,⟨l,hl,_⟩,_⟩ := hw
  let m := (s.set 4 0).adv
  have cm : a.code[s.pc]? = some (none,.alu .mov 4 [.imm 0]) := by rw [hp]; native_decide
  have mov : Valid a s skip m := valid_of (c := 0) cm ok (by
    simp [Instr.step,TState.val,AluOp.arity,AluOp.gives,AluOp.unspec,skip,m])
  have val : m.val a (.disp 3 32 0) = some n := by
    rw [←hn]
    simp [m,TState.adv,TState.set,TState.val,same]
  have cs : a.code[m.pc]? = some (none,shared) := by
    change a.code[s.pc + 1]? = _
    rw [hp]; native_decide
  have store : Valid a m (one (.acc ⟨l,.write .weak 0⟩)) m.adv := by
    unfold shared at cs
    refine valid_of (c := ()) cs ok ?_
    have zero : m.val a (.reg 4) = some 0 := rfl
    simp [Instr.step,Env.elems_one,val,hl,zero,one]
  have can := may_finish (s := m.adv) (rs := []) (z := m.adv) (by
    change s.pc+2 = 6; omega) ok rfl
  exact no (Prog.canExit_iff.mpr (.inr ⟨_,_,mov,Prog.canExit_iff.mpr (.inr ⟨_,_,store,can⟩)⟩))

private theorem safe_five (hp : s.pc = 5) (ok : s.fault = false) (no : ¬arm1Prog.CanExit t0 s) :
    ∀ r v, ¬Valid a s r v := by
  intro r v hv
  have hs : a.code[s.pc]? = some (none,shared) := by rw [hp]; native_decide
  unfold shared at hs
  obtain ⟨_,_,_,rfl⟩ := valid_st hs hv
  have can := may_finish (s := s.adv) (rs := []) (z := s.adv) (by simp [TState.adv,hp]) ok rfl
  exact no (Prog.canExit_iff.mpr (.inr ⟨_,_,hv,can⟩))

private theorem issue (lo : 1 ≤ s.pc) (hi : s.pc ≤ 6) (ok : s.fault = false)
    (five : s.pc = 5 → s.regs 4 = some 0 ∨ ∀ r v, ¬Valid a s r v)
    (h : RunBy issueStep s rs z) : ∀ r ∈ rs, allowed r := by
  induction rs generalizing s with
  | nil => simp
  | cons r rs ih =>
    by_cases pc : s.pc = 6
    · have ordinary := normal h (fun _ _ hv => may_finish pc ok hv)
      intro r hr
      rcases (suffix ordinary (fun hv => .inl hv) pc ok).2 r hr with h|h|h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
    obtain ⟨u,hv,h⟩ := h
    suffices step : allowed r ∧ u.pc = s.pc + 1 ∧ u.fault = false ∧
        (u.pc = 5 → u.regs 4 = some 0 ∨ ∀ r v, ¬Valid a u r v) by
      intro q hq
      rcases List.mem_cons.mp hq with rfl|hq
      · exact step.1
      exact ih (by omega) (by omega) step.2.2.1 step.2.2.2 h q hq
    rcases hv with valid|⟨no,rfl,past⟩
    · by_cases at5 : s.pc = 5
      · have hs : a.code[s.pc]? = some (none,shared) := by rw [at5]; native_decide
        unfold shared at hs
        have zero := (five at5).resolve_right fun fail => fail r u valid
        obtain ⟨l,rfl,_,rfl⟩ := valid_st hs valid
        refine ⟨.inr (.inr (.inr ⟨l,?_⟩)),rfl,ok,by simp [TState.adv,at5]⟩
        simp [TState.num,TState.val,zero,one]
      obtain ⟨rfl,eq,same,last⟩ := local_calc lo (by omega) valid
      exact ⟨.inl rfl,eq,same.trans ok,fun h => .inl (last (by omega)).2⟩
    · have eq : u.pc = s.pc + 1 := by
        rcases past.2.1 with eq|⟨x,i,y,here,v,eq⟩
        · exact eq
        by_cases at5 : x.pc = 5
        · have hs : a.code[x.pc]? = some (none,shared) := by rw [at5]; native_decide
          unfold shared at hs
          obtain ⟨_,_,_,rfl⟩ := valid_st hs v
          rw [eq,←here]; rfl
        exact eq.trans ((local_calc (by omega) (by omega) v).2.1.trans (by rw [here]))
      exact ⟨.inl rfl,eq,congrArg TState.fault past.1,
        fun hp => .inr (after_move (by omega) ok no past hp)⟩

section Memory

variable {τ α : Type} [DecidableEq τ] [DecidableEq α] [Inhabited α] {P : Prog τ Nat Nat α Front.Reg}
  {issued : τ → List (StepOut α)} {E : Type} {G : Exec (ids τ Nat Nat α) E}

/-- An admitted one-byte load must take its byte from an event in this execution. -/
private theorem bounded {t : τ} {l : α} {B : Nat} {v : Val} {n : Nat}
    (he : P.Executes issued G) (ha : G.Admitted)
    (h : ownAt issued t 0 0 0 = some (ld l v)) (load : Loaded 1 v n) (bits : (P.space l).bits = 8)
    (sources : ∀ w, G.Writes w → G.In w l → ∃ k, G.wv w = .num k ∧ k ≤ B) : n ≤ B := by
  obtain ⟨name, _, cov, ev, _, _, _, space, _⟩ := he
  obtain ⟨r, pos⟩ := cov (.own t 0 0 0) (by simp [Prog.evAt, h])
  have read := Prog.ev_own ev pos h
  have hr : G.Reads r := by rw [Exec.Reads, Exec.acc?, read]; rfl
  have hi : ¬G.IsInit r := by simp [Exec.IsInit, read]
  have fp : G.fp r = [l] := by rw [Exec.fp, read]; rfl
  obtain ⟨w, rf⟩ := ha.wf.rf_total r l hr (by simp [Exec.In, fp])
  obtain ⟨write, _, mem, _⟩ := ha.wf.rf_wf w l r rf
  obtain ⟨k,val,small⟩ := sources w write mem
  have byte : (G.space l).bits = 8 := by rwa [space]
  have data : ∀ w j, G.rf w j r → (G.wv w).obj = false := by
    intro u j hu
    obtain ⟨wu,_,mu,mr⟩ := ha.wf.rf_wf u j r hu
    simp [Exec.In,fp] at mr
    subst j
    obtain ⟨_,eq,_⟩ := sources u wu mu
    rw [eq]; rfl
  rcases ha.wf.rv_wf r hr with ⟨ho,a,x,ha,hv⟩ | ⟨⟨m,eq,_⟩,slices⟩
  · rw [hv,data a x ha] at ho; cases ho
  obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp mem
  have piece := (slices w l rf).2 0 j (Lachesis.bits k (8*j) 8) (by simp [fp]) hj (by rw [val,byte]; rfl)
  rw [byte,eq] at piece
  have rv : G.rv r = v := by rw [Exec.rv, Exec.acc?, read]; rfl
  rw [rv] at eq
  subst v
  change n = m % 2^8 at load
  simp [Val.part,Lachesis.bits] at piece
  rw [load]
  exact le_trans (le_of_eq piece) ((Nat.mod_le _ _).trans ((Nat.div_le_self _ _).trans small))

/-- The only writes in a putative failing execution, including any effects past the failure. -/
private theorem writes {u v : Val} {x y : α} {m B : Nat} (he : P.Executes issued G)
    (events : ∀ t r, r ∈ issued t → r.unit = [] ∧ ∀ e ∈ r.own.flatten,
      e ∈ [ld x v, ld y u, st x (m % 256), st y B, .exit] ∨ ∃ ls, e = .acc ⟨ls,.write .weak 0⟩) {w : E} (hw : G.Writes w) :
    (∃ l, G.fp w = [l] ∧ G.wv w = P.init l) ∨
    G.fp w = [x] ∧ G.wv w = .num (m % 256) ∨ G.fp w = [y] ∧ G.wv w = .num B ∨ G.wv w = .num 0 := by
  obtain ⟨name, _, _, ev, _⟩ := he
  rcases Prog.name_cases ev (fun t _ r h => (events t r (List.mem_of_getElem? h)).1) w with
    ⟨l, _, val⟩ | ⟨t, i, k, j, e, _, atw, val⟩
  · left; exact ⟨l, by rw [Exec.fp, val], by rw [Exec.wv, val]⟩
  simp only [ownAt, Option.bind_eq_some_iff] at atw
  obtain ⟨r, hr, es, hs, hj⟩ := atw
  have hm := (events t r (List.mem_of_getElem? hr)).2 e
    (List.mem_flatten.mpr ⟨es, List.mem_of_getElem? hs, List.mem_of_getElem? hj⟩)
  rcases hm with hm|⟨l,rfl⟩
  case inr =>
    exact .inr (.inr (.inr (by rw [Exec.wv,Exec.acc?,val]; rfl)))
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl <;>
    simp [Exec.Writes, Exec.acc?, Exec.wv, Exec.fp, val, ld, st, Op.mapR, Op.writes, Ev.fp] at hw ⊢

/-- If a failure requires an index strictly larger than the largest byte any source
can supply to the copy, the execution cannot have been admitted. -/
private theorem too_big {x y : α} {t0 t1 : τ} {u v : Val} {n m B : Nat}
    (he : P.Executes issued G) (ha : G.Admitted) (ne : x ≠ y)
    (hx : P.init x = .num 0) (hy : P.init y = .num 0) (bx : (P.space x).bits = 8) (by' : (P.space y).bits = 8)
    (load : Loaded 1 v n) (copied : Loaded 1 u m) (big : B < n)
    (ax : ownAt issued t0 0 0 0 = some (ld x v)) (ay : m ≠ 0 → ownAt issued t1 0 0 0 = some (ld y u))
    (events : ∀ t r, r ∈ issued t → r.unit = [] ∧ ∀ e ∈ r.own.flatten,
      e ∈ [ld x v, ld y u, st x (m % 256), st y B, .exit] ∨ ∃ ls, e = .acc ⟨ls,.write .weak 0⟩) : False := by
  have ys : m ≤ B := by
    by_cases h : m = 0
    · omega
    apply bounded he ha (ay h) copied by'
    · intro w hw mem
      rcases writes he events hw with ⟨l, fp, val⟩ | ⟨fp, val⟩ | ⟨fp, val⟩ | zero
      · simp only [Exec.In, fp, List.mem_singleton] at mem; subst l
        exact ⟨0, val.trans hy, Nat.zero_le _⟩
      · simp [Exec.In, fp, Ne.symm ne] at mem
      · exact ⟨B, val, le_rfl⟩
      · exact ⟨0,zero,Nat.zero_le _⟩
  refine big.not_ge (bounded he ha ax load bx ?_)
  intro w hw mem
  rcases writes he events hw with ⟨l, fp, val⟩ | ⟨fp, val⟩ | ⟨fp, val⟩ | zero
  · simp only [Exec.In, fp, List.mem_singleton] at mem; subst l
    exact ⟨0, val.trans hx, Nat.zero_le _⟩
  · exact ⟨m % 256, val, by omega⟩
  · simp [Exec.In, fp, ne] at mem
  · exact ⟨0,zero,Nat.zero_le _⟩

end Memory

/-- The input chosen by a prefix without an exit is still above one.
The local path can be extended to the failed store. -/
private theorem early_index (g : Run a a.start rs z) (no : ¬arm1Prog.CanExit t0 z) :
    1 ≤ z.pc ∧ z.pc ≤ 5 ∧ z.fault = false ∧
      ∃ v n, (rs[0]? = some (one (ld x v))) ∧ Loaded 1 v n ∧ 1 < n ∧
        ∀ r ∈ rs, r = one (ld x v) ∨ r = skip := by
  obtain ⟨xs,u,h,stop⟩ := Prog.Forward.failure forward.1 no
  obtain ⟨pc,ok,v,n,shape,lv,big⟩ := index (g.append h) stop
  have ⟨ready,hi⟩ := Prog.Forward.length forward.1 h ok
  have lo := (Prog.Forward.length forward.1 g ready).2
  have all : ∀ r ∈ rs, r = one (ld x v) ∨ r = skip := by
    intro r hr
    have hr' : r ∈ rs ++ xs := List.mem_append.mpr (.inl hr)
    rw [shape] at hr'
    simpa only [List.mem_cons,List.not_mem_nil,or_false,or_self] using hr'
  rcases rs with _|⟨r,rs⟩
  · have eq : z = a.start := g
    subst z
    have start : (Cert.runOf a a.start (success.witness.steps t0)).any fun (_,u) =>
        a.code[u.pc]?.isNone := by native_decide
    obtain ⟨⟨_,_⟩,run,exit⟩ := (Option.any_eq_true _ _).mp start
    exact (no ⟨_,_,Cert.run_of run,Option.isNone_iff_eq_none.mp exit⟩).elim
  rw [List.length_cons] at lo
  exact ⟨by omega,by omega,ready,v,n,by simp only [List.cons_append,List.cons.injEq] at shape; simp [shape.1],
    lv,big,all⟩

/-- The aligned variant remains clean even if a thread without a possible exit can
change calculations leading to the store. The only extra write, if any, writes zero. -/
theorem arm1_exit : ¬arm1Prog.Obstructed := by
  rintro ⟨runs, ⟨t, z, g, hz⟩, issued, hb, _, _, E, G, he, ha⟩
  have threads : ∀ t : T, t = t0 ∨ t = t1 := by native_decide
  have done : ∀ xs u, Run b b.start xs u → arm1Prog.CanExit t1 u :=
    fun _ _ r => Prog.Forward.exit forward.2 (fun _ _ run => (copy run).1) r
  have only : t = t0 := (threads t).resolve_right fun eq => by subst t; exact hz (done _ _ g)
  subst t
  obtain ⟨_,_,_,v,n,first,load,big,shape⟩ := early_index g hz
  obtain ⟨_, _, g₁, _⟩ := hb t1
  obtain ⟨_, u, m, copied, start, steps⟩ := copy g₁
  have same : issued t1 = runs t1 := by
    obtain ⟨z, qs, run, eq, empty | ⟨no, _⟩⟩ := hb t1
    · simpa [empty] using eq
    · exact (no (done _ _ run)).elim
  have more : ∃ tail, issued t0 = runs t0 ++ tail ∧ ∀ r ∈ tail, allowed r := by
    obtain ⟨z, qs, run, eq, empty | ⟨no, later⟩⟩ := hb t0
    · exact ⟨qs, eq, by simp [empty]⟩
    obtain ⟨lo,hi,ok,_⟩ := early_index run no
    obtain ⟨w,h⟩ := later
    exact ⟨qs,eq,issue lo (by omega) ok (fun at5 => .inr (safe_five at5 ok no)) h⟩
  obtain ⟨tail,eq,rest⟩ := more
  refine too_big (t0 := t0) (t1 := t1) (x := x) (y := y) (B := 1) he ha (by native_decide)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide) load copied big
    ?_ (fun h => by simp [ownAt,same,start h,one]) ?_
  · have lt := (List.getElem?_eq_some_iff.mp first).1
    simp [ownAt,eq,List.getElem?_append_left lt,first,one]
  intro t r h
  rcases threads t with rfl|rfl
  · rw [eq,List.mem_append] at h
    rcases h with h|h
    · rcases shape r h with rfl|rfl <;> simp [one,skip]
    rcases rest r h with rfl|rfl|rfl|⟨_,rfl⟩ <;> simp [one,skip]
  · rw [same] at h
    rcases steps r h with rfl|rfl|rfl <;> simp [one]

theorem arm1 : ¬arm1Prog.Undefined := fun bad => arm1_exit bad.obstructed

#print axioms arm1_exit
#print axioms arm1
#print axioms arm1_admits
#print axioms arm2

namespace Unshifted

private abbrev T₂ := RTh failure.2
private abbrev L₂ := RLoc failure.2
private def left : T₂ := ⟨0, by native_decide⟩
private def right : T₂ := ⟨1, by native_decide⟩
private def sourceEnv := arm2Prog.env left
private def copyEnv := arm2Prog.env right
private def base (name : String) := ((bad.R.V.vars.find? (·.name == name)).map (·.base)).getD 0
private def loc (name : String) := failure.2.loc ((locsOf bad.R.d 400 (domOf bad)).idxOf (.byte name none 0))
private def X := loc "x"
private def Y := loc "y"
private def middle : Instr Front.Reg := .st .weak (.sp .shared) 4 (.disp 2 32 0) [.reg 3]

private theorem thread1 {qs : List (StepOut L₂)} (h : Run copyEnv copyEnv.start qs z) :
    ¬Prog.NoStep copyEnv z ∧ ∃ v n, Loaded 1 v n ∧ (n ≠ 0 → qs[0]? = some (one (ld Y v))) ∧
      ∀ r ∈ qs, r = one (ld Y v) ∨ r = one (st X (n % 256)) ∨ r = one .exit :=
  forwards (p := base "y") (q := base "x") h (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

/-- With no shift, the shared store can already fail on 1. It still succeeds on 0. -/
private theorem thread0 {qs : List (StepOut L₂)} (h : Run sourceEnv sourceEnv.start qs z)
    (hz : Prog.NoStep sourceEnv z) :
    ∃ v n, qs = [one (ld X v), skip, skip, skip] ∧ Loaded 1 v n ∧ 0 < n := by
  have hc : sourceEnv.code[sourceEnv.start.pc]? = some (none, .ld (.strong .relaxed .gpu)
    (.sp .global) 1 [0] (.imm (base "x"))) := by native_decide
  have hl : sourceEnv.bytes (.sp .global) 1 1 (base "x") = some [X] := by native_decide
  obtain ⟨r, u, more, rfl, hv, g⟩ := take_step h hz (progress_ld hc hl)
  obtain ⟨fp, v, n, rfl, hfp, load, rfl⟩ := valid_ld hc hv
  have hfp' : fp = [X] := Option.some.inj (hfp.symm.trans hl)
  subst fp
  obtain ⟨_, rfl, g1⟩ := calc_step g hz
    (show sourceEnv.code[sourceEnv.entry+1]? = some (none, .alu .mov 1 [.shared Front.sharedBase]) by native_decide)
  obtain ⟨_, rfl, g2⟩ := calc_step g1 hz
    (show sourceEnv.code[sourceEnv.entry+2]? = some (none, .alu (.add 32) 2 [.reg 1, .reg 0]) by native_decide)
  obtain ⟨tail, rfl, g3⟩ := calc_step g2 hz
    (show sourceEnv.code[sourceEnv.entry+3]? = some (none, .alu .mov 3 [.imm 0]) by native_decide)
  rcases tail with _ | ⟨r, tail⟩
  · have h : z = _ := g3
    subst z
    refine ⟨v,n,rfl,load, Nat.pos_of_ne_zero fun eq => ?_⟩
    subst n
    apply shared_can_step' hz
    native_decide
  obtain ⟨s, hv, g4⟩ := g3
  have hs : sourceEnv.code[sourceEnv.entry+4]? = some (none, middle) := by native_decide
  unfold middle at hs
  obtain ⟨_, _, _, rfl⟩ := valid_st hs hv
  have he := move_store (e := sourceEnv) (d := 4) (p := base "y") (l := Y) g4 (fun h => .inl h)
    (by change sourceEnv.code[sourceEnv.entry+5]? = _; native_decide)
    (by change sourceEnv.code[sourceEnv.entry+6]? = _; native_decide)
    (by change sourceEnv.code[sourceEnv.entry+7]? = _; native_decide) (by native_decide) rfl
  exact (he.1 hz).elim
where
  shared_can_step' {s : S} (h : Prog.NoStep sourceEnv s)
      (hh : (Cert.stepAt sourceEnv s ⟨middle, ()⟩).isSome) : False := by
    obtain ⟨⟨_, _⟩, h'⟩ := Option.isSome_iff_exists.mp hh
    exact h.2 _ _ (Cert.valid_of_stepAt h')

/-- A failure would remove the sole store to y. Its initial zero is then the only
byte the second thread can copy to x. -/
theorem ordinary : ¬arm2Prog.OrdinaryFailure := by
  rintro ⟨rs,hr,⟨t,z,g,hz⟩,E,G,he,ha⟩
  have threads : ∀ t : T₂, t = left ∨ t = right := by native_decide
  have only : t = left := (threads t).resolve_right fun eq => by subst t; exact (thread1 g).1 hz
  subst t
  obtain ⟨v,n,shape,load,big⟩ := thread0 g hz
  obtain ⟨_,u,m,copied,start,steps⟩ := thread1 (hr.1 right).choose_spec
  refine too_big (t0 := left) (t1 := right) (x := X) (y := Y) (B := 0) he ha (by native_decide)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide) load copied big
    (by simp [ownAt,shape,one]) (fun h => by simp [ownAt,start h,one]) ?_
  intro t r h
  rcases threads t with rfl|rfl
  · simp only [shape,List.mem_cons,List.not_mem_nil,or_false,or_self] at h
    rcases h with rfl|rfl <;> simp [skip,one]
  · rcases steps r h with rfl|rfl|rfl <;> simp [one]

end Unshifted

theorem arm2_cycle : arm2Prog.FaultCycle :=
  arm2.ordinary_or_cycle.resolve_left Unshifted.ordinary

#print axioms arm2_cycle

namespace Join

/-! ## An independent store after a join

The successful branch never steps the failing line. Past the failure the thread falls through to the publication, so
the program is undefined (`issued`), though no ordinary run fails (`ordinary`).
-/

private def file := (testOf (include_str
  "../../litmus/memory/lb-relaxed-gpu-branch-over-bad-store-then-publish.litmus")).toOption.get
  (by native_decide)
private def pair := (file.sample "undefined").get (by native_decide)
def program := pair.2.prog file.R.d
theorem issued : program.Undefined := file.certified pair (by native_decide)

private abbrev J := RTh pair.2
private abbrev A := RLoc pair.2
private abbrev Row := StepOut A
private def left : J := ⟨0,by native_decide⟩
private def right : J := ⟨1,by native_decide⟩
private def e := program.env left
private def f := program.env right
private def base (name : String) := ((file.R.V.vars.find? (·.name == name)).map (·.base)).getD 0
private def loc (name : String) := pair.2.loc ((locsOf file.R.d 400 (domOf file)).idxOf (.byte name none 0))
private def X := loc "x"
private def Y := loc "y"
private def after (n : Nat) := (e.start.set 0 n).adv.adv
private def quiet (r : Row) : Prop := ∀ fp n, r ≠ one (.acc ⟨fp,.write .weak n⟩)

private theorem peer {qs : List Row} (h : Run f f.start qs z) :
    ¬Prog.NoStep f z ∧ ∃ v n, Loaded 1 v n ∧ (n ≠ 0 → qs[0]? = some (one (ld Y v))) ∧
      ∀ r ∈ qs, r = one (ld Y v) ∨ r = one (st X (n % 256)) ∨ r = one .exit :=
  forwards (p := base "y") (q := base "x") h (by native_decide) (by native_decide)
    (by native_decide) (by native_decide) (by native_decide)

private theorem masked (n : Nat) :
    ((e.start.set 0 n).adv.set 0 (AluOp.apply (.and 32) [n,1])).adv = after (n % 2) := by
  have eq : AluOp.apply (.and 32) [n,1] = n % 2 := by
    change (n &&& (2^1-1)) % 2^32 = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
    omega
  rw [eq]
  simp [after, TState.adv, TState.set]
  funext r
  by_cases h : r = 0 <;> simp [h]

private theorem path {qs : List Row} (h : Run e e.start qs z) :
    (∀ r ∈ qs, quiet r) ∧ (Prog.NoStep e z → z.pc = 7 ∧ ∃ v n,
      qs = [one (ld X v),skip,skip,skip,skip,skip,skip] ∧ Loaded 1 v n ∧ 0 < n) := by
  have lc : e.code[e.start.pc]? = some (none,.ld (.strong .relaxed .gpu)
    (.sp .global) 1 [0] (.imm (base "x"))) := by native_decide
  have lx : e.bytes (.sp .global) 1 1 (base "x") = some [X] := by native_decide
  rcases qs with _|⟨r,qs⟩
  · have he : z = e.start := h
    subst z
    exact ⟨by simp,fun no => (no.2 _ _ (progress_ld lc lx)).elim⟩
  obtain ⟨_,hv,h1⟩ := h
  obtain ⟨fp,v,n,rfl,hfp,load,rfl⟩ := valid_ld lc hv
  obtain rfl := Option.some.inj (hfp.symm.trans lx)
  have ac : e.code[(e.start.set 0 n).adv.pc]? = some (none,.alu (.and 32) 0 [.reg 0,.imm 1]) := by
    change e.code[e.entry+1]? = _
    native_decide
  rcases qs with _|⟨r,qs⟩
  · refine ⟨by simp [quiet,one],fun no => ?_⟩
    obtain ⟨_,impossible,_⟩ := calc_step (rs := []) h1 no ac
    contradiction
  obtain ⟨_,hv,h2⟩ := h1
  obtain ⟨rfl,_,rfl⟩ := valid_alu ac hv
  change Run e (((e.start.set 0 n).adv.set 0 (AluOp.apply (.and 32) [n,1])).adv) qs z at h2
  rw [masked] at h2
  have cases : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases cases with hn|hn <;> rw [hn] at h2
  · have fw : walk e (after 0) 10 = some ([skip,skip,skip,one (st Y 1),one .exit],none) := by native_decide
    obtain ⟨hp,hq⟩ := walk_of fw h2
    refine ⟨?_, fun no => by cases (hq no).2⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · simp [quiet,one]
    rcases List.mem_cons.mp hr with rfl|hr
    · simp [quiet,one]
    have hm := hp.subset hr
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hm
    rcases hm with rfl|rfl|rfl|rfl|rfl <;> simp [quiet,skip,one,st]
  have fw : walk e (after 1) 10 = some ([skip,skip,skip,skip,skip],some 7) := by native_decide
  obtain ⟨hp,hq⟩ := walk_of fw h2
  constructor
  · intro r hr
    rcases List.mem_cons.mp hr with rfl|hr
    · simp [quiet,one]
    rcases List.mem_cons.mp hr with rfl|hr
    · simp [quiet,one]
    have eq : r = skip := by simpa using hp.subset hr
    simp [eq,quiet,skip,one]
  intro no
  obtain ⟨rfl,pc⟩ := hq no
  exact ⟨(Option.some.inj pc).symm,v,n,rfl,load,by omega⟩

private theorem threads : ∀ t, t = left ∨ t = right := by native_decide

theorem ordinary : ¬program.OrdinaryFailure := by
  rintro ⟨rs,hr,⟨t,z,g,hz⟩,E,G,he,ha⟩
  rcases threads t with rfl|rfl
  case inr => exact (peer g).1 hz
  obtain ⟨_,v,n,shape,load,big⟩ := (path g).2 hz
  obtain ⟨_,u,m,copied,start,steps⟩ := peer (hr.1 right).choose_spec
  refine too_big (t0 := left) (t1 := right) (x := X) (y := Y) (B := 0) he ha (by native_decide)
    (by native_decide) (by native_decide) (by native_decide) (by native_decide) load copied big
    (by simp [ownAt,shape,one]) (fun h => by simp [ownAt,start h,one]) ?_
  intro t r h
  rcases threads t with rfl|rfl
  · simp only [shape,List.mem_cons,List.not_mem_nil,or_false,or_self] at h
    rcases h with rfl|rfl <;> simp [skip,one]
  · rcases steps r h with rfl|rfl|rfl <;> simp [one]

#print axioms issued
#print axioms ordinary

end Join

end Lachesis.LoadBuffering
