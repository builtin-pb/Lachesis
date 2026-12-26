import Proofs.Kit.Step
import Proofs.Kit.Ordinary
import Tools.Cert

/-!
# Checking short deterministic paths through the step relation

For an ordinary deterministic suffix, the record list up to the next failure or exit
bounds every local run. To check progress alone one can also cross instructions with
variable effects whose next state is independent of those effects.

A litmus test's decided programs are stated of its launch with every location (`Runner.Test.root`) or of a run the
search finds (`Runner.Test.sample`), undefined where the check confirms a claim of a stuck thread (`Runner.Test.certified`);
a witness whose runs stop one thread with no valid step in an admitted execution shows an ordinary failure
(`Cert.Witness.ordinary_of`).
-/

namespace Lachesis.Replay

variable {L R : Type} [DecidableEq R] {e : Env R L} {s z : TState R} {r : StepOut L}

variable {rs : List (StepOut L)}

theorem take_step (g : Run e s rs z) (hz : Prog.NoStep e z) {r u} (hv : Valid e s r u) :
    ∃ r u qs, rs = r :: qs ∧ Valid e s r u ∧ Run e u qs z := by
  cases rs with
  | nil => have h : z = s := g; subst z; exact (hz.2 _ _ hv).elim
  | cons r qs => obtain ⟨u, h, g⟩ := g; exact ⟨r, u, qs, rfl, h, g⟩

theorem calc_step {o : AluOp} {d : R} {xs : List (Src R)}
    (g : Run e s rs z) (hz : Prog.NoStep e z) (hc : e.code[s.pc]? = some (none, .alu o d xs))
    (ha : xs.length = o.arity := by rfl)
    (hd : o.unspec (xs.map (s.num e)) = none := by rfl)
    (hx : xs.mapM (s.val e) = some (xs.map (s.num e)) := by rfl) :
    ∃ qs, rs = ⟨[], []⟩ :: qs ∧ Run e (s.set d (o.apply (xs.map (s.num e)))).adv qs z := by
  have hv : Valid e s ⟨[], []⟩ (s.set d (o.apply (xs.map (s.num e)))).adv :=
    valid_of (told := .all) (pick := .all (o.apply (xs.map (s.num e)))) hc (by simp [Instr.step, ha, hx, AluOp.gives, hd])
  obtain ⟨r, u, qs, rfl, h, g⟩ := take_step g hz hv
  obtain ⟨rfl, -, rfl⟩ := valid_alu hc h hd
  exact ⟨qs, rfl, g⟩

/-- Whether an instruction's step hinges neither on what it is told nor on what it picks. -/
def plain : Instr R → Bool
  | .st .. | .unpack .. | .clcQuery .. | .bra _ | .fence _ | .mbInit .. | .mapa .. | .groupCommit _ | .asyncWait _
    | .prefetchMap _ | .tmapAcquire _ | .policy _ | .exit | .trap => true
  | _ => false

theorem plain_step {i : Instr R} (h : plain i = true) (told told' : Told) (pick pick' : Pick) :
    Instr.step e s told pick i = Instr.step e s told' pick' i := by
  cases i <;> first | (cases h; done) | rfl

/-- The pick of a line with one possible result: a plain one's, or an unguarded computation's. -/
private def select (e : Env R L) (s : TState R) : Guard R → Instr R → Option Pick
  | none, .alu o _ xs =>
    if (o.unspec (xs.map (s.num e))).isNone then some (.all (o.apply (xs.map (s.num e)))) else none
  | g, i => if plain i || g.eval e s == some false then some .all else none

private theorem selected {g : Guard R} {i : Instr R} {p : Pick}
    (hc : e.code[s.pc]? = some (g,i)) (hp : select e s g i = some p)
    (hv : Valid e s r z) : step e s .all p g i = some (r,z) := by
  unfold Valid at hv
  rw [hc] at hv
  obtain ⟨told,pick,hv⟩ := hv
  unfold select at hp
  split at hp
  next o d xs =>
    split at hp <;> cases hp
    next hd =>
    have hu := Option.isNone_iff_eq_none.mp hd
    rw [step_unguarded] at hv ⊢
    simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hv ⊢
    obtain ⟨w,hw,_,hg,hv⟩ := hv
    have e' := TState.map_num_of_mapM hw
    rw [e'] at hu ⊢
    simp [AluOp.gives, hu] at hg
    exact ⟨w,hw,(),by simp [AluOp.gives,hu,hg.1],by rw [← hg.2]; exact hv⟩
  next =>
    split at hp <;> cases hp
    next h =>
    rcases Bool.or_eq_true_iff.1 h with h | h
    · simp only [step] at hv ⊢
      rw [plain_step h .all told .all pick]; exact hv
    · simp only [step, eq_of_beq h] at hv ⊢; exact hv

/-- Every prefix passes through the unique results, none a failure, before the first instruction with
no valid step. The result records its program counter, or none on exit. -/
def walk (e : Env R L) (s : TState R) : Nat → Option (List (StepOut L) × Option Nat)
  | 0 => if e.code[s.pc]?.isNone then some ([],none) else none
  | n+1 =>
    match e.code[s.pc]? with
    | none => some ([],none)
    | some (g,i) => if Cert.stuckAt e s then some ([],some s.pc) else do
      let p ← select e s g i
      let (r,u) ← step e s .all p g i
      guard (!r.fails)
      let (rs,f) ← walk e u n
      return (r :: rs,f)

/-- A walk's first record is the only one its line can give, and does not fail; the rest is the walk from there. -/
private theorem walk_cons {qs : List (StepOut L)} {n : Nat} {f : Option Nat} (fw : walk e s n = some (qs,f))
    (hv : Valid e s r z) : r.fails = false ∧ ∃ m qs', n = m+1 ∧ qs = r :: qs' ∧ walk e z m = some (qs',f) := by
  cases n with
  | zero =>
    rw [walk] at fw
    split at fw
    next he => simp [Valid,Option.isNone_iff_eq_none.mp he] at hv
    next => cases fw
  | succ n =>
    rw [walk] at fw
    split at fw
    next hs => simp [Valid,hs] at hv
    next g i hc =>
      split at fw
      next h => exact (Cert.not_valid h _ _ hv).elim
      next =>
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at fw
        obtain ⟨p,hp,fw⟩ := fw
        rw [selected hc hp hv] at fw
        obtain ⟨_,k,fw⟩ := fw
        cases k
        simp only [Option.guard_eq_some', Option.bind_eq_some_iff, Prod.exists] at fw
        obtain ⟨_,ok,_,_,ht,fw⟩ := fw
        cases fw
        exact ⟨by simpa using ok,n,_,rfl,rfl,ht⟩

/-- Where a walk ends at once, its thread has exited or stands at the line it names. -/
private theorem walk_stop {qs : List (StepOut L)} {n : Nat} {f : Option Nat} (fw : walk e s n = some (qs,f))
    (no : Prog.NoStep e s) : qs = [] ∧ f = some s.pc := by
  obtain ⟨live,no⟩ := no
  cases n with
  | zero =>
    rw [walk] at fw
    split at fw
    next he => exact (live (Option.isNone_iff_eq_none.mp he)).elim
    next => cases fw
  | succ n =>
    rw [walk] at fw
    split at fw
    next hs => exact (live hs).elim
    next g i hc =>
      split at fw
      next => cases fw; exact ⟨rfl,rfl⟩
      next =>
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at fw
        obtain ⟨p,_,⟨r,u⟩,hs,_⟩ := fw
        exact (no r u (by simp only [Valid,hc]; exact ⟨_,_,hs⟩)).elim

theorem walk_of {rs qs : List (StepOut L)} {n : Nat} {atPC : Option Nat}
    (fw : walk e s n = some (qs,atPC)) (hr : Run e s rs z) :
    rs <+: qs ∧ (Prog.NoStep e z → rs = qs ∧ atPC = some z.pc) := by
  induction rs generalizing s n qs with
  | nil =>
    obtain rfl : z = s := hr
    exact ⟨List.nil_prefix,fun h => (walk_stop fw h).imp_left Eq.symm⟩
  | cons r rs ih =>
    obtain ⟨u,hv,hr⟩ := hr
    obtain ⟨_,m,qs,rfl,rfl,ht⟩ := walk_cons fw hv
    obtain ⟨ph,nh⟩ := ih ht hr
    exact ⟨(List.prefix_cons_inj _).mpr ph,fun no => ⟨congrArg (r :: ·) (nh no).1,(nh no).2⟩⟩

/-- An unavoidable failure along the unique local path precludes an exit. -/
theorem walk_fault {qs : List (StepOut L)} {n pc : Nat}
    (fw : walk e s n = some (qs,some pc)) (hr : Run e s rs z) : ¬Exited e z := by
  induction rs generalizing s n qs with
  | nil =>
    obtain rfl : z = s := hr
    intro hx
    cases n <;> rw [walk] at fw <;> simp [show e.code[z.pc]? = none from hx] at fw
  | cons r rs ih =>
    obtain ⟨u,hv,hr⟩ := hr
    obtain ⟨_,m,qs,rfl,rfl,ht⟩ := walk_cons fw hv
    exact ih ht hr

#print axioms walk_fault

private def pick (e : Env R L) (s : TState R) : Instr R → Option Pick
  | .cpAsync .. | .cpArrive .. | .waitLoop .. => some .all
  | i => select e s none i

private theorem unique_state {i : Instr R} {p : Pick} {a : StepOut L} {u : TState R}
    (hc : e.code[s.pc]? = some (none,i)) (hp : pick e s i = some p)
    (ha : step e s .all p none i = some (a,u)) (hv : Valid e s r z) : z = u := by
  unfold pick at hp
  split at hp
  case h_4 =>
    rw [selected hc hp hv] at ha
    cases ha
    rfl
  all_goals
    obtain ⟨told,b,hb⟩ := valid_line hc hv
    rw [step_unguarded] at ha
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at hb ha
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,hb⟩ := hb
    obtain ⟨_,_,_,_,_,_,_,_,_,_,ha⟩ := ha
    have hz : s.adv = z := by split at hb <;> simp [Option.bind_eq_some_iff] at hb <;> grind
    have hu : s.adv = u := by split at ha <;> simp [Option.bind_eq_some_iff] at ha <;> grind
    exact hz.symm.trans hu
  · obtain ⟨_,_,_,_,hb⟩ := hb
    obtain ⟨_,_,_,_,ha⟩ := ha
    cases hb
    cases ha
    rfl
  · obtain ⟨_,_,_,_,_,_,v,hv,_,_,_,_,hb⟩ := hb
    obtain ⟨_,_,_,_,_,_,w,hw,_,_,_,_,ha⟩ := ha
    have eq := Option.some.inj (hv.symm.trans hw)
    cases hb
    cases ha
    exact congrArg TState.adv eq

/-- Check that every state through exit has a step, ignoring the records. -/
def progress (e : Env R L) (s : TState R) : Nat → Bool
  | 0 => e.code[s.pc]?.isNone
  | n+1 =>
    match e.code[s.pc]? with
    | none => true
    | some (none,i) =>
      (pick e s i).any fun p => (step e s .all p none i).any fun (_,u) => progress e u n
    | _ => false

theorem progress_of {n : Nat} {rs : List (StepOut L)} (hp : progress e s n) (hr : Run e s rs z) :
    ¬Prog.NoStep e z := by
  intro h
  induction n generalizing s rs with
  | zero =>
    have hc := Option.isNone_iff_eq_none.mp hp
    cases rs with
    | nil => have hz : z = s := hr; exact h.1 (hz.symm ▸ hc)
    | cons r rs => obtain ⟨u,hv,_⟩ := hr; simp [Valid,hc] at hv
  | succ n ih =>
    rw [progress] at hp
    split at hp
    next hc =>
      cases rs with
      | nil => have hz : z = s := hr; exact h.1 (hz.symm ▸ hc)
      | cons r rs => obtain ⟨u,hv,_⟩ := hr; simp [Valid,hc] at hv
    next i hc =>
      obtain ⟨c,ha,hp⟩ := (Option.any_eq_true _ _).mp hp
      obtain ⟨⟨a,u⟩,hs,hu⟩ := (Option.any_eq_true _ _).mp hp
      cases rs with
      | nil =>
        have hz : z = s := hr
        subst z
        exact h.2 a u (by unfold Valid; rw [hc]; exact ⟨_,_,hs⟩)
      | cons r rs =>
        obtain ⟨v,hv,hr⟩ := hr
        obtain rfl := unique_state hc ha hs hv
        exact ih hu hr
    next => contradiction

#print axioms walk_of
#print axioms progress_of

/-- A thread at its end issues nothing. -/
theorem ended (hz : z.pc = e.code.length) (h : Prog.Later e z rs) : rs = [] := by
  rcases rs with _|⟨r,rs⟩
  · rfl
  obtain ⟨_,u,hv,_⟩ := h
  have done : Exited e z := by simp [Exited,hz]
  rcases hv with hv|hf
  · unfold Valid at hv; rw [done] at hv; exact hv.elim
  · exact (hf.noStep.1 done).elim

/-- A thread at an unconditional exit issues that. -/
theorem after_exit (hc : e.code[z.pc]? = some (none,.exit)) (h : Prog.Later e z rs) :
    rs <+: [⟨[[.exit]],[]⟩] := by
  rcases rs with _|⟨r,rs⟩
  · exact List.nil_prefix
  obtain ⟨out,u,hv,h⟩ := h
  have exit : Valid e z ⟨[[.exit]],[]⟩ {z with pc := e.code.length} := valid_of (told := .all) (pick := .all) hc rfl
  have step : Valid e z r u := hv.resolve_right fun h => h.noStep.2 _ _ exit
  obtain ⟨rfl,rfl⟩ := valid_exit hc step
  exact List.cons_prefix_cons.mpr ⟨rfl,by rw [ended rfl ⟨out,h⟩]⟩

/-- Past a line that fails, its operands all set, with an unconditional exit after it. -/
theorem later_exit (hz : Prog.NoStep e z) (h : Prog.Later e z rs) {g : Guard R} {i : Instr R}
    (hc : e.code[z.pc]? = some (g,i)) (set : ∀ a ∈ Guard.srcs g ++ i.srcs, (z.val e a).isSome)
    (next : i.holds = false) (last : e.code[z.adv.pc]? = some (none,.exit)) :
    rs <+: [⟨[[.fail]],[]⟩,⟨[[.exit]],[]⟩] := by
  rcases rs with _|⟨r,rs⟩
  · exact List.nil_prefix
  obtain ⟨out,s,hv,h⟩ := h
  obtain ⟨rfl,eq,_⟩ := (hv.resolve_left (hz.2 r s)).of_set hc set
  have hs : s.pc = z.adv.pc := by simpa [next,TState.adv] using congrArg TState.pc eq
  exact List.cons_prefix_cons.mpr ⟨rfl,after_exit (hs ▸ last) ⟨out,h⟩⟩

/-- Past a `trap`, whether its guard's register was written or not, with an unconditional exit after it. -/
theorem later_trap (hz : Prog.NoStep e z) (h : Prog.Later e z rs)
    {g : Guard R} (trap : e.code[z.pc]? = some (g,.trap))
    (last : e.code[z.adv.pc]? = some (none,.exit)) :
    rs <+: [⟨[[.fail]],[]⟩,⟨[[.exit]],[]⟩] := by
  rcases rs with _|⟨r,rs⟩
  · exact List.nil_prefix
  obtain ⟨out,s,hv,h⟩ := h
  cases hv.resolve_left (hz.2 r s) with
  | error _ line =>
    cases trap.symm.trans line
    exact List.cons_prefix_cons.mpr ⟨rfl,by rw [ended (by simp [TState.past, Instr.holds]) ⟨out,h⟩]; exact List.nil_prefix⟩
  | unset line _ _ does =>
    cases trap.symm.trans line
    simp only [Valid,trap] at does
    rcases post_of_step does with ⟨_,_,_,bad⟩|⟨_,rfl,rfl⟩
    · cases bad
    · refine List.cons_prefix_cons.mpr ⟨rfl,after_exit ?_ ⟨out,h⟩⟩
      exact last

/-- Nothing follows a line that fails and holds what is after it (`Instr.holds`), its operands all set. -/
theorem later_holds (hz : Prog.NoStep e z) (h : Prog.Later e z rs)
    {g : Guard R} {i} (hc : e.code[z.pc]? = some (g,i)) (hi : i.holds) (set : ∀ a ∈ Guard.srcs g ++ i.srcs, (z.val e a).isSome) :
    rs <+: [⟨[[.fail]],[]⟩] := by
  rcases rs with _|⟨r,rs⟩
  · exact List.nil_prefix
  obtain ⟨out,u,hv,h⟩ := h
  obtain ⟨rfl,eq,_⟩ := (hv.resolve_left (hz.2 r u)).of_set hc set
  exact List.cons_prefix_cons.mpr ⟨rfl,by rw [ended (by simpa [hi] using congrArg TState.pc eq) ⟨out,h⟩]⟩

#print axioms later_exit
#print axioms later_trap
#print axioms later_holds

/-- The deterministic walk also determines the state at the end of a prefix. -/
theorem walk_unique {u : TState R} {qs : List (StepOut L)} {n : Nat} {atPC : Option Nat}
    (fw : walk e s n = some (qs,atPC)) (hr : Run e s rs z) (hu : Run e s rs u) :
    z = u := by
  induction rs generalizing s n qs with
  | nil => exact (show z = s from hr).trans (show u = s from hu).symm
  | cons r rs ih =>
    obtain ⟨v,hv,hr⟩ := hr
    obtain ⟨y,hy,hu⟩ := hu
    obtain ⟨_,m,qs',rfl,rfl,ht⟩ := walk_cons fw hv
    have eq : y = v := by
      rw [walk] at fw
      split at fw
      next he => simp [Valid,he] at hv
      next g i hc =>
        split at fw
        next => cases fw
        next =>
          simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at fw
          obtain ⟨p,hp,_⟩ := fw
          exact (Prod.mk.inj (Option.some.inj ((selected hc hp hy).symm.trans (selected hc hp hv)))).2
    exact ih ht hr (eq ▸ hu)

/-- Reaching exit on the deterministic walk also bounds runs allowed to cross failures. -/
theorem walk_later {qs : List (StepOut L)} {n : Nat}
    (fw : walk e s n = some (qs,none)) (hl : Prog.Later e s rs) : rs <+: qs := by
  induction rs generalizing s n qs with
  | nil => exact List.nil_prefix
  | cons r rs ih =>
    obtain ⟨end',v,hv,hr⟩ := hl
    have step : Valid e s r v := hv.resolve_right fun hf => by cases (walk_stop fw hf.noStep).2
    obtain ⟨_,m,qs,rfl,rfl,ht⟩ := walk_cons fw step
    exact (List.prefix_cons_inj _).mpr (ih ht ⟨_,hr⟩)

#print axioms walk_unique
#print axioms walk_later

section Deterministic

variable {A : Type} {d : Env Nat A} {s z u : TState Nat} {v : StepOut A}
  {qs : List (StepOut A)}

def Forced (e : Env Nat A) (s : TState Nat) (v : StepOut A) (u : TState Nat) :=
  Valid e s v u ∧ ∀ x y, Valid e s x y → x = v ∧ y = u

theorem fixed {g i} {told : Told} {pick : Pick} (hc : d.code[s.pc]? = some (g,i))
    (hv : step d s told pick g i = some (v,u))
    (one : ∀ told' pick', step d s told' pick' g i = step d s told pick g i := by intros; rfl) :
    Forced d s v u := by
  unfold Forced Valid
  rw [hc]
  refine ⟨⟨told,pick,hv⟩,?_⟩
  rintro x y ⟨told',pick',h⟩
  rw [one,hv] at h
  exact Prod.mk.inj (Option.some.inj h.symm)

theorem predicate {op t x y d0}
    (hc : d.code[s.pc]? = some (none,.alu (.setp op 32 false) t [.reg d0,.imm 0]))
    (reg : s.regs d0 = some x) (eq : AluOp.apply (.setp op 32 false) [x,0] = y) :
    Forced d s ⟨[],[]⟩ (s.set t y).adv := by
  refine ⟨valid_of (told := .all) (pick := .all y) hc ?_,fun _ _ h => ?_⟩
  · have gives : (AluOp.setp op 32 false).gives [x,0] y = true := by
      simp [AluOp.gives,AluOp.unspec,eq]
    simp [Instr.step,TState.val,reg,gives,AluOp.arity]
  obtain ⟨rfl,_,rfl⟩ := valid_alu hc h
  simp [num_reg reg,show s.num d (.imm 0) = 0 from rfl,eq]

/-- The finite path uniquely fixes every record up to exit. -/
theorem end_path (path : RunBy (Forced d) s qs u) (done : Exited d u)
    {xs : List (StepOut A)} (run : Run d s xs z) : ¬Prog.NoStep d z ∧ xs <+: qs := by
  induction qs generalizing s xs with
  | nil =>
    obtain rfl := show u = s from path
    obtain ⟨rfl,rfl⟩ := run_exited run done
    exact ⟨fun no => no.1 done,List.nil_prefix⟩
  | cons r qs ih =>
    obtain ⟨a,h,path⟩ := path
    rcases xs with _|⟨x,xs⟩
    · obtain rfl := show z = s from run
      exact ⟨fun no => no.2 _ _ h.1,List.nil_prefix⟩
    obtain ⟨_,hv,run⟩ := run
    obtain ⟨rfl,rfl⟩ := h.2 _ _ hv
    obtain ⟨no,pref⟩ := ih path run
    exact ⟨no,(List.prefix_cons_inj _).mpr pref⟩

end Deterministic

end Lachesis.Replay

namespace Lachesis.Runner

/-- A test's launch with every location kept and no step run: the program (`Found.Run.prog`) its decided programs are
stated of. -/
def Test.root (T : Test) : Found.Run Front.Reg :=
  let (La,_,ls) := launch T.R.d T.R.V 400 (domOf T)
  {La, finals := [], keep := List.range ls.length, steps := [], rf := [], co := [], sc := []}

/-- The first run the search (with `full`, the full search: `runOf`) hands over for a claim of this part, keeping every
location. -/
def Test.sample (T : Test) (part : String) (full := false) : Option (List Found.Claim × Found.Run Front.Reg) := do
  let runs := (Id.run (runOf full T 400 64)).runs
  let (cs, x) ← runs.find? fun entry => entry.1.any (·.part == part)
  let keep := (x.keep ++ List.range (locsOf T.R.d 400 (domOf T)).length).eraseDups
  return (cs, { x with keep })

/-- The check confirms the run's claim of a failed line. -/
def Test.accepts (T : Test) (x : Found.Run Front.Reg) : Found.Claim → Bool
  | .stuck _ => x.witness.failed (x.prog T.R.d)
  | _ => false

theorem Test.certified (T : Test) (pair : List Found.Claim × Found.Run Front.Reg)
    (h : pair.1.any (T.accepts pair.2) = true) : (pair.2.prog T.R.d).Undefined := by
  obtain ⟨c, _, hc⟩ := List.any_eq_true.mp h
  cases c <;> simp only [Test.accepts, Bool.false_eq_true] at hc
  exact Cert.undefined_of_failure hc

end Lachesis.Runner

namespace Lachesis.Cert

open Audit

variable {Th Cta Clu L R : Type} [DecidableEq R] [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L]
  [Inhabited Cta] [Inhabited Clu] [Inhabited L] [FinEnum Th] {P : Prog Th Cta Clu L R}

/-- The witness's runs, each line with a step, give an admitted execution and stop thread `t`, which has run, with no
valid step. -/
def Witness.ordinary (P : Prog Th Cta Clu L R) (w : Witness Th L R) (t : Th) : Bool :=
  w.base P && (FinEnum.toList Th).all (fun t => (w.steps t).all Sum.isLeft) && withTables (w.G P) (decide (w.G P).Admitted) &&
    (runIn (w.tab P) t).any fun x => !x.1.isEmpty && ((P.env t).code[x.2.pc]?).isSome && stuckAt (P.env t) x.2

theorem Witness.ordinary_of {w : Witness Th L R} {t : Th} (h : w.ordinary P t = true) : P.OrdinaryFailure := by
  simp only [Witness.ordinary, Bool.and_eq_true, List.all_eq_true (p := fun t => (w.steps t).all Sum.isLeft)] at h
  obtain ⟨⟨⟨hb,hl⟩,ha⟩,hs⟩ := h
  obtain ⟨ran,hr,hx⟩ := Witness.base_of hb
  have run t := (run_runs ran t).imp fun _ h => And.intro h.1 (run_left (hl t (FinEnum.mem_toList t)) h.1)
  obtain ⟨s,he,go⟩ := run t
  simp only [he, Option.any_some, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff] at hs
  exact ⟨_,⟨fun t => (run t).imp fun _ h => h.2,hr.2⟩,_,_,hx,(w.ext hb).admitted (admitted_of _ ha),.inr ⟨t,s,go,
    ⟨fun k => by simp [show _ = none from k] at hs,not_valid hs.2⟩,hr.2.2.live hs.1.1⟩⟩

#print axioms Witness.ordinary_of

end Lachesis.Cert
