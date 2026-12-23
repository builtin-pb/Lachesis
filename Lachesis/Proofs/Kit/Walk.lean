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
    (hf : s.fault = false := by rfl) (ha : xs.length = o.arity := by rfl)
    (hd : o.unspec (xs.map (s.num e)) = none := by rfl)
    (hx : xs.mapM (s.val e) = some (xs.map (s.num e)) := by rfl) :
    ∃ qs, rs = ⟨[], []⟩ :: qs ∧ Run e (s.set d (o.apply (xs.map (s.num e)))).adv qs z := by
  have hv : Valid e s ⟨[], []⟩ (s.set d (o.apply (xs.map (s.num e)))).adv :=
    valid_of (c := o.apply (xs.map (s.num e))) hc hf (by simp [Instr.step, ha, hx, AluOp.gives, hd])
  obtain ⟨r, u, qs, rfl, h, g⟩ := take_step g hz hv
  obtain ⟨rfl, -, rfl⟩ := valid_alu hc h hd
  exact ⟨qs, rfl, g⟩

/-- Only lines with one possible result, or with no step on any (a load that reaches nothing). A guard which disables an instruction is handled
by the ordinary step. -/
private def select (e : Env R L) (s : TState R) : Guard R → (i : Instr R) → Option (Choice i)
  | none, .alu o _ xs =>
    if (o.unspec (xs.map (s.num e))).isNone then some (o.apply (xs.map (s.num e))) else none
  | g, .ld m w k ds a =>
    let c := ds.map fun _ => (.num 0, 0)
    if (step e s g (.ld m w k ds a) c).isNone then some c else none
  | _, i => (Cert.onlyChoice i).map (·.default)

private theorem selected {g : Guard R} {i : Instr R} {c : Choice i}
    (hc : e.code[s.pc]? = some (g,i)) (hp : select e s g i = some c)
    (hv : Valid e s r z) : step e s g i c = some (r,z) := by
  unfold select at hp
  split at hp
  next o d xs =>
    split at hp
    next hd =>
      have hu := Option.isNone_iff_eq_none.mp hd
      unfold Valid at hv
      rw [hc] at hv
      obtain ⟨v,hv⟩ := hv
      have hh := hv
      simp [step, Guard.eval, Option.bind_eq_some_iff] at hh
      have hs := hh.2
      simp only [Instr.step, Option.bind_eq_bind, Option.bind_eq_some_iff] at hs
      obtain ⟨w,hw,hs⟩ := hs
      rw [← TState.map_num_of_mapM hw] at hs
      simp [AluOp.gives, hu] at hs
      have heq : v = c := by rw [← Option.some.inj hp]; exact hs.1.2
      exact heq ▸ hv
    next => contradiction
  next m w k ds a =>
    dsimp only at hp
    split at hp
    next no =>
      unfold Valid at hv
      rw [hc] at hv
      obtain ⟨c',h⟩ := hv
      cases hp
      simp only [step,Option.isNone_iff_eq_none] at no h
      cases hf : s.fault with
      | true => simp [hf] at h
      | false =>
      cases hg : g.eval e s with
      | none => simp [hg] at h
      | some b =>
        cases b <;> simp [hf,hg,Instr.step,loadStep,Option.bind_eq_some_iff,Loaded] at no h
        obtain ⟨_,ha,_,he,_⟩ := h
        exact (no _ ha _ he).elim
    next => contradiction
  next =>
    obtain ⟨u,_,rfl⟩ := Option.map_eq_some_iff.mp hp
    unfold Valid at hv
    rw [hc] at hv
    obtain ⟨x,h⟩ := hv
    exact (u.uniq x) ▸ h

/-- Every prefix passes through the unique results before the first instruction with
no valid step. The result records its program counter, or none on exit. -/
def walk (e : Env R L) (s : TState R) : Nat → Option (List (StepOut L) × Option Nat)
  | 0 => if e.code[s.pc]?.isNone then some ([],none) else none
  | n+1 =>
    match e.code[s.pc]? with
    | none => some ([],none)
    | some (g,i) => do
      let c ← select e s g i
      match step e s g i c with
      | none => some ([],some s.pc)
      | some (r,u) =>
        let (rs,f) ← walk e u n
        return (r :: rs,f)

theorem walk_of {rs qs : List (StepOut L)} {n : Nat} {atPC : Option Nat}
    (fw : walk e s n = some (qs,atPC)) (hr : Run e s rs z) :
    rs <+: qs ∧ (Prog.NoStep e z → rs = qs ∧ atPC = some z.pc) := by
  induction n generalizing s rs qs with
  | zero =>
    rw [walk] at fw
    have hs : e.code[s.pc]? = none := by
      split at fw
      next he => exact Option.isNone_iff_eq_none.mp he
      next => contradiction
    cases rs with
    | nil => have hz : z = s := hr; exact ⟨List.nil_prefix,fun h => (h.1 (hz ▸ hs)).elim⟩
    | cons r rs =>
      obtain ⟨u,h,-⟩ := hr
      simp [Valid,hs] at h
  | succ n ih =>
    rw [walk] at fw
    split at fw
    next hs =>
      cases rs with
      | nil => have hz : z = s := hr; subst z; exact ⟨List.nil_prefix,fun h => (h.1 hs).elim⟩
      | cons r rs =>
        obtain ⟨u,h,-⟩ := hr
        simp [Valid,hs] at h
    next g i hc =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at fw
      obtain ⟨c,hp,fw⟩ := fw
      cases rs with
      | nil =>
        have hz : z = s := hr
        subst z
        refine ⟨List.nil_prefix,fun h => ?_⟩
        split at fw
        next => cases fw; exact ⟨rfl,rfl⟩
        next u y he =>
          exact (h.2 u y (by unfold Valid; rw [hc]; exact ⟨c,he⟩)).elim
      | cons r rs =>
        obtain ⟨u,hv,hr⟩ := hr
        rw [selected hc hp hv] at fw
        simp only [Option.bind_eq_some_iff, Prod.exists] at fw
        obtain ⟨_,_,ht,rfl,rfl⟩ := fw
        obtain ⟨ph,nh⟩ := ih ht hr
        exact ⟨(List.prefix_cons_inj _).mpr ph,fun no => ⟨congrArg (r :: ·) (nh no).1,(nh no).2⟩⟩

/-- An unavoidable failure along the unique local path precludes an exit. -/
theorem walk_fault {qs : List (StepOut L)} {n pc : Nat}
    (fw : walk e s n = some (qs,some pc)) (hr : Run e s rs z) : ¬Exited e z := by
  induction n generalizing s rs qs with
  | zero => rw [walk] at fw; split at fw <;> cases fw
  | succ n ih =>
    rw [walk] at fw
    split at fw
    · cases fw
    next g i hc =>
      cases rs with
      | nil =>
        have hz : z = s := hr
        simp [Exited,hz,hc]
      | cons r rs =>
        obtain ⟨u,hv,hr⟩ := hr
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at fw
        obtain ⟨c,hp,fw⟩ := fw
        rw [selected hc hp hv] at fw
        simp only [Option.bind_eq_some_iff, Prod.exists] at fw
        obtain ⟨_,_,ht,rfl,rfl⟩ := fw
        exact ih ht hr

#print axioms walk_fault

private def pick (e : Env R L) (s : TState R) : (i : Instr R) → Option (Choice i)
  | .cpAsync .. => some .leftover
  | .cpArrive .. | .waitLoop .. => some (.leftover, .leftover)
  | i => select e s none i

private theorem unique_state {i : Instr R} {c : Choice i} {a : StepOut L} {u : TState R}
    (hc : e.code[s.pc]? = some (none,i)) (hp : pick e s i = some c)
    (ha : step e s none i c = some (a,u)) (hv : Valid e s r z) : z = u := by
  unfold pick at hp
  split at hp
  case h_4 =>
    rw [selected hc hp hv] at ha
    cases ha
    rfl
  all_goals
    obtain ⟨b,hb⟩ := valid_line hc hv
    simp [step,Guard.eval,Option.bind_eq_some_iff] at ha
    obtain ⟨_,ha⟩ := ha
    simp only [Instr.step,Option.bind_eq_bind,Option.bind_eq_some_iff] at hb ha
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,hb⟩ := hb
    obtain ⟨_,_,_,_,_,_,_,_,_,_,ha⟩ := ha
    have hz : s.adv = z := by
      split at hb <;> simp [Option.bind_eq_some_iff] at hb <;> grind
    have hu : s.adv = u := by
      split at ha <;> simp [Option.bind_eq_some_iff] at ha <;> grind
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
      (pick e s i).any fun c => (step e s none i c).any fun (_,u) => progress e u n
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
        exact h.2 a u (by unfold Valid; rw [hc]; exact ⟨c,hs⟩)
      | cons r rs =>
        obtain ⟨v,hv,hr⟩ := hr
        obtain rfl := unique_state hc ha hs hv
        exact ih hu hr
    next => contradiction

#print axioms walk_of
#print axioms progress_of

/-- Crossing a failed instruction with a single successor, an unconditional exit. -/
theorem later_exit (hz : Prog.NoStep e z) (h : Prog.Later e z rs)
    (next : ∀ (u : TState R) r (v : TState R), u.pc = z.pc → Valid e u r v → v.pc = u.adv.pc)
    (last : e.code[z.adv.pc]? = some (none,.exit)) :
    rs <+: [⟨[],[]⟩,⟨[[.exit]],[]⟩] := by
  rcases rs with _|⟨r,rs⟩
  · exact List.nil_prefix
  obtain ⟨out,s,hv,h⟩ := h
  obtain ⟨_,rfl,eq,pc,_⟩ := hv.resolve_left (hz.2 r s)
  have hf : s.fault = false := congrArg TState.fault eq
  have hs : s.pc = z.adv.pc := by
    rcases pc with adv|⟨u,q,v,hu,hv,target⟩
    · exact adv
    rw [target,next u q v hu hv]
    simp [TState.adv,hu]
  have hc : e.code[s.pc]? = some (none,.exit) := by rw [hs]; exact last
  have exit : Valid e s ⟨[[.exit]],[]⟩ {s with pc := e.code.length} := valid_of (c := ()) hc hf rfl
  rcases rs with _|⟨r,rs⟩
  · exact ⟨[⟨[[.exit]],[]⟩],rfl⟩
  obtain ⟨u,hv,h⟩ := h
  obtain ⟨rfl,rfl⟩ := valid_exit hc (hv.resolve_right fun h => h.1.2 _ _ exit)
  rcases rs with _|⟨r,rs⟩
  · exact ⟨[],rfl⟩
  have done : Exited e {s with pc := e.code.length} := by simp [Exited]
  obtain ⟨_,hv,_⟩ := h
  rcases hv with hv|hn
  · unfold Valid at hv; rw [done] at hv; exact hv.elim
  · exact (hn.1.1 done).elim

theorem later_trap (hz : Prog.NoStep e z) (h : Prog.Later e z rs)
    {g : Guard R} (trap : e.code[z.pc]? = some (g,.trap))
    (last : e.code[z.adv.pc]? = some (none,.exit)) :
    rs <+: [⟨[],[]⟩,⟨[[.exit]],[]⟩] := by
  refine later_exit hz h ?_ last
  intro u r v hu hv
  unfold Valid at hv
  rw [hu,trap] at hv
  rcases post_of_step hv with ⟨_,_,bad⟩|⟨_,_,rfl⟩
  · contradiction
  rfl

/-- Nothing follows a failed instruction that holds what is after it (`Prog.Past`). -/
theorem later_holds (hz : Prog.NoStep e z) (h : Prog.Later e z rs)
    {g : Guard R} {i} (hc : e.code[z.pc]? = some (g,i)) (hi : i.holds) (hg : g.eval e z = some true) : rs = [] := by
  obtain ⟨_,h⟩ := h
  rcases rs with _|⟨r,rs⟩
  · rfl
  obtain ⟨u,hv,-⟩ := h
  obtain ⟨-,-,_,_,site,holds,-⟩ := (hv.resolve_left (hz.2 r u)).2.2
  cases hc.symm.trans site
  exact (holds hi hg).elim

#print axioms later_exit
#print axioms later_trap
#print axioms later_holds

/-- The deterministic walk also determines the state at the end of a prefix. -/
theorem walk_unique {u : TState R} {qs : List (StepOut L)} {n : Nat} {atPC : Option Nat}
    (fw : walk e s n = some (qs,atPC)) (hr : Run e s rs z) (hu : Run e s rs u) :
    z = u := by
  induction n generalizing s rs qs with
  | zero =>
    cases rs with
    | nil => exact (show z = s from hr).trans (show u = s from hu).symm
    | cons r rs =>
      simp only [walk] at fw
      split at fw
      next he =>
        obtain ⟨v,hv,_⟩ := hr
        simp [Valid,Option.isNone_iff_eq_none.mp he] at hv
      next => contradiction
  | succ n ih =>
    cases rs with
    | nil => exact (show z = s from hr).trans (show u = s from hu).symm
    | cons r rs =>
      obtain ⟨v,hv,hr⟩ := hr
      obtain ⟨y,hy,hu⟩ := hu
      rw [walk] at fw
      split at fw
      next he => simp [Valid,he] at hv
      next g i hc =>
        simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at fw
        obtain ⟨c,hp,fw⟩ := fw
        have eq := selected hc hp hv
        have e' := selected hc hp hy
        rw [eq] at e' fw
        cases e'
        simp only [Option.bind_eq_some_iff,Prod.exists] at fw
        obtain ⟨_,_,ht,rfl,rfl⟩ := fw
        exact ih ht hr hu

/-- Reaching exit on the deterministic walk also bounds runs allowed to cross failures. -/
theorem walk_later {qs : List (StepOut L)} {n : Nat}
    (fw : walk e s n = some (qs,none)) (hl : Prog.Later e s rs) : rs <+: qs := by
  induction rs generalizing s n qs with
  | nil => exact List.nil_prefix
  | cons r rs ih =>
    obtain ⟨end',v,hv,hr⟩ := hl
    have step : Valid e s r v := hv.resolve_right fun hf => by
      have he := (walk_of fw (rs := []) (z := s) rfl).2 hf.1
      cases he.2
    have cont : Prog.Later e v rs := ⟨_,hr⟩
    have pre : Run e s [r] v := ⟨v,step,rfl⟩
    have length := (walk_of fw pre).1.length_le
    cases n with
    | zero => unfold walk at fw; split at fw <;> cases fw; simp at length
    | succ n =>
      rw [walk] at fw
      split at fw
      next he => simp [Valid,he] at step
      next g i hc =>
        simp only [Option.bind_eq_bind,Option.bind_eq_some_iff] at fw
        obtain ⟨c,hp,fw⟩ := fw
        rw [selected hc hp step] at fw
        simp only [Option.bind_eq_some_iff,Prod.exists] at fw
        obtain ⟨_,_,ht,rfl,rfl⟩ := fw
        exact (List.prefix_cons_inj _).mpr (ih ht cont)

#print axioms walk_unique
#print axioms walk_later

section Deterministic

variable {A : Type} {d : Env Nat A} {s z u : TState Nat} {v : StepOut A}
  {qs : List (StepOut A)}

def Forced (e : Env Nat A) (s : TState Nat) (v : StepOut A) (u : TState Nat) :=
  Valid e s v u ∧ ∀ x y, Valid e s x y → x = v ∧ y = u

theorem fixed {g i} (hc : d.code[s.pc]? = some (g,i)) {c : Choice i}
    (hv : step d s g i c = some (v,u)) (one : ∀ b : Choice i, b = c := by intro b; cases b; rfl) :
    Forced d s v u := by
  unfold Forced Valid
  rw [hc]
  refine ⟨⟨c,hv⟩,?_⟩
  rintro x y ⟨b,h⟩
  rw [one b,hv] at h
  exact Prod.mk.inj (Option.some.inj h.symm)

theorem predicate {op t x y d0}
    (hc : d.code[s.pc]? = some (none,.alu (.setp op 32 false) t [.reg d0,.imm 0]))
    (ok : s.fault = false) (reg : s.regs d0 = some x) (eq : AluOp.apply (.setp op 32 false) [x,0] = y) :
    Forced d s ⟨[],[]⟩ (s.set t y).adv := by
  refine ⟨valid_of (c := y) hc ok ?_,fun _ _ h => ?_⟩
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

/-- The check confirms the run's claim of a stuck thread, with the effects it issues past failures. -/
def Test.accepts (T : Test) (x : Found.Run Front.Reg) : Found.Claim → Bool
  | .stuck t =>
    if h : t < x.La.envs.length then
      (x.witness.failed (x.prog T.R.d) ⟨t, h⟩ (fun u => x.later.getD u.val [])).isSome
    else false
  | _ => false

theorem Test.certified (T : Test) (pair : List Found.Claim × Found.Run Front.Reg)
    (h : pair.1.any (T.accepts pair.2) = true) : (pair.2.prog T.R.d).Undefined := by
  obtain ⟨c, _, hc⟩ := List.any_eq_true.mp h
  cases c <;> simp only [Test.accepts, Bool.false_eq_true] at hc
  split at hc
  · obtain ⟨_, he⟩ := Option.isSome_iff_exists.mp hc
    exact Cert.undefined_of_failure he
  · contradiction

end Lachesis.Runner

namespace Lachesis.Cert

open Audit

variable {Th Cta Clu L R : Type} [DecidableEq R] [DecidableEq Th] [DecidableEq Cta] [DecidableEq Clu] [DecidableEq L]
  [Inhabited Cta] [Inhabited Clu] [Inhabited L] [FinEnum Th] {P : Prog Th Cta Clu L R}

/-- The witness's runs give an admitted execution and stop thread `t` with no valid step. -/
def Witness.ordinary (P : Prog Th Cta Clu L R) (w : Witness Th L R) (t : Th) : Bool :=
  w.base P && withTables (w.G P) (decide (w.G P).Admitted) && (runIn (w.tab P) t).any (stuckAt (P.env t) ·.2)

theorem Witness.ordinary_of {w : Witness Th L R} {t : Th} (h : w.ordinary P t = true) : P.OrdinaryFailure := by
  simp only [Witness.ordinary, Bool.and_eq_true] at h
  obtain ⟨⟨hb,ha⟩,hs⟩ := h
  obtain ⟨ran,hr,hx⟩ := Witness.base_of hb
  obtain ⟨s,he,run⟩ := run_runs ran t
  rw [he] at hs
  exact ⟨_,hr,⟨t,s,run,stuck_of hs⟩,_,_,hx,(w.ext hb).admitted (admitted_of _ ha)⟩

#print axioms Witness.ordinary_of

end Lachesis.Cert
