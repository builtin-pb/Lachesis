import Proofs.Kit.Barriers.Program.Transfer

/-!
# Finite operand sets on individual lanes

Use the same live register analysis with extra roots. Forget a missing
predicate by following both choices. A shuffle may return any value in
the common set of offers on the warp at this site. A proposed set must
include every input that reaches the site, even on the last step.
-/

namespace Lachesis.Flow.Barriers

structure Watch where
  /-- An empty list requests only the occurrence. -/
  sources : Instr Nat → Option (List (Src Nat))
  /-- Role, PC, instruction and observed arguments. -/
  allow : Nat → Nat → Line → List Nat → Bool

namespace Watch

variable (w : Watch)

def request (i : Instr Nat) :=
  match i with
  | .shfl .idx _ _ a (.imm 0) (.imm 31) _ => some [a]
  | _ => w.sources i

def inputs (i : Instr Nat) := (w.request i).getD []

def extra (i : Instr Nat) : Option Uses := do
  let u ← uses i
  let xs := w.inputs i
  if u.report.isNone && (i matches .alu .. | .unpack .. | .mapa ..) then return u
  if (w.request i).isNone then return {u with inputs := []}
  return { u with inputs := xs, report := some fun _ _ => some [] }

def slice (control : Nat → Bool) (body : List Line) (fuel : Nat) : Option Program := do
  let info ← body.mapM fun x => w.extra x.2
  let sites ← Program.backward control body.toArray info.toArray fuel
  let p := Program.mk body.toArray sites
  return p

def eligible (body : List Line) (p : Program) :=
  p.checked && body.zipIdx.all fun ((_,i),pc) => (w.request i).isNone || p.sites[pc]?.any (·.active)

abbrev Table := Std.HashMap Nat (List Nat)
abbrev States := Std.HashSet Head

variable (p : Program) (inp : Inputs) (table : Table)

def next (pc : Nat) : Nat := (p.sites[pc]?.map Site.next).getD pc

def trim (pc : Nat) (b : Bank) := checkpoint p (next p pc) b

/-- A seed value can be forgotten after its apparent last use on
this role. Recheck the new live sets and the resulting states. -/
def focus (start : Head) (states : States) : Program := Id.run do
  let mut sites := p.sites
  for (d,_) in start.constants do
    let mut last := 0
    for z in states.toList do
      let some (g,i) := p.code[z.pc]? | continue
      let some info := w.extra i | continue
      if (g.any fun t => t.1 == d) || (info.inputs.foldl need ∅).contains d then
        last := max last (z.pc+1)
    let wraps := p.code.toList.zipIdx.any fun ((_,i),pc) =>
      match i with
      | .bra dst => dst < last && last ≤ pc
      | _ => false
    unless wraps do
      sites := sites.mapIdx fun pc b => if pc < last then b else {b with live := b.live.erase d}
  return ⟨p.code,sites⟩

def offers (pc : Nat) := table[pc]?.getD []

def updates (pc : Nat) (b : Bank) (i : Instr Nat) : List Bank :=
  match i with
  | .shfl .idx d q _ (.imm 0) (.imm 31) _ =>
    if (offers table pc).isEmpty then [revise inp b pc i] else
    (offers table pc).map fun x => (b.insert d (some (.lit x))).insert q (some (.lit 1))
  | _ => [revise inp b pc i]

def options (pc : Nat) (b : Bank) (g : Guard Nat) (i : Instr Nat) : List Head :=
  let test := branch b g
  let fall := if test = some true then [] else [trim p (pc+1) b]
  if test = some false then fall else
  (updates inp table pc b i).map (trim p (dest p.code.size pc i)) ++ fall

def offered (i : Instr Nat) (args : List Nat) : Option Nat :=
  match i, args with
  | .shfl .idx _ _ _ (.imm 0) (.imm 31) _,[x] => some (bits x 0 32)
  | _,_ => none

def gather (starts : List Head) (fuel : Nat) : Except Error (States × Table) := do
  let mut stack := starts.map fun start => trim p start.pc start.resume
  let mut states : States := ∅
  let mut observed : Table := ∅
  for _ in [:fuel] do
    let z::todo := stack | return (states,observed)
    stack := todo
    if states.contains z then continue
    states := states.insert z
    let some (g,i) := p.code[z.pc]? | continue
    let bank := z.resume
    if branch bank g != some false then
      let some args := (w.inputs i).mapM (constant inp bank) | throw (.operand z.pc i)
      if let some x := offered i args then
        let old := offers observed z.pc
        if !old.contains x then observed := observed.insert z.pc (x::old)
    stack := options p inp table z.pc bank g i ++ stack
  throw (.fuel fuel)

def valid (a : Nat) (states : States) (z : Head) : Bool :=
  match p.code[z.pc]? with
  | none => true
  | some (g,i) =>
    (branch z.resume g == some false ||
      ((w.inputs i).mapM (constant inp z.resume)).any fun args =>
        w.allow a z.pc (g,i) args && (offered i args).all (offers table z.pc).contains) &&
    (options p inp table z.pc z.resume g i).all states.contains

def closed (a : Nat) (start : Head) (states : States) : Bool :=
  states.contains (trim p start.pc start.resume) && states.toList.all (w.valid p inp table a states)

end Watch

end Lachesis.Flow.Barriers

/-!
## Operands at every reached state

The remembered valuation need only agree on the live registers at
the next watched instruction. Unselected steps keep that valuation.
-/

namespace Lachesis.Flow.Barriers.Watch

variable {w : Watch} {p : Program} {control : Nat → Bool} {code : List Line} {fuel : Nat}
  {inp : Inputs} {table : Table} {states : States} {n : Nat} {head z : Head}
  {g : Guard Nat} {i : Instr Nat} {v : Site} {s s' : State}
  {L : Type} [DecidableEq L] {e : Env Nat L} {r : StepOut L}

structure Ready (w : Watch) (p : Program) (code : List Line) : Prop where
  codeEq : p.code = code.toArray
  ok : p.checked
  active : ∀ {pc : Nat} {line : Line} {b : Site}, code[pc]? = some line → p.sites[pc]? = some b →
    ((w.request line.2).isNone || b.active) = true

omit [DecidableEq L] in
theorem code_of (h : w.slice control code fuel = some p) : p.code = code.toArray := by
  simp only [slice,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at h
  obtain ⟨_,_,_,_,rfl⟩ := h
  rfl

omit [DecidableEq L] in
theorem preparation (hc : p.code = code.toArray) (h : w.eligible code p) : Ready w p code := by
  obtain ⟨ok,active⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨hc,ok,?_⟩
  intro pc line b hl hb
  have mark := List.all_eq_true.mp active
    _ (List.mk_mem_zipIdx_iff_getElem?.mpr hl)
  obtain ⟨a,i⟩ := line
  simp only [hb,Option.any_some] at mark
  exact mark

def Reached (p : Program) (states : States) (s : State) :=
  ∃ b prior, Holds (fun _ => 0) b prior ∧
    (∀ d ∈ (p.sites[next p s.pc]?.getD {}).live, s.regs d = prior.regs d) ∧
    trim p s.pc b ∈ states

theorem Reached.skipped (h : Reached p states s)
    (hp : Ready w p e.code) (hv : Valid e s r s') (good : s'.fault = false)
    (hs : p.sites[s.pc]? = some v) (ha : v.active = false) : Reached p states s' := by
  obtain ⟨b,a,agree,base,known⟩ := h
  obtain ⟨_,same,_,u,atU,eq⟩ := inactive (inp := ⟨0,0,fun _ => none,false,0,fun _ _ => true⟩)
    hp.codeEq hp.ok hv good hs ha
  refine ⟨b,a,agree,?_,?_⟩
  · simp only [next,hs,atU,Option.map_some,Option.getD_some,eq] at base ⊢
    exact fun d hd => (same _ hd).trans (base _ hd)
  simpa only [trim,next,hs,atU,Option.map_some,Option.getD_some,eq] using known

omit [DecidableEq L] in
theorem Reached.here {role : Nat} (h : Reached p states s) (hp : Ready w p code) (closed : w.closed p inp table role head states)
    (hi : code[s.pc]? = some (g,i)) (hs : p.sites[s.pc]? = some v) (ha : v.active) :
    ∃ b, Holds (fun _ => 0) b s ∧
      (branch b g = some false ∨ ∃ args, (w.inputs i).mapM (constant inp b) = some args ∧
        w.allow role s.pc (g,i) args ∧ (offered i args).all (offers table s.pc).contains) ∧
      ∀ y ∈ options p inp table s.pc b g i, y ∈ states := by
  obtain ⟨b,a,hb,base,known⟩ := h
  have here : next p s.pc = s.pc := by
    have lt := (List.getElem?_eq_some_iff.mp hi).1
    have pass := List.all_eq_true.mp (Bool.and_eq_true_iff.mp hp.ok).2 _
      (List.mem_range.mpr (show s.pc < p.code.size by simpa [hp.codeEq] using lt))
    simpa [next,Program.localCheck,hp.codeEq,hi,hs,ha] using pass
  have hv := List.all_eq_true.mp (Bool.and_eq_true_iff.mp closed).2 _
    (Std.HashSet.mem_toList.mpr known)
  refine ⟨(trim p s.pc b).resume,checkpoint_holds hb base,?_⟩
  simpa only [valid,trim,here,checkpoint,hp.codeEq,List.getElem?_toArray,hi,Bool.and_eq_true,
    Bool.or_eq_true,beq_iff_eq,Option.any_eq_true,List.all_eq_true,Std.HashSet.mem_iff_contains] using hv

end Lachesis.Flow.Barriers.Watch

/-! ## Local consequences of a closed set of lane states -/

namespace Lachesis.Flow.Barriers.Watch

variable {role : Nat} {w : Watch} {p : Program} {inp : Inputs} {table : Table} {states : States} {head : Head}
  {g : Guard Nat} {i : Instr Nat} {s s' : State} {v : Site} {u : Uses}
  {L : Type} [DecidableEq L] {e : Env Nat L} {r : StepOut L}

omit [DecidableEq L] in
theorem Ready.site (hp : Ready w p e.code) (hi : e.code[s.pc]? = some (g,i)) :
    ∃ b, p.sites[s.pc]? = some b := by
  have lt := (List.getElem?_eq_some_iff.mp hi).1
  have ok := beq_iff_eq.mp (Bool.and_eq_true_iff.mp hp.ok).1
  exact ⟨_,Array.getElem?_eq_getElem (by simpa [ok,hp.codeEq] using lt : s.pc < p.sites.size)⟩

omit [DecidableEq L] in
theorem Reached.operands (h : Reached p states s) (hp : Ready w p e.code) (hw : inp.window = e.window)
    (closed : w.closed p inp table role head states) (hi : e.code[s.pc]? = some (g,i))
    (hg : g.eval e s = some true) (ne : (w.request i).isNone = false) :
    ∃ args, (w.inputs i).mapM (s.val e) = some args ∧ w.allow role s.pc (g,i) args ∧
      (offered i args).all (offers table s.pc).contains := by
  obtain ⟨z,hz⟩ := hp.site hi
  have active : z.active := by simpa [ne] using hp.active hi hz
  obtain ⟨b,hb,hx,_⟩ := h.here hp closed hi hz active
  obtain ⟨args,hargs,test⟩ := hx.resolve_left (fun h => by have := (hb.branch e h).symm.trans hg; contradiction)
  exact ⟨_,constants_eq hw hb hargs,test⟩

omit [DecidableEq L] in
theorem Reached.offer {d q a m x}
    (h : Reached p states s) (hp : Ready w p e.code) (hw : inp.window = e.window)
    (closed : w.closed p inp table role head states)
    (hi : e.code[s.pc]? = some (g,.shfl .idx d q a (.imm 0) (.imm 31) m))
    (hg : g.eval e s = some true) (arg : s.val e a = some x) :
    bits x 0 32 ∈ offers table s.pc := by
  obtain ⟨args,eq,_,ht⟩ := h.operands hp hw closed hi hg rfl
  simp [inputs,request,List.mapM_cons,arg] at eq
  subst args
  simpa [offered] using ht

theorem Reached.step (h : Reached p states s) (hp : Ready w p e.code)
    (closed : w.closed p inp table role head states) (hv : Valid e s r s') (good : s'.fault = false)
    (hi : e.code[s.pc]? = some (g,i)) (hu : uses i = some u)
    (rev : g.eval e s = some true → ∀ b, Holds (fun _ => 0) b s →
      ∃ c ∈ updates inp table s.pc b i, Holds (fun _ => 0) c s') :
    Reached p states s' := by
  obtain ⟨z,hz⟩ := hp.site hi
  by_cases active : z.active
  · obtain ⟨b,hb,_,closed⟩ := h.here hp closed hi hz active
    obtain ⟨_,g',i',hi',facts⟩ := Warp.stepFacts hv
    cases hi.symm.trans hi'
    unfold Valid at hv
    rw [hi] at hv
    rcases post_of_step hv with ⟨hg,_⟩ | ⟨hg,_,rfl⟩
    · obtain ⟨c,hc,ok⟩ := rev hg b hb
      refine ⟨c,s',ok,fun _ _ => rfl,closed _ ?_⟩
      have ne : branch b g ≠ some false := fun hn => by have := (hb.branch e hn).symm.trans hg; contradiction
      rw [options,ite_eq_right ne,dest_of_next hu hg (facts.pc good),hp.codeEq,List.size_toArray]
      exact List.mem_append_left _ (List.mem_map_of_mem hc)
    · refine ⟨b,s.adv,hb.adv,fun _ _ => rfl,closed _ ?_⟩
      have ne : branch b g ≠ some true := fun hn => by have := (hb.branch e hn).symm.trans hg; contradiction
      unfold options
      simp only [ite_eq_right ne,TState.adv]
      split <;> simp
  exact h.skipped hp hv good hz (by simpa using active)

end Lachesis.Flow.Barriers.Watch

/-!
## Address inputs of the shared-memory instructions

For tensor copies retain the shared operand and the signal. For MMA ask for
only the operands whose descriptors refer to shared.
The supported instruction domain is still checked by uses.
-/

namespace Lachesis.Flow.Barriers.Watch

def shared : Instr Nat → List (Src Nat)
  | .ld _ (.sp .shared) _ _ a | .ld _ .generic _ _ a | .ld _ .cluster _ _ a
  | .st _ (.sp .shared) _ a _ | .stmatrix _ _ a _ | .alloc a _ => [a]
  | .mbInit a _ | .arrive _ _ _ a .. | .waitLoop _ _ _ a .. | .commit a _ => [a]
  | .tryCancel a mb _ => [a,mb]
  | .cpBulk (.sp .shared) _ x _ _ (some mb) .. => [x,mb]
  | .cpBulk _ (.sp .shared) _ y .. => [y]
  | .mma _ _ _ a none b .. => [b,a]
  | .mma _ _ _ _ (some _) b .. => [b]
  | _ => []

end Lachesis.Flow.Barriers.Watch
